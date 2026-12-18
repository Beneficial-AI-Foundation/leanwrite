/* LeanWrite for Linux and Windows: the desktop adapter's native entry point.

   The document engine is the same Lean program as on macOS (leanwriteCore, Lean compiled
   through C), started once per window and spoken to over its JSON-lines protocol. This
   launcher only embeds Tcl/Tk 9.0.4, adds a few helper commands and runs leanwrite.tcl,
   which owns the window, menus and dialogs. Lean owns every document snapshot.

   Install trees:
     Linux    bin/LeanWrite, bin/leanwriteCore, lib/libtcl*.so, share/leanwrite/{leanwrite.tcl,tcl9.0,tk9.0,tcl9}
     Windows  LeanWrite.exe, leanwriteCore.exe, tcl90.dll, tcl9tk90.dll, lib\{leanwrite.tcl,tcl9.0,tk9.0,tcl9}

   Tcl commands added here:
     lw_tk_init               initialize Tk (the GUI); the headless self-test never calls it
     lw_json_parse TEXT       JSON -> Tcl value (object: dict, array: list, true/false: 1/0, null: "")
     lw_json_raw TEXT KEY     the raw JSON text of a top-level object member, or an error
     lw_json_items TEXT       the raw JSON texts of a JSON array's elements, as a list
     lw_json_quote STRING     a JSON string literal (UTF-8, control characters escaped)
     lw_running PID           1 if that process runs now and is this program
     lw_shell_open TARGET     Windows only: open a web address or a file with its usual program
   and lw_image_jpeg and lw_image_place (images.c). */
#include <tcl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <shellapi.h>
#define LW_RESOURCES "lib"
#else
#include <limits.h>
#include <unistd.h>
#define LW_RESOURCES "../share/leanwrite"
#endif

extern int Tk_Init(Tcl_Interp *);
extern void Tk_MainLoop(void);
extern void lw_images_init(Tcl_Interp *);

/* ---- JSON -> Tcl ------------------------------------------------------------------ */

typedef struct { const char *p, *end; const char *error; } Parser;

static void skip_space(Parser *s) {
    while (s->p < s->end && (*s->p == ' ' || *s->p == '\t' || *s->p == '\n' || *s->p == '\r')) s->p++;
}

static int hex4(Parser *s, unsigned *out) {
    if (s->end - s->p < 4) return 0;
    unsigned v = 0;
    for (int i = 0; i < 4; i++) {
        char c = s->p[i];
        v <<= 4;
        if (c >= '0' && c <= '9') v |= (unsigned)(c - '0');
        else if (c >= 'a' && c <= 'f') v |= (unsigned)(c - 'a' + 10);
        else if (c >= 'A' && c <= 'F') v |= (unsigned)(c - 'A' + 10);
        else return 0;
    }
    s->p += 4;
    *out = v;
    return 1;
}

static Tcl_Obj *parse_value(Parser *s, int depth);

static Tcl_Obj *parse_string(Parser *s) {
    s->p++; /* opening quote */
    Tcl_DString out;
    Tcl_DStringInit(&out);
    while (s->p < s->end && *s->p != '"') {
        if ((unsigned char)*s->p < 0x20) { s->error = "control character in string"; goto fail; }
        if (*s->p != '\\') {
            const char *start = s->p;
            while (s->p < s->end && *s->p != '"' && *s->p != '\\' && (unsigned char)*s->p >= 0x20) s->p++;
            Tcl_DStringAppend(&out, start, (Tcl_Size)(s->p - start));
            continue;
        }
        if (++s->p >= s->end) { s->error = "unterminated escape"; goto fail; }
        char c = *s->p++;
        char one = 0;
        switch (c) {
        case '"': one = '"'; break;
        case '\\': one = '\\'; break;
        case '/': one = '/'; break;
        case 'b': one = '\b'; break;
        case 'f': one = '\f'; break;
        case 'n': one = '\n'; break;
        case 'r': one = '\r'; break;
        case 't': one = '\t'; break;
        case 'u': {
            unsigned code;
            if (!hex4(s, &code)) { s->error = "bad \\u escape"; goto fail; }
            if (code >= 0xD800 && code <= 0xDBFF && s->end - s->p >= 6 && s->p[0] == '\\' && s->p[1] == 'u') {
                const char *save = s->p;
                unsigned low;
                s->p += 2;
                if (hex4(s, &low) && low >= 0xDC00 && low <= 0xDFFF)
                    code = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00);
                else s->p = save;
            }
            char buffer[8];
            Tcl_Size n = Tcl_UniCharToUtf((int)code, buffer);
            Tcl_DStringAppend(&out, buffer, n);
            continue;
        }
        default: s->error = "bad escape"; goto fail;
        }
        Tcl_DStringAppend(&out, &one, 1);
    }
    if (s->p >= s->end) { s->error = "unterminated string"; goto fail; }
    s->p++;
    Tcl_Obj *result = Tcl_NewStringObj(Tcl_DStringValue(&out), Tcl_DStringLength(&out));
    Tcl_DStringFree(&out);
    return result;
fail:
    Tcl_DStringFree(&out);
    return NULL;
}

static Tcl_Obj *parse_value(Parser *s, int depth) {
    if (depth > 200) { s->error = "nesting too deep"; return NULL; }
    skip_space(s);
    if (s->p >= s->end) { s->error = "unexpected end"; return NULL; }
    char c = *s->p;
    if (c == '"') return parse_string(s);
    if (c == '{' || c == '[') {
        int object = c == '{';
        s->p++;
        /* Unshared (reference count 0) while it is built; the caller takes it over. */
        Tcl_Obj *result = object ? Tcl_NewDictObj() : Tcl_NewListObj(0, NULL);
        skip_space(s);
        if (s->p < s->end && *s->p == (object ? '}' : ']')) { s->p++; return result; }
        for (;;) {
            Tcl_Obj *key = NULL;
            if (object) {
                skip_space(s);
                if (s->p >= s->end || *s->p != '"') { s->error = "expected member name"; break; }
                key = parse_string(s);
                if (!key) break;
                Tcl_IncrRefCount(key);
                skip_space(s);
                if (s->p >= s->end || *s->p != ':') { s->error = "expected ':'"; Tcl_DecrRefCount(key); break; }
                s->p++;
            }
            Tcl_Obj *value = parse_value(s, depth + 1);
            if (!value) { if (key) Tcl_DecrRefCount(key); break; }
            if (object) { Tcl_DictObjPut(NULL, result, key, value); Tcl_DecrRefCount(key); }
            else Tcl_ListObjAppendElement(NULL, result, value);
            skip_space(s);
            if (s->p < s->end && *s->p == ',') { s->p++; continue; }
            if (s->p < s->end && *s->p == (object ? '}' : ']')) { s->p++; return result; }
            s->error = object ? "expected ',' or '}'" : "expected ',' or ']'";
            break;
        }
        Tcl_IncrRefCount(result);
        Tcl_DecrRefCount(result);
        return NULL;
    }
    if (s->end - s->p >= 4 && !memcmp(s->p, "true", 4)) { s->p += 4; return Tcl_NewBooleanObj(1); }
    if (s->end - s->p >= 5 && !memcmp(s->p, "false", 5)) { s->p += 5; return Tcl_NewBooleanObj(0); }
    if (s->end - s->p >= 4 && !memcmp(s->p, "null", 4)) { s->p += 4; return Tcl_NewObj(); }
    const char *start = s->p;
    if (*s->p == '-') s->p++;
    if (s->p == s->end || *s->p < '0' || *s->p > '9') { s->error = "expected number"; return NULL; }
    if (*s->p == '0') s->p++;
    else while (s->p < s->end && *s->p >= '0' && *s->p <= '9') s->p++;
    if (s->p < s->end && *s->p == '.') {
        s->p++;
        const char *digits = s->p;
        while (s->p < s->end && *s->p >= '0' && *s->p <= '9') s->p++;
        if (s->p == digits) { s->error = "expected fraction"; return NULL; }
    }
    if (s->p < s->end && (*s->p == 'e' || *s->p == 'E')) {
        /* Lean computes a power of ten. Bound it before sending the file. */
        s->p++;
        if (s->p < s->end && (*s->p == '+' || *s->p == '-')) s->p++;
        const char *digits = s->p;
        int exponent = 0;
        while (s->p < s->end && *s->p >= '0' && *s->p <= '9') {
            exponent = 10 * exponent + (*s->p++ - '0');
            if (exponent > 1000) { s->error = "exponent too large"; return NULL; }
        }
        if (s->p == digits) { s->error = "expected exponent"; return NULL; }
    }
    return Tcl_NewStringObj(start, (Tcl_Size)(s->p - start));
}

static int json_parse_cmd(void *unused, Tcl_Interp *ip, Tcl_Size argc, Tcl_Obj *const argv[]) {
    (void)unused;
    if (argc != 2) { Tcl_WrongNumArgs(ip, 1, argv, "json"); return TCL_ERROR; }
    Tcl_Size n;
    const char *text = Tcl_GetStringFromObj(argv[1], &n);
    Parser s = { text, text + n, NULL };
    Tcl_Obj *value = parse_value(&s, 0);
    if (value) {
        skip_space(&s);
        if (s.p != s.end) { Tcl_IncrRefCount(value); Tcl_DecrRefCount(value); value = NULL; s.error = "trailing text"; }
    }
    if (!value) {
        Tcl_SetObjResult(ip, Tcl_ObjPrintf("invalid JSON at offset %ld: %s", (long)(s.p - text), s.error ? s.error : "?"));
        return TCL_ERROR;
    }
    Tcl_SetObjResult(ip, value);
    return TCL_OK;
}

static int json_raw_cmd(void *unused, Tcl_Interp *ip, Tcl_Size argc, Tcl_Obj *const argv[]) {
    (void)unused;
    if (argc != 3) { Tcl_WrongNumArgs(ip, 1, argv, "json key"); return TCL_ERROR; }
    Tcl_Size n;
    const char *text = Tcl_GetStringFromObj(argv[1], &n);
    const char *wanted = Tcl_GetString(argv[2]);
    Parser s = { text, text + n, NULL };
    skip_space(&s);
    if (s.p >= s.end || *s.p != '{') goto bad;
    s.p++;
    for (;;) {
        skip_space(&s);
        if (s.p >= s.end || *s.p != '"') goto bad;
        Tcl_Obj *key = parse_string(&s);
        if (!key) goto bad;
        Tcl_IncrRefCount(key);
        int match = strcmp(Tcl_GetString(key), wanted) == 0;
        Tcl_DecrRefCount(key);
        skip_space(&s);
        if (s.p >= s.end || *s.p != ':') goto bad;
        s.p++;
        skip_space(&s);
        const char *start = s.p;
        Tcl_Obj *value = parse_value(&s, 1);
        if (!value) goto bad;
        Tcl_IncrRefCount(value);
        Tcl_DecrRefCount(value);
        if (match) {
            Tcl_SetObjResult(ip, Tcl_NewStringObj(start, (Tcl_Size)(s.p - start)));
            return TCL_OK;
        }
        skip_space(&s);
        if (s.p < s.end && *s.p == ',') { s.p++; continue; }
        break;
    }
    Tcl_SetObjResult(ip, Tcl_ObjPrintf("JSON object has no member \"%s\"", wanted));
    return TCL_ERROR;
bad:
    Tcl_SetObjResult(ip, Tcl_NewStringObj("invalid JSON object", -1));
    return TCL_ERROR;
}

static int json_items_cmd(void *unused, Tcl_Interp *ip, Tcl_Size argc, Tcl_Obj *const argv[]) {
    (void)unused;
    if (argc != 2) { Tcl_WrongNumArgs(ip, 1, argv, "json-array"); return TCL_ERROR; }
    Tcl_Size n;
    const char *text = Tcl_GetStringFromObj(argv[1], &n);
    Parser s = { text, text + n, NULL };
    Tcl_Obj *result = Tcl_NewListObj(0, NULL);
    skip_space(&s);
    if (s.p >= s.end || *s.p != '[') goto bad;
    s.p++;
    skip_space(&s);
    if (s.p < s.end && *s.p == ']') { Tcl_SetObjResult(ip, result); return TCL_OK; }
    for (;;) {
        skip_space(&s);
        const char *start = s.p;
        Tcl_Obj *value = parse_value(&s, 1);
        if (!value) goto bad;
        Tcl_IncrRefCount(value);
        Tcl_DecrRefCount(value);
        Tcl_ListObjAppendElement(NULL, result, Tcl_NewStringObj(start, (Tcl_Size)(s.p - start)));
        skip_space(&s);
        if (s.p < s.end && *s.p == ',') { s.p++; continue; }
        if (s.p < s.end && *s.p == ']') { Tcl_SetObjResult(ip, result); return TCL_OK; }
        break;
    }
bad:
    Tcl_IncrRefCount(result);
    Tcl_DecrRefCount(result);
    Tcl_SetObjResult(ip, Tcl_NewStringObj("invalid JSON array", -1));
    return TCL_ERROR;
}

static int json_quote_cmd(void *unused, Tcl_Interp *ip, Tcl_Size argc, Tcl_Obj *const argv[]) {
    (void)unused;
    if (argc != 2) { Tcl_WrongNumArgs(ip, 1, argv, "string"); return TCL_ERROR; }
    Tcl_Size n;
    const unsigned char *text = (const unsigned char *)Tcl_GetStringFromObj(argv[1], &n);
    Tcl_DString out;
    Tcl_DStringInit(&out);
    Tcl_DStringAppend(&out, "\"", 1);
    for (Tcl_Size i = 0; i < n; i++) {
        unsigned char c = text[i];
        char buffer[8];
        if (c == '"') Tcl_DStringAppend(&out, "\\\"", 2);
        else if (c == '\\') Tcl_DStringAppend(&out, "\\\\", 2);
        else if (c == '\n') Tcl_DStringAppend(&out, "\\n", 2);
        else if (c == '\r') Tcl_DStringAppend(&out, "\\r", 2);
        else if (c == '\t') Tcl_DStringAppend(&out, "\\t", 2);
        else if (c < 0x20) { snprintf(buffer, sizeof buffer, "\\u%04x", c); Tcl_DStringAppend(&out, buffer, 6); }
        else if (c == 0xC0 && i + 1 < n && text[i + 1] == 0x80) { Tcl_DStringAppend(&out, "\\u0000", 6); i++; } /* Tcl's NUL */
        else Tcl_DStringAppend(&out, (const char *)&text[i], 1);
    }
    Tcl_DStringAppend(&out, "\"", 1);
    Tcl_DStringResult(ip, &out);
    return TCL_OK;
}

static int tk_init_cmd(void *unused, Tcl_Interp *ip, Tcl_Size argc, Tcl_Obj *const argv[]) {
    (void)unused; (void)argc; (void)argv;
    return Tk_Init(ip);
}

/* Another LeanWrite process owns the recovery copies that carry its process id. */
static int running_cmd(void *unused, Tcl_Interp *ip, Tcl_Size argc, Tcl_Obj *const argv[]) {
    (void)unused;
    int pid = 0, same = 0;
    if (argc != 2) { Tcl_WrongNumArgs(ip, 1, argv, "pid"); return TCL_ERROR; }
    if (Tcl_GetIntFromObj(ip, argv[1], &pid) != TCL_OK) return TCL_ERROR;
#ifdef _WIN32
    static wchar_t mine[32768], other[32768];
    DWORD size = 32768, status = 0, n = GetModuleFileNameW(NULL, mine, 32768);
    HANDLE process = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, (DWORD)pid);
    if (process) {
        same = n && n < 32768 && GetExitCodeProcess(process, &status) && status == STILL_ACTIVE
            && QueryFullProcessImageNameW(process, 0, other, &size) && _wcsicmp(mine, other) == 0;
        CloseHandle(process);
    }
#else
    char link[64], mine[PATH_MAX], other[PATH_MAX];
    snprintf(link, sizeof link, "/proc/%d/exe", pid);
    ssize_t a = readlink("/proc/self/exe", mine, sizeof mine), b = readlink(link, other, sizeof other);
    same = a > 0 && a == b && memcmp(mine, other, (size_t)a) == 0;
#endif
    Tcl_SetObjResult(ip, Tcl_NewBooleanObj(same));
    return TCL_OK;
}

#ifdef _WIN32
/* Not through cmd.exe: a web address may contain characters that cmd.exe would act on. */
static int shell_open_cmd(void *unused, Tcl_Interp *ip, Tcl_Size argc, Tcl_Obj *const argv[]) {
    (void)unused;
    if (argc != 2) { Tcl_WrongNumArgs(ip, 1, argv, "target"); return TCL_ERROR; }
    wchar_t target[32768];
    if (!MultiByteToWideChar(CP_UTF8, 0, Tcl_GetString(argv[1]), -1, target, 32768)
        || (INT_PTR)ShellExecuteW(NULL, L"open", target, NULL, NULL, SW_SHOWNORMAL) <= 32) {
        Tcl_SetObjResult(ip, Tcl_NewStringObj("Windows could not open it.", -1));
        return TCL_ERROR;
    }
    return TCL_OK;
}
#endif

/* ---- startup ---------------------------------------------------------------------- */

static void fail(const char *message) {
#ifdef _WIN32
    wchar_t wide[2048];
    MultiByteToWideChar(CP_UTF8, 0, message, -1, wide, 2048);
    wide[2047] = 0;
    MessageBoxW(NULL, wide, L"LeanWrite", MB_ICONERROR | MB_OK);
#endif
    fprintf(stderr, "LeanWrite: %s\n", message);
}

static void set_variable(const char *name, const char *value) {
#ifdef _WIN32
    /* Both the C runtime's copy and the process environment block (UTF-8 paths). */
    wchar_t wname[64], wvalue[4200];
    MultiByteToWideChar(CP_UTF8, 0, name, -1, wname, 64);
    MultiByteToWideChar(CP_UTF8, 0, value, -1, wvalue, 4200);
    SetEnvironmentVariableW(wname, wvalue);
    _wputenv_s(wname, wvalue);
#else
    setenv(name, value, 1);
#endif
}

static int run(int argc, char **argv, const char *exe) {
    char directory[4096], path[4200];
    if (strlen(exe) >= sizeof directory) { fail("Executable path too long."); return 1; }
    strcpy(directory, exe);
    char *slash = strrchr(directory, '/');
#ifdef _WIN32
    char *back = strrchr(directory, '\\');
    if (!slash || (back && back > slash)) slash = back;
#endif
    if (!slash) { fail("Cannot determine the program folder."); return 1; }
    *slash = 0;
    /* Bundled Tcl/Tk script libraries, never a system installation. */
    snprintf(path, sizeof path, "%s/" LW_RESOURCES "/tcl9.0", directory);
    set_variable("TCL_LIBRARY", path);
    snprintf(path, sizeof path, "%s/" LW_RESOURCES "/tk9.0", directory);
    set_variable("TK_LIBRARY", path);
    Tcl_FindExecutable(exe);
    Tcl_Interp *interp = Tcl_CreateInterp();
    Tcl_Obj *args = Tcl_NewListObj(0, NULL);
    for (int i = 1; i < argc; i++) Tcl_ListObjAppendElement(NULL, args, Tcl_NewStringObj(argv[i], -1));
    Tcl_SetVar2Ex(interp, "argv", NULL, args, TCL_GLOBAL_ONLY);
    Tcl_SetVar2Ex(interp, "argc", NULL, Tcl_NewWideIntObj(argc - 1), TCL_GLOBAL_ONLY);
    Tcl_SetVar2Ex(interp, "argv0", NULL, Tcl_NewStringObj(exe, -1), TCL_GLOBAL_ONLY);
    Tcl_SetVar(interp, "tcl_interactive", "0", TCL_GLOBAL_ONLY);
    snprintf(path, sizeof path, "%s/" LW_RESOURCES, directory);
    Tcl_SetVar(interp, "lw_resources", path, TCL_GLOBAL_ONLY);
    if (Tcl_Init(interp) != TCL_OK) { fail(Tcl_GetStringResult(interp)); return 1; }
    Tcl_CreateObjCommand2(interp, "lw_tk_init", tk_init_cmd, NULL, NULL);
    Tcl_CreateObjCommand2(interp, "lw_json_parse", json_parse_cmd, NULL, NULL);
    Tcl_CreateObjCommand2(interp, "lw_json_raw", json_raw_cmd, NULL, NULL);
    Tcl_CreateObjCommand2(interp, "lw_json_items", json_items_cmd, NULL, NULL);
    Tcl_CreateObjCommand2(interp, "lw_json_quote", json_quote_cmd, NULL, NULL);
    Tcl_CreateObjCommand2(interp, "lw_running", running_cmd, NULL, NULL);
#ifdef _WIN32
    Tcl_CreateObjCommand2(interp, "lw_shell_open", shell_open_cmd, NULL, NULL);
#endif
    lw_images_init(interp);
    snprintf(path, sizeof path, "%s/" LW_RESOURCES "/leanwrite.tcl", directory);
    if (Tcl_EvalFile(interp, path) != TCL_OK) {
        const char *info = Tcl_GetVar(interp, "errorInfo", TCL_GLOBAL_ONLY);
        fail(info ? info : Tcl_GetStringResult(interp));
        return 1;
    }
    /* leanwrite.tcl returns after building the first window; a self-test exits itself. */
    Tk_MainLoop();
    Tcl_Exit(0);
    return 0;
}

#ifdef _WIN32
int main(void) {
    SetProcessDPIAware(); /* sharp text on scaled displays; Tk reads the real resolution */
    /* UTF-8 arguments and program path, whatever the ANSI code page is. */
    int argc = 0;
    wchar_t **wargv = CommandLineToArgvW(GetCommandLineW(), &argc);
    char **argv = calloc((size_t)argc + 1, sizeof *argv);
    for (int i = 0; wargv && argv && i < argc; i++) {
        int n = WideCharToMultiByte(CP_UTF8, 0, wargv[i], -1, NULL, 0, NULL, NULL);
        argv[i] = malloc((size_t)n);
        WideCharToMultiByte(CP_UTF8, 0, wargv[i], -1, argv[i], n, NULL, NULL);
    }
    static wchar_t module[32768];
    static char exe[4 * 32768];
    DWORD n = GetModuleFileNameW(NULL, module, 32768);
    if (!argv || n == 0 || n >= 32768 || !WideCharToMultiByte(CP_UTF8, 0, module, -1, exe, sizeof exe, NULL, NULL)) {
        fail("Cannot determine the executable path.");
        return 1;
    }
    for (char *p = exe; *p; p++) if (*p == '\\') *p = '/';
    return run(argc, argv, exe);
}
#else
int main(int argc, char **argv) {
    static char exe[PATH_MAX];
    ssize_t n = readlink("/proc/self/exe", exe, sizeof exe - 1);
    if (n <= 0 || (size_t)n >= sizeof exe - 1) { fail("Cannot determine the executable path."); return 1; }
    exe[n] = 0;
    return run(argc, argv, exe);
}
#endif
