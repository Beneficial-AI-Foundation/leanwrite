#!/usr/bin/env python3
"""Release build of LeanWrite: Lean -> C -> native app, for macOS, Linux and Windows.

macOS:   python3 SRC/TOOLS/build_release.py --toolchain LEAN --compat-libs DIR
Linux:   python3 SRC/TOOLS/build_release.py --toolchain LEAN --tcltk-prefix DIR
Windows: python  SRC/TOOLS/build_release.py --toolchain LEAN --tcltk-prefix DIR --mingw-sysroot DIR

The Lean engine (leanwriteCore) is the same program everywhere: the production modules
under SRC/LEAN/CODE are compiled to C by `lean -c`, then compiled and linked by the
toolchain's `leanc`, with build paths mapped out of the binaries. The unit tests
(Tests.lean) are compiled the same way and run against it.

macOS:   the AppKit adapter (SRC/NATIVE, Max's app) around it: dist/LeanWrite.app, the same
         bundle layout as SRC/TOOLS/build.sh, plus Resources/Licenses. --compat-libs is a
         directory with static libgmp.a and libuv.a built for macOS 14 and their licence
         texts in licenses/ (SRC/TOOLS/release_macos.sh builds them from pinned sources).
Linux:   the Tcl/Tk adapter (SRC/PORTABLE) around it: dist/LeanWrite/{bin,lib,share}.
         --tcltk-prefix is a Tcl/Tk 9.0.4 install prefix (lib/libtcl9.0.so, lib/libtcl9tk9.0.so).
Windows: the Tcl/Tk adapter: dist/LeanWrite/{LeanWrite.exe,leanwriteCore.exe,*.dll,lib,...}
         and the deterministic dist/LeanWrite-windows-x86_64.zip. --tcltk-prefix is a MinGW
         Tcl/Tk 9.0.4 prefix, --mingw-sysroot the MSYS2 CLANG64 root that built it.

Self-tests run on every platform before anything is packed: the Lean unit tests, the
Python protocol tests (macOS, Linux), the AppKit headless tests (macOS) and
`LeanWrite --self-test` (Linux, Windows); --gui-test adds the GUI self-test.

--proof-record FILE ships the proof record (the verification.json that check_proofs.py has
just regenerated) in the release: LeanWrite.app/Contents/Resources/verification.json on
macOS, LeanWrite/verification.json on Linux and Windows.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CODE = ROOT / 'SRC/LEAN/CODE'
NATIVE = ROOT / 'SRC/NATIVE'
PORTABLE = ROOT / 'SRC/PORTABLE'
BUILD = ROOT / 'tmp/release'
DIST = ROOT / 'dist'
VERSION = '0.4.1'
WINDOWS = sys.platform == 'win32'
EXE = '.exe' if WINDOWS else ''
# Python protocol tests (they start ROOT/.lake/build/bin/leanwriteCore; select() on pipes: not Windows).
PYTHON_TESTS = ['integration.py', 'extended.py', 'interchange.py', 'rename.py', 'guarantees.py']


def run(*args, cwd=ROOT, env=None):
    print('+', ' '.join(map(str, args)), flush=True)
    subprocess.run(list(map(str, args)), cwd=cwd, check=True, env=env)


def modules():
    """{module: path} of SRC/LEAN/CODE and the import order of everything leanwriteCore and Tests need."""
    found = {'.'.join(p.relative_to(CODE).with_suffix('').parts): p for p in sorted(CODE.rglob('*.lean'))}
    edges = {}
    for name, path in found.items():
        imports = re.findall(r'^import\s+([^\n]+)', path.read_text(encoding='utf-8'), re.M)
        edges[name] = [i for line in imports for i in line.split() if i in found]
    order = []

    def visit(name):
        if name not in order:
            for dependency in edges[name]:
                visit(dependency)
            order.append(name)
    visit('LeanWrite.Main')
    visit('Tests')
    return found, edges, order


def closure(edges, root):
    seen, stack = [], [root]
    while stack:
        name = stack.pop()
        if name not in seen:
            seen.append(name)
            stack.extend(edges[name])
    return set(seen)


def prefix_maps(toolchain):
    lean = str(toolchain)
    maps = ['-ffile-prefix-map=' + str(ROOT) + '=.', '-ffile-prefix-map=' + lean + '=/lean']
    if WINDOWS:
        # leanc spells its include directory with a lower-case drive letter.
        maps.append('-ffile-prefix-map=' + lean[:1].lower() + lean[1:] + '=/lean')
    return maps


def build_engine(toolchain, link_flags):
    """Compile the Lean modules; link bin/leanwriteCore and bin/leanwriteTests under BUILD."""
    found, edges, order = modules()
    olean, csrc, objects, binaries = BUILD / 'olean', BUILD / 'c', BUILD / 'o', BUILD / 'bin'
    for folder in (olean, csrc, objects, binaries):
        shutil.rmtree(folder, ignore_errors=True)
        folder.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(olean))
    lean = toolchain / ('bin/lean' + EXE)
    leanc = toolchain / ('bin/leanc' + EXE)
    for name in order:
        parts = name.split('.')
        out = olean.joinpath(*parts).with_suffix('.olean')
        c_file = csrc.joinpath(*parts).with_suffix('.c')
        out.parent.mkdir(parents=True, exist_ok=True)
        c_file.parent.mkdir(parents=True, exist_ok=True)
        run(lean, '-R', CODE, '-o', out, '-c', c_file, found[name], env=env)
        obj = objects / (name + '.o')
        run(leanc, '-c', '-O3', '-DNDEBUG', *prefix_maps(toolchain), '-o', obj, c_file)
    core = [objects / (n + '.o') for n in order if n in closure(edges, 'LeanWrite.Main')]
    tests = [objects / (n + '.o') for n in order if n in closure(edges, 'Tests')]
    run(leanc, '-o', binaries / ('leanwriteCore' + EXE), *core, *link_flags)
    run(leanc, '-o', binaries / ('leanwriteTests' + EXE), *tests, *link_flags)
    run(binaries / ('leanwriteTests' + EXE))
    return binaries / ('leanwriteCore' + EXE)


def protocol_tests(core):
    """Max's Python tests of the engine's JSON boundary, against this build of the engine."""
    lake_bin = ROOT / '.lake/build/bin'
    lake_bin.mkdir(parents=True, exist_ok=True)
    shutil.copy2(core, lake_bin / 'leanwriteCore')
    (ROOT / 'tmp/phase-work').mkdir(parents=True, exist_ok=True)  # extended.py writes a benchmark there
    for name in PYTHON_TESTS:
        run(sys.executable, ROOT / 'SRC/TEST' / name)


def copy_tree(source, target):
    shutil.copytree(source, target, symlinks=False)


def proof_record(options, target):
    """Copy the --proof-record file (if any) to target/verification.json."""
    if options.proof_record:
        shutil.copy2(options.proof_record, target / 'verification.json')


def lean_licenses(toolchain, target):
    target.mkdir(parents=True, exist_ok=True)
    shutil.copy2(toolchain / 'LICENSE', target / 'Lean-LICENSE')
    # Lean's LICENSES also covers the GMP, libuv (and on Windows LLVM libc++/libunwind and
    # MinGW-w64 runtime) code linked from its toolchain.
    shutil.copy2(toolchain / 'LICENSES', target / 'Lean-dependencies.txt')


# ---------------------------------------------------------------------------------------
# macOS: Max's AppKit app

def build_macos(options, toolchain):
    os.environ['MACOSX_DEPLOYMENT_TARGET'] = '14.0'
    compat = options.compat_libs.resolve() if options.compat_libs else None
    if not compat or not all((compat / n).exists() for n in ('libgmp.a', 'libuv.a')):
        raise SystemExit('Supply --compat-libs with libgmp.a and libuv.a built for macOS 14 (see release_macos.sh).')
    core = build_engine(toolchain, ['-L', compat, '-Wl,-S'])
    protocol_tests(core)
    sdk = subprocess.check_output(['/usr/bin/xcrun', '--show-sdk-path'], text=True).strip()
    clang = ['/usr/bin/clang', '-isysroot', sdk, '-mmacosx-version-min=14.0', '-fobjc-arc', '-O2', '-Wall', '-Wextra',
             '-Wno-unused-parameter', '-ffile-prefix-map=' + str(ROOT) + '=.']
    native = BUILD / 'native'
    shutil.rmtree(native, ignore_errors=True)
    native.mkdir(parents=True)
    sources = ['App.m', 'Bridge.m', 'Layout.m', 'Features.m', 'Interchange.m', 'Office.m', 'Smoke.m']
    for name in sources + ['HeadlessTests.m']:
        run(*clang, '-c', NATIVE / name, '-o', native / (name + '.o'))
    frameworks = ['-framework', 'Cocoa', '-framework', 'UniformTypeIdentifiers', '-framework', 'PDFKit', '-lz']
    # Native headless tests (the engine through the Objective-C bridge), as in `make test`.
    tests = native / 'native-tests'
    run(*clang, native / 'HeadlessTests.m.o', native / 'Bridge.m.o', '-framework', 'Cocoa', '-o', tests)
    output = BUILD / 'native-tests-output'
    shutil.rmtree(output, ignore_errors=True)
    run(tests, core, output)
    app = DIST / 'LeanWrite.app'
    shutil.rmtree(app, ignore_errors=True)
    contents = app / 'Contents'
    (contents / 'MacOS').mkdir(parents=True)
    resources = contents / 'Resources'
    resources.mkdir()
    run(*clang, *[native / (n + '.o') for n in sources], *frameworks, '-Wl,-S', '-o', contents / 'MacOS/LeanWrite')
    shutil.copy2(core, contents / 'MacOS/leanwriteCore')
    # The same bundle as SRC/TOOLS/build.sh.
    shutil.copy2(NATIVE / 'Info.plist', contents / 'Info.plist')
    plist = contents / 'Info.plist'
    if subprocess.run(['/usr/libexec/PlistBuddy', '-c', 'Set :CFBundleIconFile LeanWrite.icns', plist],
                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
        run('/usr/libexec/PlistBuddy', '-c', 'Add :CFBundleIconFile string LeanWrite.icns', plist)
    shutil.copy2(NATIVE / 'PagesConvert.applescript', resources / 'PagesConvert.applescript')
    shutil.copy2(ROOT / 'LeanWrite.pdf', resources / 'LeanWrite.pdf')
    shutil.copy2(ROOT / 'assets/icons/LeanWrite.icns', resources / 'LeanWrite.icns')
    for sample in sorted((ROOT / 'examples').iterdir()):
        if sample.suffix in ('.rtf', '.leanwrite', '.json'):
            shutil.copy2(sample, resources / sample.name)
    licenses = resources / 'Licenses'
    lean_licenses(toolchain, licenses)
    for text in sorted((compat / 'licenses').glob('*')):
        shutil.copy2(text, licenses / text.name)
    proof_record(options, resources)
    check_plist_icon(contents / 'Info.plist')
    run('/usr/bin/codesign', '--force', '--sign', '-', contents / 'MacOS/leanwriteCore')
    run('/usr/bin/codesign', '--force', '--sign', '-', app)
    run('/usr/bin/codesign', '--verify', '--deep', '--strict', app)
    print('Built:', app)


def check_plist_icon(path):
    import plistlib
    with path.open('rb') as stream:
        info = plistlib.load(stream)
    if info.get('CFBundleIconFile') != 'LeanWrite.icns' or info.get('CFBundleShortVersionString') != VERSION:
        raise SystemExit(f'{path}: expected CFBundleIconFile LeanWrite.icns and version {VERSION}')


# ---------------------------------------------------------------------------------------
# Linux and Windows: the Tcl/Tk adapter

def portable_resources(toolchain, prefix, resources, licenses):
    resources.mkdir(parents=True, exist_ok=True)
    for name in ('tcl9.0', 'tk9.0', 'tcl9'):
        if (prefix / 'lib' / name).exists():
            copy_tree(prefix / 'lib' / name, resources / name)
    shutil.copy2(PORTABLE / 'leanwrite.tcl', resources / 'leanwrite.tcl')
    shutil.copy2(ROOT / 'LeanWrite.pdf', resources / 'LeanWrite.pdf')
    shutil.copy2(ROOT / 'assets/icons/option-c-writers-quill.png', resources / 'leanwrite.png')
    lean_licenses(toolchain, licenses)
    for name in ('Tcl-license.terms', 'Tk-license.terms'):
        shutil.copy2(PORTABLE / 'licenses' / name, licenses / name)


def self_test(executable, gui):
    """The adapter's self-tests; a GUI-subsystem program on Windows, so output goes through pipes."""
    for flag in ['--self-test'] + (['--gui-self-test'] if gui else []):
        print('+', executable, flag, flush=True)
        test = subprocess.run([str(executable), flag], cwd=ROOT, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        sys.stdout.flush()
        sys.stdout.buffer.write(test.stdout)
        sys.stdout.buffer.flush()
        if test.returncode:
            raise SystemExit(f'{executable.name} {flag} failed with exit status {test.returncode}')


def build_linux(options, toolchain):
    prefix = options.tcltk_prefix.resolve()
    for name in ('libtcl9.0.so', 'libtcl9tk9.0.so'):
        if not (prefix / 'lib' / name).exists():
            raise SystemExit(f'--tcltk-prefix must be a Tcl/Tk 9.0.4 prefix containing lib/{name}.')
    core = build_engine(toolchain, ['-Wl,--build-id=none'])
    protocol_tests(core)
    tree = DIST / 'LeanWrite'
    shutil.rmtree(tree, ignore_errors=True)
    binaries, libraries = tree / 'bin', tree / 'lib'
    resources, licenses = tree / 'share/leanwrite', tree / 'share/licenses/leanwrite'
    for folder in (binaries, libraries):
        folder.mkdir(parents=True)
    for name in ('libtcl9.0.so', 'libtcl9tk9.0.so'):
        shutil.copy2(prefix / 'lib' / name, libraries / name)
    portable_resources(toolchain, prefix, resources, licenses)
    copy_tree(ROOT / 'examples', resources / 'examples')
    shutil.copy2(core, binaries / 'leanwriteCore')
    # Lean's static libraries carry debug information; the release does not need it.
    run('strip', '--strip-debug', binaries / 'leanwriteCore')
    cc = os.environ.get('CC', 'cc')
    run(cc, '-O2', '-Wall', '-Wextra', '-ffile-prefix-map=' + str(ROOT) + '=.', '-I', prefix / 'include',
        '-o', binaries / 'LeanWrite', PORTABLE / 'launcher.c', '-L', libraries, '-ltcl9.0', '-ltcl9tk9.0',
        '-Wl,-rpath,$ORIGIN/../lib', '-Wl,--build-id=none')
    (tree / 'share/applications').mkdir(parents=True)
    (tree / 'share/applications/leanwrite.desktop').write_text(
        '[Desktop Entry]\nType=Application\nName=LeanWrite\nComment=Word processor with a Lean core\n'
        'Exec=LeanWrite %F\nTryExec=LeanWrite\nIcon=leanwrite\nTerminal=false\n'
        'Categories=Office;WordProcessor;\nMimeType=text/rtf;text/plain;\n')
    (tree / 'share/icons/hicolor/512x512/apps').mkdir(parents=True)
    shutil.copy2(resources / 'leanwrite.png', tree / 'share/icons/hicolor/512x512/apps/leanwrite.png')
    shutil.copy2(PORTABLE / 'README.txt', tree / 'README.txt')
    proof_record(options, tree)
    self_test(binaries / 'LeanWrite', options.gui_test)
    print('Built:', tree)


WINDOWS_DLLS = ('tcl90.dll', 'tcl9tk90.dll')
# DLLs Windows 10 1903+ / Server 2022 provides (icu.dll is the system ICU Lean links against).
WINDOWS_SYSTEM_DLLS = {'kernel32.dll', 'user32.dll', 'gdi32.dll', 'advapi32.dll', 'shell32.dll',
                       'ole32.dll', 'oleaut32.dll', 'comdlg32.dll', 'comctl32.dll', 'imm32.dll',
                       'winspool.drv', 'netapi32.dll', 'userenv.dll', 'ws2_32.dll', 'psapi.dll',
                       'iphlpapi.dll', 'dbghelp.dll', 'crypt32.dll', 'bcrypt.dll', 'ucrtbase.dll',
                       'icu.dll', 'shlwapi.dll', 'uxtheme.dll', 'msimg32.dll', 'ntdll.dll'}


def pe_imports(path):
    """Names of the DLLs a PE image imports (import directory only)."""
    import struct
    data = Path(path).read_bytes()
    pe = struct.unpack_from('<I', data, 0x3C)[0]
    sections = struct.unpack_from('<H', data, pe + 6)[0]
    optional = pe + 24
    size = struct.unpack_from('<H', data, pe + 20)[0]
    magic = struct.unpack_from('<H', data, optional)[0]
    directories = optional + (112 if magic == 0x20B else 96)
    rva = struct.unpack_from('<I', data, directories + 8)[0]
    table = [struct.unpack_from('<IIII', data, pe + 24 + size + 40 * i + 8) for i in range(sections)]

    def offset(address):
        for virtual_size, virtual, raw_size, raw in table:
            if virtual <= address < virtual + max(virtual_size, raw_size):
                return raw + address - virtual
        raise ValueError(f'{path}: RVA {address:#x} outside sections')
    names, entry = [], offset(rva)
    while True:
        fields = struct.unpack_from('<IIIII', data, entry)
        if not any(fields):
            return names
        start = offset(fields[3])
        names.append(data[start:data.index(b'\0', start)].decode('ascii'))
        entry += 20


def build_windows(options, toolchain):
    prefix = options.tcltk_prefix.resolve()
    sysroot = options.mingw_sysroot.resolve() if options.mingw_sysroot else None
    if not sysroot or not (sysroot / 'bin/clang.exe').exists():
        raise SystemExit('Supply --mingw-sysroot with the MSYS2 CLANG64 root (bin/clang.exe).')
    for name in WINDOWS_DLLS:
        if not (prefix / 'bin' / name).exists():
            raise SystemExit(f'--tcltk-prefix must be a Tcl/Tk 9.0.4 MinGW prefix containing bin/{name}.')
    no_stamp = ['-Wl,--no-insert-timestamp', '-Wl,--build-id=none']
    core = build_engine(toolchain, no_stamp)
    tree = DIST / 'LeanWrite'
    shutil.rmtree(tree, ignore_errors=True)
    tree.mkdir(parents=True)
    for name in WINDOWS_DLLS:
        shutil.copy2(prefix / 'bin' / name, tree / name)
    portable_resources(toolchain, prefix, tree / 'lib', tree / 'licenses')
    copy_tree(ROOT / 'examples', tree / 'examples')
    shutil.copy2(core, tree / 'leanwriteCore.exe')
    # The launcher is plain C + Tcl/Tk: the CLANG64 toolchain that built Tcl/Tk compiles and
    # links it, as a GUI-subsystem program without timestamps or build paths.
    run(sysroot / 'bin/clang.exe', '-O2', '-Wall', '-Wextra', '-ffile-prefix-map=' + str(ROOT) + '=.',
        '-I', prefix / 'include', '-o', tree / 'LeanWrite.exe', PORTABLE / 'launcher.c',
        '-L', prefix / 'lib', '-ltcl90', '-ltcl9tk90', '-mwindows', *no_stamp)
    for image in ['LeanWrite.exe', 'leanwriteCore.exe', *WINDOWS_DLLS]:
        names = pe_imports(tree / image)
        foreign = [n for n in names if n.lower() not in WINDOWS_SYSTEM_DLLS | set(WINDOWS_DLLS)
                   and not n.lower().startswith('api-ms-win-crt-')]
        print(image, 'imports', ', '.join(names))
        if foreign:
            raise SystemExit(f'{image} needs DLLs that are not shipped: {", ".join(foreign)}')
    crt = sysroot / 'share/licenses/crt'
    if crt.is_dir():
        for item in sorted(crt.iterdir()):
            if item.is_file():
                shutil.copy2(item, tree / 'licenses' / ('mingw-w64-' + item.name))
    shutil.copy2(PORTABLE / 'README.txt', tree / 'README.txt')
    proof_record(options, tree)
    self_test(tree / 'LeanWrite.exe', options.gui_test)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from pack_zip import deterministic_zip
    epoch = int(os.environ.get('SOURCE_DATE_EPOCH', '315532800'))
    deterministic_zip(tree, DIST / 'LeanWrite-windows-x86_64.zip', epoch)
    print('Built:', tree)
    print('Archive:', DIST / 'LeanWrite-windows-x86_64.zip')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--toolchain', type=Path, required=True, help='Lean 4.35.0-rc3 toolchain directory')
    parser.add_argument('--compat-libs', type=Path, help='macOS: static libgmp.a/libuv.a for macOS 14 and licenses/')
    parser.add_argument('--tcltk-prefix', type=Path, help='Linux/Windows: Tcl/Tk 9.0.4 install prefix')
    parser.add_argument('--mingw-sysroot', type=Path, help='Windows: MSYS2 CLANG64 root')
    parser.add_argument('--gui-test', action='store_true', help='also run the GUI self-test (needs a display)')
    parser.add_argument('--proof-record', type=Path, help='verification.json to ship in the release (from check_proofs.py)')
    options = parser.parse_args()
    if options.proof_record:
        options.proof_record = options.proof_record.resolve()
        if not options.proof_record.is_file():
            parser.error('--proof-record: no such file: ' + str(options.proof_record))
    toolchain = options.toolchain.resolve()
    if not (toolchain / ('bin/lean' + EXE)).exists():
        parser.error('--toolchain must contain bin/lean' + EXE)
    if (ROOT / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.35.0-rc3':
        parser.error('lean-toolchain changed; update the release recipes')
    BUILD.mkdir(parents=True, exist_ok=True)
    DIST.mkdir(exist_ok=True)
    if sys.platform == 'darwin':
        build_macos(options, toolchain)
    elif WINDOWS:
        if not options.tcltk_prefix:
            parser.error('--tcltk-prefix is required on Windows')
        build_windows(options, toolchain)
    elif sys.platform.startswith('linux'):
        if not options.tcltk_prefix:
            parser.error('--tcltk-prefix is required on Linux')
        build_linux(options, toolchain)
    else:
        parser.error('Unsupported platform: ' + sys.platform)


if __name__ == '__main__':
    main()
