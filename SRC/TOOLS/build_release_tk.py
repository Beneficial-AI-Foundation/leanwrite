#!/usr/bin/env python3
"""Release build of LeanWrite for Linux and Windows: the Lean engine with a Tcl/Tk window.

Linux:   python3 SRC/TOOLS/build_release_tk.py --toolchain LEAN --tcltk-prefix DIR [--gui-test]
Windows: python  SRC/TOOLS/build_release_tk.py --toolchain LEAN --tcltk-prefix DIR --mingw-sysroot DIR

The Lean engine (leanwriteCore) is the same program as in the macOS app: the modules under
SRC/LEAN/CODE are compiled to C by `lean -c`, then compiled and linked by the toolchain's
`leanc`, with build paths mapped out of the binaries. SRC/TK is the window around it.

Linux:   dist/LeanWrite/{bin,lib,share}. --tcltk-prefix is a Tcl/Tk 9.0.4 install prefix
         (lib/libtcl9.0.so, lib/libtcl9tk9.0.so); Debian's libjpeg62-turbo-dev supplies the
         static JPEG decoder.
Windows: dist/LeanWrite/{LeanWrite.exe,leanwriteCore.exe,*.dll,lib,...} and the deterministic
         dist/LeanWrite-windows-x86_64.zip. --tcltk-prefix is a MinGW Tcl/Tk 9.0.4 prefix,
         --mingw-sysroot the MSYS2 CLANG64 root that built it.

Before anything is packed this runs the Lean unit tests (Tests.lean), the Python protocol
tests of the engine (on Windows through SRC/TK/run_test_windows.py) and the packed program's own
`LeanWrite --self-test`; --gui-test adds `LeanWrite --gui-self-test`, which needs a display.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_release import BUILD, CODE, DIST, ROOT, PYTHON_TESTS, closure, modules, run  # noqa: E402
import version as release_version  # noqa: E402

TK = ROOT / 'SRC/TK'
WINDOWS = sys.platform == 'win32'
EXE = '.exe' if WINDOWS else ''
LIBJPEG = Path('/usr/lib/x86_64-linux-gnu/libjpeg.a')
LIBJPEG_LICENSE = Path('/usr/share/doc/libjpeg62-turbo-dev/copyright')


def build_engine(toolchain, link_flags):
    """Compile the Lean modules; link leanwriteCore and leanwriteTests under BUILD/bin; run the unit tests."""
    found, edges, order = modules()
    olean, csrc, objects, binaries = BUILD / 'olean', BUILD / 'c', BUILD / 'o', BUILD / 'bin'
    for folder in (olean, csrc, objects, binaries):
        shutil.rmtree(folder, ignore_errors=True)
        folder.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(olean))
    lean, leanc = toolchain / ('bin/lean' + EXE), toolchain / ('bin/leanc' + EXE)
    maps = ['-ffile-prefix-map=' + str(ROOT) + '=.', '-ffile-prefix-map=' + str(toolchain) + '=/lean']
    if WINDOWS:
        # leanc spells its include directory with a lower-case drive letter.
        maps.append('-ffile-prefix-map=' + str(toolchain)[:1].lower() + str(toolchain)[1:] + '=/lean')
    for name in order:
        parts = name.split('.')
        out = olean.joinpath(*parts).with_suffix('.olean')
        c_file = csrc.joinpath(*parts).with_suffix('.c')
        out.parent.mkdir(parents=True, exist_ok=True)
        c_file.parent.mkdir(parents=True, exist_ok=True)
        run(lean, '-R', CODE, '-o', out, '-c', c_file, found[name], env=env)
        run(leanc, '-c', '-O3', '-DNDEBUG', *maps, '-o', objects / (name + '.o'), c_file)
    for program, root in (('leanwriteCore', 'LeanWrite.Main'), ('leanwriteTests', 'Tests')):
        run(leanc, '-o', binaries / (program + EXE), *[objects / (n + '.o') for n in order if n in closure(edges, root)], *link_flags)
    run(binaries / ('leanwriteTests' + EXE))
    return binaries / ('leanwriteCore' + EXE)


def protocol_tests(core):
    """The Python tests of the engine's JSON boundary (`make test`), against this build of the engine."""
    lake_bin = ROOT / '.lake/build/bin'
    lake_bin.mkdir(parents=True, exist_ok=True)
    shutil.copy2(core, lake_bin / ('leanwriteCore' + EXE))
    (ROOT / 'tmp/phase-work/native').mkdir(parents=True, exist_ok=True)
    for name in PYTHON_TESTS:
        # The tests read their UTF-8 files with the default encoding.
        runner = ['-X', 'utf8', TK / 'run_test_windows.py'] if WINDOWS else []
        run(sys.executable, *runner, ROOT / 'SRC/TEST' / name)


def install_resources(toolchain, prefix, resources, licenses):
    resources.mkdir(parents=True, exist_ok=True)
    licenses.mkdir(parents=True, exist_ok=True)
    # Tcl's network packages (http and its cookie jar) are left out: leanwrite.tcl has no
    # `package require` and opens no socket, so nothing here uses them.
    for name in ('tcl9.0', 'tk9.0', 'tcl9'):
        if (prefix / 'lib' / name).exists():
            shutil.copytree(prefix / 'lib' / name, resources / name, ignore=shutil.ignore_patterns('http-*.tm', 'http', 'http[0-9]*', 'cookiejar*'))
    for left in resources.rglob('*'):
        if left.name.startswith(('http', 'cookiejar')):
            raise SystemExit(f'a network package is still in the release: {left}')
    for name in ('leanwrite.tcl', 'selftest.tcl'):
        shutil.copy2(TK / name, resources / name)
    # For the About box: the release version and build number (SRC/DATA/version.txt, checked
    # against every other copy by version.py) and the toolchain.
    version, build = release_version.check()
    lean = (ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip().rpartition(':')[2]
    (resources / 'version.txt').write_bytes(f'{version}\nLean {lean.removeprefix("v")}\n{build}\n'.encode())
    data = ROOT / 'SRC/DATA'
    (resources / 'words.txt').write_bytes((data / 'words.txt').read_bytes() + (data / 'words-extra.txt').read_bytes())
    shutil.copy2(data / 'SCOWL-Copyright.txt', licenses / 'SCOWL-Copyright.txt')
    # Help > LeanWrite User Guide opens the short guide; the long developer document
    # (SRC/DOC/LeanWrite.pdf) is not put into the downloads.
    shutil.copy2(ROOT / 'SRC/DOC/UserGuide.pdf', resources / 'LeanWrite User Guide.pdf')
    shutil.copy2(ROOT / 'SRC/DATA/icons/option-c-writers-quill-512.png', resources / 'leanwrite.png')
    # For Help, LeanWrite Read Me (README.txt is also next to the program).
    shutil.copy2(TK / 'README.txt', resources / 'README.txt')
    (resources / 'examples').mkdir()
    for sample in sorted((ROOT / 'SRC/DATA/examples').iterdir()):
        if sample.is_file() and sample.suffix in ('.rtf', '.leanwrite', '.json'):
            shutil.copy2(sample, resources / 'examples' / sample.name)
    # Lean's LICENSES also covers the GMP, libuv (and on Windows LLVM libc++/libunwind and
    # MinGW-w64 runtime) code linked from its toolchain.
    shutil.copy2(toolchain / 'LICENSE', licenses / 'Lean-LICENSE')
    shutil.copy2(toolchain / 'LICENSES', licenses / 'Lean-dependencies.txt')
    for name in ('Tcl-license.terms', 'Tk-license.terms'):
        shutil.copy2(TK / 'licenses' / name, licenses / name)
    # LeanWrite's own licence, beside the others.
    shutil.copy2(ROOT / 'LICENSE', licenses / 'LeanWrite-LICENSE')


def self_test(executable, gui):
    """The program's self-tests. On Windows it is a GUI program, so its output goes through a pipe."""
    for flag in ['--self-test'] + (['--gui-self-test'] if gui else []):
        print('+', executable, flag, flush=True)
        test = subprocess.run([str(executable), flag], cwd=ROOT, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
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
    install_resources(toolchain, prefix, resources, licenses)
    shutil.copy2(LIBJPEG_LICENSE, licenses / 'libjpeg-turbo-copyright.txt')
    shutil.copy2(core, binaries / 'leanwriteCore')
    # Lean's static libraries carry debug information; the release does not need it.
    run('strip', '--strip-debug', binaries / 'leanwriteCore')
    run(os.environ.get('CC', 'cc'), '-O2', '-Wall', '-Wextra', '-ffile-prefix-map=' + str(ROOT) + '=.', '-I', prefix / 'include',
        '-o', binaries / 'LeanWrite', TK / 'launcher.c', TK / 'images.c', '-L', libraries, '-ltcl9.0', '-ltcl9tk9.0', LIBJPEG,
        '-Wl,-rpath,$ORIGIN/../lib', '-Wl,--build-id=none')
    (tree / 'share/applications').mkdir(parents=True)
    (tree / 'share/applications/leanwrite.desktop').write_text(
        '[Desktop Entry]\nType=Application\nName=LeanWrite\nComment=Word processor with a Lean core\n'
        'Exec=LeanWrite %F\nTryExec=LeanWrite\nIcon=leanwrite\nTerminal=false\n'
        'Categories=Office;WordProcessor;\nMimeType=text/rtf;text/plain;\n')
    (tree / 'share/icons/hicolor/512x512/apps').mkdir(parents=True)
    shutil.copy2(resources / 'leanwrite.png', tree / 'share/icons/hicolor/512x512/apps/leanwrite.png')
    shutil.copy2(TK / 'README.txt', tree / 'README.txt')
    self_test(binaries / 'LeanWrite', options.gui_test)
    print('Built:', tree)


WINDOWS_DLLS = ('tcl90.dll', 'tcl9tk90.dll')
# DLLs that Windows 10 1903 and Server 2022 provide (icu.dll is the system ICU Lean links against).
WINDOWS_SYSTEM_DLLS = {'kernel32.dll', 'user32.dll', 'gdi32.dll', 'advapi32.dll', 'shell32.dll',
                       'ole32.dll', 'oleaut32.dll', 'comdlg32.dll', 'comctl32.dll', 'imm32.dll',
                       'winspool.drv', 'netapi32.dll', 'userenv.dll', 'ws2_32.dll', 'psapi.dll',
                       'iphlpapi.dll', 'dbghelp.dll', 'crypt32.dll', 'bcrypt.dll', 'ucrtbase.dll',
                       'icu.dll', 'shlwapi.dll', 'uxtheme.dll', 'msimg32.dll', 'ntdll.dll'}


def pe_imports(path):
    """Names of the DLLs a PE image imports (import directory only)."""
    data = Path(path).read_bytes()
    pe = struct.unpack_from('<I', data, 0x3C)[0]
    sections = struct.unpack_from('<H', data, pe + 6)[0]
    optional = pe + 24
    size = struct.unpack_from('<H', data, pe + 20)[0]
    magic = struct.unpack_from('<H', data, optional)[0]
    rva = struct.unpack_from('<I', data, optional + (112 if magic == 0x20B else 96) + 8)[0]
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
    protocol_tests(core)
    tree = DIST / 'LeanWrite'
    shutil.rmtree(tree, ignore_errors=True)
    tree.mkdir(parents=True)
    for name in WINDOWS_DLLS:
        shutil.copy2(prefix / 'bin' / name, tree / name)
    install_resources(toolchain, prefix, tree / 'lib', tree / 'licenses')
    shutil.copy2(core, tree / 'leanwriteCore.exe')
    # The program's icon (SRC/DATA/icons/LeanWrite.ico, resource 1), which Explorer, the Start
    # menu and the taskbar show.
    icon = BUILD / 'leanwrite-icon.o'
    run(sysroot / 'bin/windres.exe', '-i', 'leanwrite.rc', '-O', 'coff', '-o', icon, cwd=TK)
    # A GUI-subsystem program without timestamps or build paths. Windows' own imaging
    # component (through ole32) decodes JPEG.
    run(sysroot / 'bin/clang.exe', '-O2', '-Wall', '-Wextra', '-ffile-prefix-map=' + str(ROOT) + '=.',
        '-I', prefix / 'include', '-o', tree / 'LeanWrite.exe', TK / 'launcher.c', TK / 'images.c', icon,
        '-L', prefix / 'lib', '-ltcl90', '-ltcl9tk90', '-lole32', '-mwindows', *no_stamp)
    for image in ['LeanWrite.exe', 'leanwriteCore.exe', *WINDOWS_DLLS]:
        names = pe_imports(tree / image)
        foreign = [n for n in names if n.lower() not in WINDOWS_SYSTEM_DLLS | set(WINDOWS_DLLS)
                   and not n.lower().startswith('api-ms-win-crt-')]
        print(image, 'imports', ', '.join(names))
        if foreign:
            raise SystemExit(f'{image} needs DLLs that are not shipped: {", ".join(foreign)}')
    for item in sorted((sysroot / 'share/licenses/crt').iterdir()):
        if item.is_file():
            shutil.copy2(item, tree / 'licenses' / ('mingw-w64-' + item.name))
    shutil.copy2(TK / 'README.txt', tree / 'README.txt')
    self_test(tree / 'LeanWrite.exe', options.gui_test)
    from pack_zip import deterministic_zip
    deterministic_zip(tree, DIST / 'LeanWrite-windows-x86_64.zip', int(os.environ['SOURCE_DATE_EPOCH']))
    print('Built:', tree)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--toolchain', type=Path, required=True, help='Lean toolchain directory (the one in lean-toolchain)')
    parser.add_argument('--tcltk-prefix', type=Path, required=True, help='Tcl/Tk 9.0.4 install prefix')
    parser.add_argument('--mingw-sysroot', type=Path, help='Windows: MSYS2 CLANG64 root')
    parser.add_argument('--gui-test', action='store_true', help='also run the GUI self-test (needs a display)')
    options = parser.parse_args()
    toolchain = options.toolchain.resolve()
    if not (toolchain / ('bin/lean' + EXE)).exists():
        parser.error('--toolchain must contain bin/lean' + EXE)
    if WINDOWS and not os.environ.get('SOURCE_DATE_EPOCH'):
        parser.error('SOURCE_DATE_EPOCH must be set')
    BUILD.mkdir(parents=True, exist_ok=True)
    DIST.mkdir(exist_ok=True)
    if WINDOWS:
        build_windows(options, toolchain)
    elif sys.platform.startswith('linux'):
        build_linux(options, toolchain)
    else:
        parser.error('Linux and Windows only; build_release.py builds the macOS app')


if __name__ == '__main__':
    main()
