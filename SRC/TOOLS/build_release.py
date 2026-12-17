#!/usr/bin/env python3
"""Release build of the macOS app: dist/LeanWrite.app, from pinned inputs only.

    python3 SRC/TOOLS/build_release.py --toolchain LEAN --compat-libs DIR

SRC/TOOLS/release_macos.sh runs this (VeriLib's macOS builder runs that script).
It makes the same app as SRC/TOOLS/build.sh, with these differences, so that two
builds of the same commit are byte for byte the same:

  - The Lean engine (leanwriteCore) is compiled module by module with the toolchain's
    `lean -c` and `leanc` (as Lake does), with build paths mapped out of the binaries,
    and linked against --compat-libs: static libgmp.a and libuv.a built for macOS 14
    (release_macos.sh builds them from pinned sources), with their licence texts in
    licenses/, which ship in Contents/Resources/Licenses.
  - The AppKit app (SRC/NATIVE) is compiled with fixed flags and no debug information.

Before anything is packed it runs the tests of `make test` that need no window: the Lean
unit tests (Tests.lean), the Python protocol tests and the AppKit headless tests.
"""
import argparse
import os
from pathlib import Path
import plistlib
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CODE = ROOT / 'SRC/LEAN/CODE'
NATIVE = ROOT / 'SRC/NATIVE'
BUILD = ROOT / 'tmp/release'
DIST = ROOT / 'dist'
# The app's sources, as in SRC/TOOLS/build.sh.
APP_SOURCES = ['App.m', 'Bridge.m', 'Layout.m', 'Features.m', 'Interface.m', 'Interchange.m', 'Office.m', 'Smoke.m']
# The Python protocol tests of `make test` (they start ROOT/.lake/build/bin/leanwriteCore).
PYTHON_TESTS = ['integration.py', 'extended.py', 'interchange.py', 'rename.py']


def run(*args, cwd=ROOT, env=None):
    print('+', ' '.join(map(str, args)), flush=True)
    subprocess.run(list(map(str, args)), cwd=cwd, check=True, env=env)


def modules():
    """{module: path} of SRC/LEAN/CODE, the local imports, and the import order of leanwriteCore and Tests."""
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


def build_engine(toolchain, link_flags):
    """Compile the Lean modules; link bin/leanwriteCore and bin/leanwriteTests under BUILD; run the unit tests."""
    found, edges, order = modules()
    olean, csrc, objects, binaries = BUILD / 'olean', BUILD / 'c', BUILD / 'o', BUILD / 'bin'
    for folder in (olean, csrc, objects, binaries):
        shutil.rmtree(folder, ignore_errors=True)
        folder.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(olean))
    lean, leanc = toolchain / 'bin/lean', toolchain / 'bin/leanc'
    maps = ['-ffile-prefix-map=' + str(ROOT) + '=.', '-ffile-prefix-map=' + str(toolchain) + '=/lean']
    for name in order:
        parts = name.split('.')
        out = olean.joinpath(*parts).with_suffix('.olean')
        c_file = csrc.joinpath(*parts).with_suffix('.c')
        out.parent.mkdir(parents=True, exist_ok=True)
        c_file.parent.mkdir(parents=True, exist_ok=True)
        run(lean, '-R', CODE, '-o', out, '-c', c_file, found[name], env=env)
        run(leanc, '-c', '-O3', '-DNDEBUG', *maps, '-o', objects / (name + '.o'), c_file)
    core = [objects / (n + '.o') for n in order if n in closure(edges, 'LeanWrite.Main')]
    tests = [objects / (n + '.o') for n in order if n in closure(edges, 'Tests')]
    run(leanc, '-o', binaries / 'leanwriteCore', *core, *link_flags)
    run(leanc, '-o', binaries / 'leanwriteTests', *tests, *link_flags)
    run(binaries / 'leanwriteTests')
    return binaries / 'leanwriteCore'


def protocol_tests(core):
    lake_bin = ROOT / '.lake/build/bin'
    lake_bin.mkdir(parents=True, exist_ok=True)
    shutil.copy2(core, lake_bin / 'leanwriteCore')
    (ROOT / 'tmp/phase-work/native').mkdir(parents=True, exist_ok=True)
    for name in PYTHON_TESTS:
        run(sys.executable, ROOT / 'SRC/TEST' / name)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--toolchain', type=Path, required=True, help='Lean toolchain directory (the one in lean-toolchain)')
    parser.add_argument('--compat-libs', type=Path, required=True, help='static libgmp.a/libuv.a for macOS 14, and licenses/')
    options = parser.parse_args()
    if sys.platform != 'darwin':
        parser.error('macOS only')
    toolchain = options.toolchain.resolve()
    compat = options.compat_libs.resolve()
    if not (toolchain / 'bin/lean').exists():
        parser.error('--toolchain must contain bin/lean')
    if not all((compat / n).exists() for n in ('libgmp.a', 'libuv.a')):
        parser.error('--compat-libs must contain libgmp.a and libuv.a')
    os.environ['MACOSX_DEPLOYMENT_TARGET'] = '14.0'
    # The version in the app (Info.plist) must be the one in SRC/DATA/version.txt, and the
    # one this release is published as when LEANWRITE_RELEASE_VERSION names it.
    import version as release_version
    print('Version:', *release_version.check())
    BUILD.mkdir(parents=True, exist_ok=True)
    DIST.mkdir(exist_ok=True)

    core = build_engine(toolchain, ['-L', compat, '-Wl,-S'])
    protocol_tests(core)

    sdk = subprocess.check_output(['/usr/bin/xcrun', '--show-sdk-path'], text=True).strip()
    clang = ['/usr/bin/clang', '-isysroot', sdk, '-mmacosx-version-min=14.0', '-fobjc-arc', '-O2', '-Wall', '-Wextra',
             '-Wno-unused-parameter', '-ffile-prefix-map=' + str(ROOT) + '=.']
    native = BUILD / 'native'
    shutil.rmtree(native, ignore_errors=True)
    native.mkdir(parents=True)
    for name in APP_SOURCES + ['HeadlessTests.m']:
        run(*clang, '-c', NATIVE / name, '-o', native / (name + '.o'))
    # The AppKit headless tests (the engine through the Objective-C bridge), as in `make test`.
    tests = native / 'native-tests'
    run(*clang, native / 'HeadlessTests.m.o', native / 'Bridge.m.o', '-framework', 'Cocoa', '-o', tests)
    output = BUILD / 'native-tests-output'
    shutil.rmtree(output, ignore_errors=True)
    run(tests, core, output)

    # The bundle of SRC/TOOLS/build.sh.
    app = DIST / 'LeanWrite.app'
    shutil.rmtree(app, ignore_errors=True)
    contents = app / 'Contents'
    resources = contents / 'Resources'
    (contents / 'MacOS').mkdir(parents=True)
    resources.mkdir()
    frameworks = ['-framework', 'Cocoa', '-framework', 'UniformTypeIdentifiers', '-framework', 'PDFKit', '-lz']
    run(*clang, *[native / (n + '.o') for n in APP_SOURCES], *frameworks, '-Wl,-S', '-o', contents / 'MacOS/LeanWrite')
    shutil.copy2(core, contents / 'MacOS/leanwriteCore')
    shutil.copy2(NATIVE / 'Info.plist', contents / 'Info.plist')
    shutil.copy2(NATIVE / 'PagesConvert.applescript', resources / 'PagesConvert.applescript')
    data = ROOT / 'SRC/DATA'
    (resources / 'words.txt').write_bytes((data / 'words.txt').read_bytes() + (data / 'words-extra.txt').read_bytes())
    shutil.copy2(data / 'SCOWL-Copyright.txt', resources / 'SCOWL-Copyright.txt')
    # Help > LeanWrite User Guide opens the short guide, as in SRC/TOOLS/build.sh; the long
    # developer document (SRC/DOC/LeanWrite.pdf) is not put into the app.
    shutil.copy2(ROOT / 'SRC/DOC/UserGuide.pdf', resources / 'LeanWrite User Guide.pdf')
    shutil.copy2(ROOT / 'SRC/DATA/icons/LeanWrite.icns', resources / 'LeanWrite.icns')
    plist = contents / 'Info.plist'
    if subprocess.run(['/usr/libexec/PlistBuddy', '-c', 'Set :CFBundleIconFile LeanWrite.icns', plist],
                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
        run('/usr/libexec/PlistBuddy', '-c', 'Add :CFBundleIconFile string LeanWrite.icns', plist)
    with plist.open('rb') as stream:
        if plistlib.load(stream).get('CFBundleIdentifier') != 'org.baif.leanwrite':
            raise SystemExit(f'{plist}: CFBundleIdentifier must be org.baif.leanwrite')
    for sample in sorted((ROOT / 'SRC/DATA/examples').iterdir()):
        if sample.is_file() and sample.suffix in ('.rtf', '.leanwrite', '.json'):
            shutil.copy2(sample, resources / sample.name)
    licenses = resources / 'Licenses'
    licenses.mkdir()
    shutil.copy2(toolchain / 'LICENSE', licenses / 'Lean-LICENSE')
    shutil.copy2(toolchain / 'LICENSES', licenses / 'Lean-dependencies.txt')
    for text in sorted((compat / 'licenses').glob('*')):
        shutil.copy2(text, licenses / text.name)
    # LeanWrite's own licence, beside the others.
    shutil.copy2(ROOT / 'LICENSE', licenses / 'LeanWrite-LICENSE')
    run('/usr/bin/codesign', '--force', '--sign', '-', contents / 'MacOS/leanwriteCore')
    run('/usr/bin/codesign', '--force', '--sign', '-', app)
    run('/usr/bin/codesign', '--verify', '--deep', '--strict', app)
    print('Built:', app)


if __name__ == '__main__':
    main()
