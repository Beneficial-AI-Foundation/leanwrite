#!/usr/bin/env python3
"""LeanWrite's release version and build number, and a check that every copy agrees.

SRC/DATA/version.txt is the only place to change them. Line 1 is the full release
version (for example 0.7 or 0.7.1-poc.2), line 2 the build number, a whole number that goes up
by one with every release.

  python3 SRC/TOOLS/version.py                   print "VERSION BUILD"
  python3 SRC/TOOLS/version.py --check [WANTED]  fail unless every copy agrees

--check compares version.txt with the Mac app's Info.plist (CFBundleShortVersionString and
CFBundleVersion), the two lakefile.toml files (the part of the version before any hyphen,
with .0 added when it has only two numbers, because Lake wants three)
and the user guide's title page. With WANTED, or with LEANWRITE_RELEASE_VERSION set, it
also fails unless that is the version here: the release scripts pass on the version of
the store page and of the packages this way. In a checkout whose commit carries a tag
v<version>, the tag must name this version too.
"""
from pathlib import Path
import os
import plistlib
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def read():
    lines = (ROOT / 'SRC/DATA/version.txt').read_text(encoding='utf-8').split('\n')
    version, build = lines[0], lines[1]
    if not re.fullmatch(r'\d+\.\d+(\.\d+)?(-[0-9A-Za-z.]+)?', version) or not re.fullmatch(r'[1-9]\d*', build):
        raise SystemExit('SRC/DATA/version.txt: line 1 must be a version such as 0.7 or 0.7.1-poc.2, line 2 a build number')
    return version, int(build)


def problems(wanted=None):
    version, build = read()
    found = []
    with (ROOT / 'SRC/NATIVE/Info.plist').open('rb') as stream:
        plist = plistlib.load(stream)
    if plist.get('CFBundleShortVersionString') != version:
        found.append(f"Info.plist CFBundleShortVersionString is {plist.get('CFBundleShortVersionString')}, not {version}")
    if plist.get('CFBundleVersion') != str(build):
        found.append(f"Info.plist CFBundleVersion is {plist.get('CFBundleVersion')}, not {build}")
    base = version.partition('-')[0]
    if base.count('.') == 1:
        base += '.0'
    for name in ('lakefile.toml', 'SRC/LEAN/lakefile.toml'):
        match = re.search(r'^version = "([^"]+)"', (ROOT / name).read_text(encoding='utf-8'), re.M)
        if not match or match.group(1) != base:
            found.append(f'{name} has version {match.group(1) if match else None}, not {base}')
    if f'\\date{{Version {version}}}' not in (ROOT / 'SRC/DOC/UserGuide.tex').read_text(encoding='utf-8'):
        found.append(f'SRC/DOC/UserGuide.tex does not say Version {version}')
    wanted = wanted or os.environ.get('LEANWRITE_RELEASE_VERSION')
    if wanted and wanted.removeprefix('v') != version:
        found.append(f'the release is to be {wanted}, but SRC/DATA/version.txt says {version}')
    try:
        tags = subprocess.run(['git', '-C', str(ROOT), 'tag', '--points-at', 'HEAD'], text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout.split()
    except FileNotFoundError:   # the Windows release build has no git, and its source copy no tags
        tags = []
    releases = [t for t in tags if re.fullmatch(r'v\d+\.\d+(\.\d+)?(-[0-9A-Za-z.]+)?', t)]
    if releases and 'v' + version not in releases:
        found.append(f"this commit is tagged {', '.join(releases)}, but SRC/DATA/version.txt says {version}")
    return found


def check(wanted=None):
    found = problems(wanted)
    if found:
        raise SystemExit('Version check failed:\n  ' + '\n  '.join(found))
    return read()


if __name__ == '__main__':
    if sys.argv[1:2] == ['--check']:
        version, build = check(sys.argv[2] if len(sys.argv) > 2 else None)
        print(f'PASS: version {version}, build {build}, in every copy.')
    else:
        print(*read())
