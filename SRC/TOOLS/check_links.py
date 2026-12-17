#!/usr/bin/env python3
"""Check which system libraries the built Mac app links.

The two programs inside dist/LeanWrite.app may link only the libraries listed
below. Any other library, for example an audio, video, camera, web or network
framework, fails the check, so adding one has to be a deliberate change here.

Limits: this reads the direct links recorded in each program (`otool -L`). It
does not cover what Apple's own frameworks load in turn, and it says nothing
about what the program does when it runs.
"""
import os
import pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
ALLOWED = {
    'LeanWrite': {'Cocoa', 'AppKit', 'Foundation', 'CoreFoundation', 'CoreGraphics', 'PDFKit',
                  'UniformTypeIdentifiers', 'libz.1.dylib', 'libobjc.A.dylib', 'libSystem.B.dylib'},
    'leanwriteCore': {'libc++.dylib', 'libSystem.B.dylib'},
}
bad = []
for name, allowed in ALLOWED.items():
    program = ROOT / os.environ.get('LEANWRITE_DIST', 'dist') / 'LeanWrite.app/Contents/MacOS' / name
    if not program.exists(): sys.exit(f'check_links: {program} is missing; build the app first.')
    lines = subprocess.run(['otool', '-L', str(program)], check=True, capture_output=True, text=True).stdout.splitlines()[1:]
    for line in lines:
        path = line.strip().split(' (')[0]
        m = re.search(r'/([^/]+)\.framework/', path)
        library = m.group(1) if m else path.rsplit('/', 1)[-1]
        if library not in allowed: bad.append(f'{name} links {path}')
if bad: sys.exit('check_links: unexpected libraries:\n  ' + '\n  '.join(bad))
print('Link check: the app and the engine link only the allowed system libraries.')
