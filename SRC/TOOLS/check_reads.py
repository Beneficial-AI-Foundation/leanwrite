#!/usr/bin/env python3
"""Check that the Lean engine contains no read that can go past the end of a list.

Lean offers two ways to read element i of a list or array without a proof that
i is in range: `a[i]!`, which is unchecked in intent and reports a panic when i
is out of range, and checked forms such as `a.getD i d` and `a[i]?`, which test
the index first. The engine uses only the checked forms. This script fails if
an unchecked read, or any other operation named with a trailing `!` that can
panic, appears in SRC/LEAN/CODE/LeanWrite, the engine itself (the test
program beside it is not part of the app). `set!` is allowed: it writes only when the
index is in range and never panics.
"""
import re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ALLOWED = {'set!'}
found = []
for path in sorted((ROOT / 'SRC/LEAN/CODE/LeanWrite').rglob('*.lean')):
    for number, line in enumerate(path.read_text().split('\n'), 1):
        code = line.split('--')[0]
        if re.search(r'\]!', code):
            found.append(f'{path.relative_to(ROOT)}:{number}: unchecked read: {line.strip()}')
        for match in re.finditer(r'[A-Za-z_][\w.]*!(?=[\s)\]]|$)', code):
            if match.group(0).split('.')[-1] not in ALLOWED:
                found.append(f'{path.relative_to(ROOT)}:{number}: operation that can panic: {match.group(0)}')
        if re.search(r'\b(panic|unreachable)\b', code):
            found.append(f'{path.relative_to(ROOT)}:{number}: panic: {line.strip()}')
if found:
    print('\n'.join(found))
    sys.exit('FAIL: the engine contains a read that can go past the end of a list.')
print('PASS: every list and array read in the engine is a checked read.')
