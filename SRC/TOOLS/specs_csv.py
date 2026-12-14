#!/usr/bin/env python3
"""Regenerate specs.csv from the primary Lean specifications.

Every value comes from the repository:
  Folder                     category directory under SPECS_FOR_HUMAN
  Filename                   Lean file name without its extension
  Specification description  the text of the /--PRIMARY SPEC docstring
  Lean name                  the name of the definition that follows it

Usage:
  specs_csv.py                 print the generated CSV
  specs_csv.py --output FILE   write the generated CSV to FILE
  specs_csv.py --check [FILE]  compare with FILE (default: specs.csv in the
                               project root); exit 1 and list differences
"""
import argparse
import csv
import io
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SPECS = ROOT / 'SRC/LEAN/SPECS/LeanWriteSpec/SPECS_FOR_HUMAN'
# Priority order used by check_proofs.py and the specification READMEs.
CATEGORIES = ['Privacy & Security', 'Stability', 'Correctness']
# The folder of each category under SPECS_FOR_HUMAN: Lean module names, so no spaces or '&'.
FOLDERS = {'Privacy & Security': 'PrivacyAndSecurity', 'Stability': 'Stability', 'Correctness': 'Correctness'}
HEADER = ['Folder', 'Filename', 'Specification description', 'Lean name']
SPEC = re.compile(r'/--PRIMARY SPEC\s*\n(.*?)\n\s*-/\s*\ndef\s+([A-Za-z_][A-Za-z0-9_\']*)', re.S)


def rows():
    unexpected = sorted(p.name for p in SPECS.iterdir() if p.is_dir() and p.name not in FOLDERS.values())
    if unexpected:
        raise SystemExit('Unknown category folder(s): ' + ', '.join(unexpected))
    result = [HEADER]
    for category in CATEGORIES:
        result.append([category, '', '', ''])
        for path in sorted((SPECS / FOLDERS[category]).glob('*.lean')):
            source = path.read_text(encoding='utf-8')
            found = SPEC.findall(source)
            if len(found) != source.count('/--PRIMARY SPEC'):
                raise SystemExit(f'Could not parse every primary specification in {path}')
            result.append(['', path.stem, '', ''])
            for text, name in found:
                result.append(['', '', ' '.join(text.split()), name])
    return result


def render(table):
    buffer = io.StringIO(newline='')
    csv.writer(buffer, lineterminator='\r\n').writerows(table)
    return buffer.getvalue()


def compare(generated, path):
    current_text = path.read_bytes().decode('utf-8')
    if current_text == generated:
        print(f'PASS: {path.name} is exactly what the repository generates.')
        return 0
    current = list(csv.reader(io.StringIO(current_text, newline='')))
    wanted = list(csv.reader(io.StringIO(generated, newline='')))
    print(f'FAIL: {path.name} differs from what the repository generates.')
    print(f'  rows: {len(current)} current, {len(wanted)} generated')
    if len(current) == len(wanted):
        labels = ['Folder', 'Filename/Topic', 'Description', 'Lean name']
        counts = [0, 0, 0, 0]
        for number, (old, new) in enumerate(zip(current, wanted), 1):
            old, new = (old + [''] * 4)[:4], (new + [''] * 4)[:4]
            for column in range(4):
                if old[column] != new[column]:
                    counts[column] += 1
                    print(f'  row {number}, {labels[column]}:')
                    print(f'    current:   {old[column]}')
                    print(f'    generated: {new[column]}')
        print('  differing cells: ' + ', '.join(f'{labels[i]} {counts[i]}' for i in range(4)))
    elif current == wanted:
        print('  cells are identical; only quoting or line endings differ')
    return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', nargs='?', type=Path, const=ROOT / 'specs.csv')
    args = parser.parse_args()
    generated = render(rows())
    if args.check:
        return compare(generated, args.check)
    if args.output:
        args.output.write_bytes(generated.encode('utf-8'))
    else:
        sys.stdout.write(generated)
    return 0


if __name__ == '__main__':
    sys.exit(main())
