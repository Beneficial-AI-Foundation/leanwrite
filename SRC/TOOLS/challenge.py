#!/usr/bin/env python3
"""Keep the VeriApps Challenge (SRC/LEAN/SPEC/Challenge) equal to the primary specifications.

The Challenge restates every primary specification for VeriLib's certificate:
  Challenge/Definitions/<Category>/<File>.lean  the file of the same name in SPECS_FOR_HUMAN,
                                                with imports of other specification files
                                                pointed at their Challenge copies
  Challenge/<Category>/<File>.lean              each description above
                                                `theorem NAME : Spec.NAME := sorry`
  Challenge.lean                                imports every Challenge/<Category>/<File>
The category folder "Privacy & Security" is Privacy_and_Security there.

  python3 SRC/TOOLS/challenge.py           rewrite the Challenge files from the specifications
  python3 SRC/TOOLS/challenge.py --check   fail if any Challenge file differs (make test-proofs)
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
SPECS = ROOT / 'SRC/LEAN/SPECS/LeanWriteSpec/SPECS_FOR_HUMAN'
SPEC = ROOT / 'SRC/LEAN/SPEC'
CHALLENGE = SPEC / 'Challenge'
# The order of the imports in Challenge.lean: by category as on the store page, then by file.
CATEGORIES = ['Privacy & Security', 'Stability', 'Correctness']


def folder(category):
    return category.replace(' & ', '_and_')


def expected():
    files, imports = {}, []
    for category in CATEGORIES:
        for source in sorted((SPECS / category).glob('*.lean')):
            text = source.read_text(encoding='utf-8')
            name, group = source.stem, folder(category)
            definitions = re.sub(
                r'^import LeanWriteSpec\.SPECS_FOR_HUMAN\.(?:«([^»]+)»|(\w+))\.(\w+)$',
                lambda m: f'import Challenge.Definitions.{folder(m.group(1) or m.group(2))}.{m.group(3)}', text, flags=re.M)
            if 'import LeanWriteSpec' in definitions:
                raise SystemExit(f'{source}: imports a specification outside SPECS_FOR_HUMAN')
            files[CHALLENGE / 'Definitions' / group / (name + '.lean')] = definitions
            lines = [f'import Challenge.Definitions.{group}.{name}', '', 'namespace LeanWrite.Proofs', '']
            for match in re.finditer(r'/--PRIMARY SPEC\n(.*?)\n-/\ndef (\w+)', text, re.S):
                lines += ['/-- ' + match.group(1) + ' -/', f'theorem {match.group(2)} : Spec.{match.group(2)} := sorry', '']
            files[CHALLENGE / group / (name + '.lean')] = '\n'.join(lines + ['end LeanWrite.Proofs']) + '\n'
            imports.append(f'import Challenge.{group}.{name}')
    files[SPEC / 'Challenge.lean'] = '\n'.join(imports) + '\n'
    return files


def main():
    files = expected()
    present = {SPEC / 'Challenge.lean', *CHALLENGE.rglob('*.lean')}
    if sys.argv[1:] == ['--check']:
        wrong = sorted(str(p.relative_to(ROOT)) for p in present | set(files)
                       if p not in files or not p.exists() or p.read_text(encoding='utf-8') != files[p])
        if wrong:
            raise SystemExit('The VeriApps Challenge differs from the specifications; run python3 SRC/TOOLS/challenge.py:\n  ' + '\n  '.join(wrong))
        print(f'PASS: the VeriApps Challenge restates the {sum(t.count(":= sorry") for t in files.values())} primary specifications exactly.')
        return
    for stale in present - set(files):
        stale.unlink()
    for path, text in files.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding='utf-8')
    print(f'Wrote {len(files)} Challenge files.')


if __name__ == '__main__':
    main()
