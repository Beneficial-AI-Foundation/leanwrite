# Primary specifications: proof graph roots

These **65 PRIMARY specifications** have no incoming dependency arrows.
An arrow `A -> B` means the proof of A uses the proof of B, possibly through
private helpers. Isolated statements count as roots. The 14 non-root specs live
in the sibling [SECONDARY_SPECS](../SECONDARY_SPECS/README.md) folder.

| Category | Primary roots |
| --- | ---: |
| [Privacy & Security](Privacy%20%26%20Security/README.md) | 20 |
| [Stability](Stability/README.md) | 11 |
| [Correctness](Correctness/README.md) | 34 |

All adjacent descriptions start with `/--PRIMARY SPEC`. All original statements
and explicit hypotheses are preserved. The English descriptions were replaced on
12 December 2026 by the plain-language wording of `specs.csv`, which is now
generated from these docstrings by `SRC/TOOLS/specs_csv.py`. Twenty former
secondary statements are now primary because no other spec proof uses them.
This structural rule does not ensure that every root is interesting to an end
user: some are unused algebraic or bookkeeping laws. Proof dependencies describe
the current proofs, not an assertion that no other proof is possible.

[View the complete graph](../../DEPENDENCIES.md). Its SVG includes all 79 nodes,
and its JSON records witness paths through private/generated helper declarations.

The exact folder name is now `SPECS_FOR_HUMAN` (singular), as requested, beneath
`SRC/LEAN/SPECS/LeanWriteSpec/`. The repository source root is `SPECS`.
Import the complete library with `import LeanWriteSpec`, or an individual module
with `import LeanWriteSpec.SPECS_FOR_HUMAN.<Category>.<Group>`.
