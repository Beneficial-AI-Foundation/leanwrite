# Primary specifications: proof graph roots

These **58 PRIMARY specifications** have no incoming dependency arrows.
An arrow `A -> B` means the proof of A uses the proof of B, possibly through
private helpers. Isolated statements count as roots. The 13 non-root specs live
in the sibling [SECONDARY_SPECS](../SECONDARY_SPECS/README.md) folder.

| Category | Primary roots |
| --- | ---: |
| [Security](Security/README.md) | 0 |
| [Privacy](Privacy/README.md) | 2 |
| [Stability](Stability/README.md) | 15 |
| [Correctness](Correctness/README.md) | 41 |

All adjacent descriptions start with `/--PRIMARY SPEC`. All original statements,
English descriptions and explicit hypotheses are preserved. Twenty former
secondary statements are now primary because no other spec proof uses them.
This structural rule does not ensure that every root is interesting to an end
user: some are unused algebraic or bookkeeping laws. Proof dependencies describe
the current proofs, not an assertion that no other proof is possible.

[View the complete graph](../../DEPENDENCIES.md). Its SVG includes all 71 nodes,
and its JSON records witness paths through private/generated helper declarations.

The exact folder name is now `SPECS_FOR_HUMAN` (singular), as requested, beneath
`SRC/LEAN/SPEC/LeanWriteSpec/`. The repository source root remains `SPEC`.
Import the complete library with `import LeanWriteSpec`, or an individual module
with `import LeanWriteSpec.SPECS_FOR_HUMAN.<Category>.<Group>`.
