# Specification index

There are **38 primary specifications** for users and **33 secondary supporting
specifications**, with all 71 statements and matching proofs preserved.

Start with [SPECS_FOR_HUMANS](LeanWriteSpec/SPECS_FOR_HUMANS/README.md).
Its English descriptions begin with `/--PRIMARY SPEC` immediately before each
Lean proposition. This is the user-facing collection of guarantees and documented
limits, with every hypothesis retained.

[SECONDARY_SPECS](LeanWriteSpec/SECONDARY_SPECS/README.md) contains the internal
supporting laws. Their descriptions begin with `/--SECONDARY SPEC`. Users do not
need these statements to understand the promises. A primary guarantee does not
become secondary merely because another proof reuses it.

The ordering prioritizes text integrity and undo, followed by formatting,
annotation positions, validation, file representation and command handling.

| Group | Primary | Secondary |
| --- | ---: | ---: |
| Editing correctness | 6 | 6 |
| Undo and saved-state integrity | 14 | 4 |
| Formatting integrity | 4 | 12 |
| Annotation anchoring | 3 | 6 |
| Input validation | 5 | 0 |
| File representation and Unicode | 4 | 4 |
| Command dispatch | 2 | 1 |

All propositions keep their names in `LeanWrite.Spec`. Their proofs retain their
names in `LeanWrite.Proofs`. Module paths now include the audience directory;
`import LeanWriteSpec` remains the complete specification library entry point.
Users can import an individual `LeanWriteSpec.SPECS_FOR_HUMANS.<Group>` module
without importing helper specifications. The dispatch vocabulary is in the primary
Protocol module; its production-correspondence helper is in secondary Protocol.
Proof implementations and proof-only machinery remain in PROOF.

The exact propositions are unchanged. Formatting's character-array equalities,
for example, are secondary steps supporting its primary plain-text-and-length
guarantees. Unicode-unit arithmetic supports the primary supplementary-character
round trip. History and boundary bookkeeping similarly support document integrity.

## Scope and reproduction

No specification here promises complete-file lossless round trips, whole-app
crash freedom, network privacy or file privacy. The primary collection includes
proved limitations, particularly the impossibility of restoring every transient
snapshot detail from the current native format. Native code, C/runtime behavior,
AppKit, OS services and filesystems remain outside this source-level proof boundary.

```sh
bash SRC/TOOLS/lake.sh build LeanWriteSpec
bash SRC/TOOLS/lake.sh build LeanWriteProof
make test-proofs
```

CODE imports no SPEC/PROOF modules; SPEC imports no PROOF modules. Primary
statements import no secondary statements. Proofs may use both. The app target
imports only implementation modules.

`catalog.json` records every statement, its English description, PRIMARY or
SECONDARY classification, source path and matching proof. The audit checks this
classification against the actual adjacent comment and directory, then checks all
71 proofs from fresh production dependencies and audits their axioms. It rejects
missing proofs, nonstandard axioms, reversed layer imports and source changes
during checking. Root `verification.json` records source hashes and the results;
`tmp/proofs/audit.log` contains the transcript.
