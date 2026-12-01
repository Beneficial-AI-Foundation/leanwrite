# User house rules

- Never open or read `leanedit_notes.txt`, `leanword_notes.txt`, or
  `leanwrite_notes.txt` (the renamed notes file). Requirements come only from
  text explicitly pasted into chat. Exclude all three from content searches
  and bulk file reads. Renaming their paths does not authorize reading them.
- At every turn, overwrite `SRC/DOC/answers.tex` with the current answers, status, and
  any questions, unless the user explicitly asks to retain it. Compile it to
  `answers.pdf`.
- Maintain `SRC/DOC/LeanWrite.tex` and compile `LeanWrite.pdf` at every turn. Keep the
  front-page table of contents clickable. The user has authorized populating the Formal verification section; preserve
  its proof inventory and distinguish proofs from tests.
- `make test` runs automated checks without the desktop; `make test-gui` needs
  an ordinary macOS GUI session. Do not describe GUI checks as passed unless
  they actually ran successfully.
- Keep user-facing specification descriptions marked `/--PRIMARY SPEC` in
  `SRC/LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/`; put supporting specifications
  in its sibling `SECONDARY_SPECS/`, marked `/--SECONDARY SPEC`. Preserve the
  explicit hypotheses and keep `catalog.json` consistent with both collections.
- PRIMARY means a root (zero incoming edges) in the specification proof dependency
  graph; SECONDARY means a dependency of another spec, reachable from a primary.
  Edges point from a spec to a spec used in its proof, expanding private proof
  helpers. Isolated specs are PRIMARY, regardless of perceived human relevance.
  Keep the generated graph and catalog dependencies consistent with the proofs.
