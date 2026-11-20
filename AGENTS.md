# User house rules

- Never open or read `leanedit_notes.txt`. Treat `leanword_notes.txt` the same
  way: requirements come only from text explicitly pasted into this chat.
  Exclude both notes files from content searches and bulk file reads.
- At every turn, overwrite `answers.tex` with the current answers, status, and
  any questions, unless the user explicitly asks to retain it. Compile it to
  `answers.pdf`.
- Maintain `LeanWord.tex` and compile `LeanWord.pdf` at every turn. Keep the
  front-page table of contents clickable. Leave the Formal verification section
  blank until the user changes that instruction.
- `make test` runs automated checks without the desktop; `make test-gui` needs
  an ordinary macOS GUI session. Do not describe GUI checks as passed unless
  they actually ran successfully.
