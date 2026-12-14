# Word lists for the built-in spelling checker

- `words.txt`: 92,184 English words, one per line, UTF-8. Derived from SCOWL
  (Spell Checker Oriented Word Lists) release 2020.12.07 by Kevin Atkinson,
  http://wordlist.aspell.net/. It is the union of the `english`, `american`,
  `british`, `british_z`, `canadian` and `australian` lists (words, upper,
  proper-names, contractions, abbreviations) up to size 60, the size SCOWL
  recommends for spelling checkers, with entries ending in `'s` removed
  because the checker handles possessives itself. No `variant` lists are
  included.
- `SCOWL-Copyright.txt`: SCOWL's copyright and permission notice, unchanged.
  It must accompany `words.txt` and is copied into the application bundle.
- `words-extra.txt`: words added by this project.
