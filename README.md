# LeanWrite — 0.4.1 file interchange preview

Private source repository: [metegmark/leanwrite](https://github.com/metegmark/leanwrite).

A native macOS word processor with its document logic written in Lean and
compiled through C. The Objective-C/AppKit adapter supplies desktop services;
Lean owns text edits, formatting, search, history, document structure, review,
fields, merge substitutions, and RTF/native/ODT document semantics. AppKit owns
layout and rendering; native adapters provide DOCX/ODT/TXT/HTML conversion and a local Apple Pages bridge. Each document window has its own Lean engine and undo history.
On Linux and Windows the same Lean engine runs behind a Tcl/Tk window with fewer
features; see [Linux and Windows](#linux-and-windows).

Licence: MIT, see [LICENSE](LICENSE).

## Source layout and verification libraries

All maintained application, test, build-tool, and document sources are under `SRC`.
Root-level files contain build configuration, instructions, generated PDFs, and
verification evidence; assets and example documents remain data directories.

```text
SRC/
  LEAN/
    CODE/    LeanWrite implementation library and Lean unit tests
    SPECS/   LeanWriteSpec library: documented statements and their vocabulary
      LeanWriteSpec/
        SPECS_FOR_HUMAN/   65 primary specifications (proof-graph roots), by category
        SECONDARY_SPECS/   14 supporting specifications used by other proofs
    PROOFS/  LeanWriteProof library: proofs and proof-only helper definitions
  NATIVE/    Objective-C/AppKit adapter, native tests, packaging resources
  TK/        Tcl/Tk adapter for Linux and Windows, with its self-tests
  TEST/      Python integration tests and fixtures
  TOOLS/     Build, release, icon, and verification tools
  DOC/       LeanWrite.tex (the guide)
```

Dependencies point from `LeanWriteProof` to `LeanWriteSpec` to `LeanWrite`.
CODE imports neither other library; SPECS imports no PROOFS. The small dispatch
continuation model lives in SPECS because it is vocabulary for the statements;
helper lemmas, auxiliary proof functions and proof-only equality instances live
in PROOFS. `lakefile.toml` declares these libraries with distinct source roots.

`make app` builds only `leanwriteCore` and the native adapter. It does not compile
or link the specification/proof libraries or the unit-test executable. A clean
application build confirmed that only the production Lean modules (now ten) were
compiled. To build a library directly, use `bash SRC/TOOLS/lake.sh build
LeanWriteSpec` or `bash SRC/TOOLS/lake.sh build LeanWriteProof` on one shell line.

The [specification index](SRC/LEAN/SPECS/README.md) explains the seven groups in
priority order. Its **65 primary specifications** live in `SPECS_FOR_HUMAN`,
with descriptions beginning `/--PRIMARY SPEC`; **14 supporting specifications**
live in `SECONDARY_SPECS`, marked `/--SECONDARY SPEC`. Every one of the original 71
statements retains its original meaning and corresponding proof; 4 about
Private mode and preferences were added on 12 December 2026, making 75. Primary
statements include documented limitations, not just positive guarantees.
There is no separate catalogue file: folder, file name, docstring and definition
name in the Lean sources are the inventory, and `specs.csv` is generated from them.
`make test-proofs` checks comment markers and directory placement, rejects missing
proofs or reversed layer imports,
checks each proof against its specification, and audits its axioms after a fresh
build. All 71 original theorem statements also type-checked against the refactored
proofs, so the refactor did not weaken their hypotheses or conclusions.

## Complete active-project rename (0.4.1)

The guide source is `SRC/DOC/LeanWrite.tex`, compiled to `LeanWrite.pdf`;
the implementation library is `LeanWrite` in `SRC/LEAN/CODE`; the package is `leanwrite`; executables are `leanwriteCore` and
`leanwriteTests`. Icons, examples, build/release scripts, app/document identifiers,
and new native format markers use the new name. New recovery snapshots use
`~/Library/Application Support/LeanWrite/Recovery/`.

Old native format markers/extensions and the former recovery directory remain
recognized to preserve existing documents. Remaining old-name literals in active
code are compatibility checks and protected-notes exclusions. Original release
binaries are archived as history. The notes file was renamed to
`leanwrite_notes.txt` without opening it; it stays excluded from GitHub.

The enclosing workspace folder is now `CLAUDE_LEANWRITE`. Scripts resolve their root from their own
location, so moving or renaming the folder does not require source edits.

## Beta fixes (0.3.1)

Fixed the reproduced font-reset bug: selection synchronization refreshed the
font field before its new value was read. The action now captures the chosen
family first; dropdown selection has an explicit notification handler. Also
fixed stale-selection capture in Define Named Style and an out-of-bounds
alignment-control action when no segment is selected.

`make test` passes 460 checks, including 80 tests of production controller
actions with simulated controls and the real engine/renderer. These tests
reproduced the font failure before the fix. The GUI harness still aborts in
this managed session; no mouse-driven desktop pass is claimed. Quit and reopen
the app to use the new executable; About shows 0.4.1.

## Run

No ready-built app is kept in this repository. Build it from source:

For a fresh source checkout, run `make app` first using the prerequisites in
[Build and test](#build-and-test). Unpacked application bundles and build caches are
generated locally and are not tracked. The source includes tests, examples,
the app icon, and the PDF guide.

Open `dist/LeanWrite.app` in Finder, or use:

```sh
open dist/LeanWrite.app
```

Quit the older running version and reopen to use the extended preview. The app is for Apple
Silicon, macOS 14 or later; Lean is bundled and need not be installed to run it.
The application is locally ad-hoc signed. Earlier release artifacts are no longer kept in this folder.

**The full roadmap is not complete.** Pages/PDF and basic native structures are
implemented, while broad ODT/Writer compatibility, advanced structures/review,
accessibility/IME and desktop acceptance remain open, and the Linux and Windows
version lacks the features listed under [Linux and Windows](#linux-and-windows).
See the Feature requests section of `LeanWrite.pdf` (feature requests and remaining acceptance checks).

## Everyday editing

- **Documents:** Cmd-N creates another window. Cmd-O opens RTF, native `.leanwrite` (older native extensions also work), DOCX, ODT, UTF-8 TXT, or single-file Pages documents (requires Apple Pages).
  The Window menu switches documents. Opening a file already open brings that
  window forward. Save As cannot overwrite a file open in another window.
- **Saving:** Cmd-S saves, Shift-Cmd-S chooses Save As, and File → Save All saves
  changed documents. Cmd-W closes the current window; Cmd-Q checks every changed
  document before quitting. Cancel leaves the affected document open.
- **Inline formatting:** use the font-family chooser, point-size field, color
  well, and B/I/U toolbar buttons. Format → Automatic Text Color restores black.
  Font sizes range from 1 to 200 points in half-point increments. A missing
  installed font uses a display fallback while retaining its stored name.
- **Paragraphs:** the alignment buttons or Format → Alignment choose left,
  center, right, or justified text. Format → Paragraph edits left/right indents,
  first-line offset, spacing before/after, and line spacing. Measurements are in
  points. The first-line offset is relative to the left indent; negative offsets
  create hanging indents. Line spacing can be a multiple or a minimum height.
- **Lists:** Format → Lists creates bulleted or numbered paragraphs. Return at
  the end continues the list. Return in an empty list item ends it. Remove List
  removes recognized markers and hanging indents. These are basic text lists;
  conversion is currently refused with annotations or tracking; automatic renumbering of existing items and multilevel list styles are not
  implemented. Reapplying Numbered List renumbers the selected paragraphs.
- **Private mode:** LeanWrite → Preferences… (Cmd-,). When it is on, Copy and
  Cut keep text inside LeanWrite (pasteable into any open LeanWrite document,
  not into other apps), and recovery copies, dragging text out, Services, Look
  Up and opening web links are off. A green lock shows at the top right of each
  window. Save and Print work as usual. Three Lean specifications about the
  engine's part are proved; the macOS part is tested only. Section 6.8 of
  `LeanWrite.pdf` lists what is and is not covered.
- **Spelling:** on by default; Review → Check Spelling or Preferences turns it
  off. The checker is written
  in Lean and runs inside the app, so no text goes to the system spelling
  service. Unknown words get a dotted red underline; right-click one for
  suggestions. English only. The word list is `SRC/DATA/words.txt`, derived
  from SCOWL by Kevin Atkinson; its notice is `SRC/DATA/SCOWL-Copyright.txt`
  and ships inside the app. See `SRC/DATA/README.md`.
- **Settings file:** `~/Library/Application Support/LeanWrite/Preferences.json`.
  Its contents are produced by the Lean engine from the preferences alone.
  Anything AppKit stores under LeanWrite's name in the system settings store
  is erased at launch, on change, after file panels and at quit.
- **Clipboard:** Cmd-C/X copies/cuts both Lean-generated RTF and plain text.
  Cmd-V prefers rich text. Shift-Option-Cmd-V (Paste and Match Style) uses plain
  text with the destination insertion style. Unsupported rich content reports
  an error; explicitly choose Paste and Match Style to paste its text instead.
- **History:** Cmd-Z undoes; Shift-Cmd-Z redoes. Each document retains 100 edits.
  Replace All, list conversion, formatting, and rich paste are single undo steps.
  Typing is currently grouped by input event, not by word.

The document canvas is white, so explicit text colors retain their intended
appearance in both light and dark system appearances.

## Find and replace

Cmd-F opens a per-document Find and Replace panel. Cmd-G finds the next match;
Shift-Cmd-G finds the previous one. Search wraps, crosses formatting boundaries,
and treats the query literally, not as a regular expression. Match Case controls
case sensitivity. Case-insensitive search uses one-to-one Unicode lowercase
mappings; locale-specific or expanding folds such as `ß` to `SS` are not supported.

Replace changes the currently selected matching text. Replace All uses
nonoverlapping matches from the original document and is one undoable edit.
Unmatched formatting is retained; inserted replacement text inherits the style
at the start of each match. An empty query is rejected.

## Extended features

- **Native files:** save as `.leanwrite` (older native extensions also work) to retain page settings, structures,
  named styles, annotations, generated fields and review state. Unsupported RTF saves are refused. Office formats are converted and may simplify features; native files retain the full app model. Save As chooses the format
  from the filename extension. Files are versioned JSON, bounded to 1 GB.
- **Pages and PDF:** File → Page Layout, Print Preview, Export PDF, and Print
  (Cmd-P). Insert → Page Break. Page dimensions, margins, running header/footer,
  page numbers, and pagination are supported. Preview/print/export share a PDF;
  editing uses a continuous canvas. PDF layout refuses content that cannot fit.
- **Named styles:** define current formatting, apply it to text, and redefine
  it to update linked uses. Overlapping applications replace prior range links.
- **Structure:** fixed tables up to 100×20 cells, inline PNG/JPEG (3 MB; width
  1–480 points), headings, bookmarks and hyperlinks. Tables need a paragraph
  boundary and retain whole rows of newline-delimited cells. Image captions
  are tooltips and appear in the PDF captions appendix; floating placement,
  merged cells and structured clipboard are not implemented.
- **Fields:** generate contents and bookmark-text references. Review → Update
  Contents and References regenerates them in one undo step. Page-number fields
  and continuous automatic updates are not implemented. Outline navigates IDs.
- **Notes/review:** page-bottom footnotes, endnotes in an appendix, comments,
  navigation sections, tracked text edits and undoable accept/reject. Resolve
  overlapping changes before editing their ranges; annotations cannot overlap
  tracked edits. Formatting changes are not tracked. Spelling uses the built-in Lean checker.
- **Recovery/backups:** dirty windows write atomic snapshots every ten seconds
  under `~/Library/Application Support/LeanWrite/Recovery/`. Relaunch offers
  Recover, Keep for Later, or Discard Recovery; recovered content opens unsaved.
  Saves create a sibling `.bak` of the previous file before atomic replacement.
  A failed backup prevents overwriting the original. Up to ten seconds of edits
  may be absent from recovery after a crash.
- **Templates/merge:** File → New from Template opens an unsaved native copy.
  Mail Merge from JSON expands `{{Name}}` using string values in an array of
  records. Missing fields reject the whole batch; values are never recursively
  expanded. A uniquely named output folder contains the personalized documents.
  Limits: input 1 MB, 1000 records, output batch 10 MB. No CSV integration yet.

Try `examples/Extended.leanwrite`, `examples/LetterTemplate.leanwrite`, and
`examples/MergeRecords.json`.

## File interchange (0.4.0)

- Open/save DOCX, OpenDocument text (`.odt`), and UTF-8 TXT. Export HTML.
- Ordinary Save keeps the opened filename and format. Save As chooses by extension.
- Before overwriting a foreign or externally changed converted file, the warning
  offers **Choose New Filename** (default), **Overwrite**, and **Cancel**.
  A SHA-256 extended attribute identifies unchanged files last saved here; missing
  or mismatched tags warn conservatively. This is not an authentication mechanism.
- A `.bak` preserves the previous file before atomic replacement. Failed backups
  and conversions leave the original untouched. Imported runs pass Lean validation.
- Common text, fonts, size, emphasis, color, alignment and basic paragraph spacing
  are mapped through Cocoa. Complex tables, images, fields, links, review and page
  structure may be simplified or lost. Imported attachments become `[Image]`;
  exported note bodies become trailing text. Keep native working copies.
- Office files are bounded to 10 MB, 128 ZIP entries and 10 MB expanded data.
  Encrypted documents and unsafe/unsupported containers are rejected.
- `.pages` conversion uses **Apple Pages installed in /Applications**, with macOS
  Automation permission, on private local working copies through DOCX. Single-file
  Pages documents only; switch package documents to Single File in Pages first.
  The bridge is implemented but **not successfully verified here**: macOS returns
  error -10822 when starting the Apple event operation. No fake Pages files are
  written on failure. A normal desktop acceptance test remains necessary.
- Numbers spreadsheets are not supported. “LeanCalc” in the request was interpreted
  as LeanWrite. Existing native names/schema and recovery paths remain compatible.

The editor fixes its 48-point writing inset and prevents horizontal scrolling from
hiding it during opening and resizing. The GUI smoke harness checks this geometry,
but the managed session still aborts before the UI checks; visual acceptance is open.

`make test` passes all 460 finite checks and rechecks all 79 Lean theorems
against fresh production dependencies. `SRC/TEST/guarantees.py` also passes its three
finite checks. New native converters and Pages automation are not formally verified;
whole-file round trips, whole-app crash freedom and exclusive local privacy remain
unproved. Current headless results: `tmp/refactor/test.log` and `tmp/refactor/guarantees.log`.
The prior GUI result is in `tmp/full-rename/gui-result.json`; the prior Pages result remains in `tmp/leanwrite/pages.log`.

The older strict Lean ODT codec remains tested independently; the desktop now uses
the broader Cocoa adapter. No OpenOffice/LibreOffice desktop exchange is claimed.

## RTF support and limits

Supported: RTF 1, Windows-1252 and Unicode UTF-16 escapes, surrogate pairs,
scoped fallback text, escaped punctuation, paragraphs, tabs, bold/italic/underline,
multiple named fonts, half-point sizes, RGB colors, explicit page breaks, alignment, left/right/first
indents, line spacing, and paragraph spacing. Default tab stops include Cocoa's
complete 28-point sequence. Basic lists save as visible marker text and hanging
indents, which other RTF readers can display without proprietary list metadata.

RTF output is normalized rather than byte-identical to input. Generator/info
metadata is discarded. Cocoa color-profile metadata is retained so sRGB and
calibrated RGB colors keep their appearance. Platform font aliases are normalized
only when doing so preserves the same font and intrinsic bold/italic traits.

Images, tables, embedded objects, fields, tracked changes, advanced list tables,
custom tab stops, distinct underline colors, and unsupported font encodings or
controls are rejected. The original file and current document remain intact.
Limits: 10 million Unicode scalar values; 128 nested groups; 200 MB RTF; 256 font and
color-table entries (the writer reserves a color entry for automatic ink).
Edits that would exceed the saved-format limits are rejected before changing
state. Empty-document insertion-only formatting is not persisted until text is
inserted. Complex IME composition and full accessibility remain unverified.

## Build and test

Requirements for building: Xcode Command Line Tools and the pinned
`leanprover/lean4:v4.35.0-rc3` toolchain.

```sh
make app       # compile Lean through C, build AppKit adapter, package/sign app
make test      # formal proofs plus Lean/protocol/native headless tests
make test-proofs # fresh Lean proof build, axiom audit, source-hash evidence
make test-gui  # actual multiwindow GUI smoke test; ordinary desktop Terminal
make docs      # compile LeanWrite.pdf (and the local status page, if present)
make release   # docs/tests, signed app ZIP and checksum in RELEASES/ (local, not tracked)
```

`SRC/LEAN/PROOFS/LeanWriteProof/Verified.lean` supplies 79 public kernel-checked theorems about the production
implementation: ranges, selection, history, rejection handling, replacement,
annotation movement, Unicode text, formatting, and selected validation gates.
The clean-saved-state theorem explicitly assumes nonempty serialized metadata.
`make test-proofs` freshly compiles all production Lean imports and audits each
theorem, permitting only Lean's standard logical axioms. `verification.json`
records specification/proof coverage, layer imports, theorem names, axiom dependencies, and source hashes; the detailed log is
`tmp/proofs/audit.log`. These proofs do not establish whole-app crash-freedom,
privacy, or file-format round trips. Nine added results include the supplementary
Unicode-unit round trip, logical selection success, and a proof that the native
format cannot recover every snapshot detail because it omits selection/typing
state. See Sections 3.1–3.2 of the guide for plain-language scope and limits.
`python3 SRC/TEST/guarantees.py` runs three additional finite save/reload checks
through the compiled core and temporary local files; these are not universal
round-trip proofs. The requested network-save-only privacy rule conflicts with
the app's use of the system clipboard and printing.

`SRC/TOOLS/build.sh` invokes the installed toolchain directly. Set
`LEANWRITE_TOOLCHAIN` if it is outside `~/.elan/toolchains`. Lake's C backend is
explicitly selected. Generated C is in `.lake/build/ir/`; the resulting engine is
`.lake/build/bin/leanwriteCore`. The script sets the macOS deployment target to
14.0 and constructs/signs a staging bundle before replacing `dist/LeanWrite.app`.
A failed build leaves the previous application in place.

The automated suite has 196 Lean checks, 40 original protocol groups, and
55 original native checks, and adds extended protocol/native cases plus an
independent ZIP/XML reader. See `LeanWrite.pdf` (Unit tests) for final totals and
`tmp/phase-work/all-tests.log` for results. New coverage includes structured
round trips, anchor edits, fields/styles, review, merge, page geometry and
footnotes, images, independent compressed ODT fixtures, failed backups and
forced-engine-stop recovery. PDF samples are visually inspected.

The GUI harness was retried but aborted before reporting passes in this managed
session. Stage 1 is the version previously confirmed working by the user.
`make test-gui` now includes preview, structured saves, recovery and spelling;
run it in an ordinary desktop Terminal. Real printer dialogs, VoiceOver,
keyboard workflows, IME, whole-application crash/restart, and installation remain
unverified. Release steps
are repeatable; bit-identical binaries and notarization are not claimed.

## Linux and Windows

`SRC/TK` is a second window around the same Lean engine, written in Tcl/Tk 9.0.4 with a
small C launcher. It speaks the engine's JSON protocol, as the AppKit adapter does. No
Lean code differs between platforms. The adapter itself is tested, not proved.

```sh
# Linux x86_64: Tcl/Tk 9.0.4 installed in DIR, and gcc, libX11, libXft and libjpeg-turbo headers
python3 SRC/TOOLS/build_release_tk.py --toolchain LEAN --tcltk-prefix DIR
dist/LeanWrite/bin/LeanWrite                    # run it
dist/LeanWrite/bin/LeanWrite --self-test        # engine, file, clipboard and preferences checks
dist/LeanWrite/bin/LeanWrite --gui-self-test    # editing in real windows (needs a display)
```

On Windows, `SRC/TOOLS/release_windows.ps1` builds everything from the pinned archives in
`veriapps-build.toml`, which also holds the Linux steps.

What it has: editing and all formatting commands, paragraph styles, lists, find and replace
with whole words and wildcards, tables, PNG and JPEG pictures (size, crop, rotate), links,
bookmarks, contents, notes, comment threads, tracked changes with author and date, spelling
with suggestions, smart quotes and dashes, Private mode, preferences and defaults for new
documents, the ruler, zoom, Open Recent, Duplicate, Revert to Saved, recovery copies,
templates and mail merge. It opens and saves `.leanwrite`, RTF, ODT and TXT.

What the macOS app has and this does not:

- DOCX, HTML and Apple Pages files. ODT and RTF go through the Lean codecs, which refuse most
  files written by other programs and cannot save tables, pictures, notes or lists (ODT).
- Printing, print preview and PDF export, and so page counts and new page number fields.
  Updating the contents list here leaves out its page numbers (after a warning); documents
  with page number fields are not updated at all.
- Rich text from other programs: it is pasted as plain text. Copying gives other programs
  plain text, and on Linux also RTF. Text cannot be dragged.
- Show Invisibles.
- On screen, table cells are lines labelled with their row and column instead of a grid,
  text does not flow around pictures, and justified paragraphs look left-aligned. The
  document keeps these settings.

`SRC/TK/README.txt` ships with the program and repeats this list for its users.

## Icons and project notes

**Writer's Quill (C)** is the selected icon. The original **Folded Page (A)** is
preserved in Section 4 of `LeanWrite.pdf`, as requested. Original PNGs and updated
built-in image-generation prompts remain under `assets/icons/`.

```sh
bash SRC/TOOLS/make-icon.sh A   # switch to the saved Folded Page alternative
make app
```

Use `C` to return to Writer's Quill. The packaging script preserves originals,
resamples platform icon sizes with `sips`, and encodes a standard ICNS container.

`SRC/DOC/LeanWrite.tex` maintains
the user guide, tests, staged roadmap, and icon archive, with a clickable
front-page contents list. Its High-level specifications section lists the proved specifications and distinguishes existing proof evidence from candidate properties; its Feature requests section holds the ranked feature requests, the remaining acceptance checks and the comparisons with LibreOffice Writer, Pages, Google Docs and Microsoft Word. Notes text files
are not read.
