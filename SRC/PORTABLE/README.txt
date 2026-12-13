LeanWrite 0.4.1 for Linux and Windows
======================================

A word processor whose document logic is written in Lean and compiled through C.
The Lean engine (leanwriteCore) is the same program as in the macOS app: it owns text
edits, formatting, search, undo history, document structure, review, fields, mail merge
and the RTF and native .leanwrite formats. On Linux and Windows the window, menus and
dialogs are drawn with Tcl/Tk 9.0.4 (leanwrite.tcl); each document window starts its
own engine.

Run
  Linux:    LeanWrite/bin/LeanWrite [FILE ...]
            Needs an X11 or XWayland session with libX11, libXft and fontconfig
            (present on desktop distributions).
  Windows:  LeanWrite\LeanWrite.exe   (Windows 10 1903 or later; nothing to install)

Files
  .leanwrite  the native format: keeps page settings, structure, named styles,
              annotations, fields and review state (also opens .leanword/.lword)
  .rtf        Rich Text, read and written by the Lean RTF codec (no structure)
  .txt        UTF-8 plain text (Save As .txt keeps only the characters)
  Saving keeps a .bak of the previous file and replaces the file in one step.
  Unsaved windows write recovery copies every ten seconds
  (Linux: ~/.local/share/LeanWrite/Recovery, Windows: %LOCALAPPDATA%\LeanWrite\Recovery).

Shortcuts use Ctrl where the Mac app uses Command: Ctrl+N/O/S/Shift+S/W/Q, Ctrl+Z,
Ctrl+Shift+Z (or Ctrl+Y), Ctrl+X/C/V, Ctrl+A, Ctrl+B/I/U, Ctrl+F, Ctrl+G or F3
(Shift for previous), Ctrl+Enter for a page break.

Same as on macOS: editing, inline and paragraph formatting, lists, find and replace,
undo/redo, named styles, tables, PNG/JPEG images (PNG and GIF are drawn; JPEG keeps a
placeholder on screen), bookmarks, links, headings, contents and cross-reference
fields, footnotes, endnotes, comments, tracked changes, page layout settings, templates,
mail merge from JSON, recovery copies.

macOS only (they use AppKit/Cocoa): DOCX, ODT, HTML and Apple Pages conversion, PDF
export, print preview and printing, spelling, rich-text (RTF) clipboard (Linux and
Windows copy and paste plain text). Tk draws "justify" paragraphs left-aligned and
tables as bordered cell lines.

Self-tests
  LeanWrite --self-test       engine and file checks without a window
  LeanWrite --gui-self-test   the same editing paths through real windows

Proof record: verification.json next to this file, written by the proof check of
this release build (every Lean specification, its proof, the axioms it uses and the
SHA-256 of each checked source file).

Licences: share/licenses/leanwrite (Linux) or licenses\ (Windows): Lean and its
bundled libraries, Tcl/Tk, and the MinGW-w64 runtime (Windows).
