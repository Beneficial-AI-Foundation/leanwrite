LeanWrite for Linux and Windows
===============================

A word processor whose document logic is written in Lean and compiled through C.
The Lean engine (leanwriteCore) is the same program as in the macOS app: it owns text
edits, formatting, search, undo history, document structure, review, fields, mail merge,
spelling, preferences, and the RTF, ODT and .leanwrite formats. The window, menus and
dialogs are drawn with Tcl/Tk 9.0.4 (leanwrite.tcl); the macOS app draws them with AppKit.
Each document window starts its own engine.

Run
  Linux:    LeanWrite/bin/LeanWrite [FILE ...]
            Needs glibc 2.35 or newer (Debian 12, Ubuntu 22.04 and later) and an X11 or
            XWayland session with libX11, libXft and fontconfig (present on desktop
            distributions).
  Windows:  LeanWrite\LeanWrite.exe [FILE ...]   (Windows 10 1903 or later; nothing to install)
  Use -- before file names that start with a dash.
  --version shows the version. --help or -h lists the options.

Files
  .leanwrite  the native format; keeps everything (also opens .leanword and .lword)
  .rtf        Rich Text, read and written by the Lean codec: text and formatting, without
              tables, images, notes and other structure. RTF from other programs opens
              only if it uses nothing but the supported subset; otherwise it is refused.
  .odt        OpenDocument, read and written by the Lean codec, with the same limits.
              ODT files from other programs are mostly refused, for example when they use
              styles this codec does not know.
  .txt        UTF-8 plain text (Save As .txt keeps only the characters)
  .docx       Word body text and basic direct formatting (font, size, colour, bold, italic,
              underline and strikethrough). Files with unsupported body structures such as
              tables and inline images are refused. Named styles and page or review settings
              are outside the import scope. Save As .docx writes a converted copy and keeps
              unsaved edits in the current document. Use .leanwrite for the full document.
  Saving keeps a .bak of the previous file and replaces the file in one step. If another
  program changed the file since it was opened or saved here, LeanWrite asks first:
  Save As, Overwrite or Cancel.
  Recovery copies start off. In Preferences, enable local recovery copies for this session
  to write a copy every ten seconds while a window has unsaved changes. Private mode
  suspends these writes.
  (Linux: ~/.local/share/LeanWrite/Recovery, Windows: %LOCALAPPDATA%\LeanWrite\Recovery).
  Preferences: ~/.config/LeanWrite (Linux), %APPDATA%\LeanWrite (Windows).

Shortcuts use Ctrl where the Mac app uses Command. The menus show them. Different from
the Mac: Ctrl+Shift+V pastes without formatting, Ctrl+Shift+C and Ctrl+Shift+P copy and
paste a style, Ctrl+Shift+X strikes through, Ctrl+M and Ctrl+Shift+M change the indent.

Not in this version (the macOS app has them)
  - HTML and Apple Pages files
  - printing, print preview and PDF export; with them page counts, and page number fields
    (existing ones are kept in the document, and Update Contents and References refuses
    to change them)
  - the clipboard passes plain text to other programs, and on Linux also RTF; text from
    other programs is always pasted without its formatting
  - Show Invisibles, and dragging text
  - on screen: table cells are shown one below the other, each labelled "row,column", not
    as a grid; text does not flow around pictures; justified paragraphs look left-aligned.
    The document keeps all these settings and the macOS app shows them.
  - the program ends when its last window closes

Self-tests
  LeanWrite --self-test       engine, file, clipboard and preferences checks without a window
  LeanWrite --gui-self-test   the editing paths of the keyboard and the menus, in windows

Help
  Help > LeanWrite User Guide opens a short guide (a PDF). Its last page repeats the
  differences listed above. Help > LeanWrite Read Me opens this file. Help > About
  LeanWrite shows the release version and the build number.

Licences: share/licenses/leanwrite (Linux) or licenses\ (Windows). LeanWrite itself is
under the MIT licence (LeanWrite-LICENSE). The other files are the licences of what it
includes: Lean and its bundled libraries, Tcl/Tk, the SCOWL word list, libjpeg-turbo
(Linux) and the MinGW-w64 runtime (Windows).
