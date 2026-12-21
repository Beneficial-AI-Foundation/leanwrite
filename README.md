# LeanWrite

Source repository: [Beneficial-AI-Foundation/leanwrite](https://github.com/Beneficial-AI-Foundation/leanwrite).
Licence: MIT (see [LICENSE](LICENSE)).

LeanWrite is a word processor whose document logic is written in Lean and compiled
through C. The Lean engine (`leanwriteCore`) owns text edits, formatting, search, undo
history, document structure, review, fields, mail merge, spelling, preferences, and the
RTF, ODT and native `.leanwrite` formats. Properties of the engine are stated as Lean
specifications and proved. The window around the engine is ordinary, unproved code that
talks to the engine only through request and reply lines. Each document window starts
its own engine.

## The three builds

The engine is the same Lean code on every platform. Only the window differs.

| Build | Window code | Source | Notes |
| --- | --- | --- | --- |
| macOS (Apple silicon, macOS 14 or later) | AppKit, Objective-C | `SRC/NATIVE` | The full app: also opens and saves Word, HTML and Pages files through Apple's converters, prints and exports PDF. |
| Linux (x86_64, glibc 2.35 or later) | Tcl/Tk 9.0.4, with a small C launcher | `SRC/TK` | Fewer features; see below. |
| Windows (x86_64, Windows 10 1903 or later) | the same Tcl/Tk code | `SRC/TK` | As Linux. |

`veriapps-build.toml` holds the release recipe for all three. VeriLib builds each one
twice from pinned inputs and requires identical output; the macOS release is then signed
with a Developer ID and notarized. A local `make app` build is ad-hoc signed only.

What the Linux and Windows build lacks, compared with the Mac app:

- HTML and Apple Pages files. The Tcl/Tk app opens simple DOCX documents and exports Word
  copies with text and basic character formatting. Use native LeanWrite files to keep the
  complete document. Tk uses the Lean ODT and RTF codecs, which accept a restricted subset.
- Printing, print preview and PDF export, and so page counts and new page number fields.
- Formatted text from other programs is pasted as plain text. Copying gives other programs
  plain text, and on Linux also RTF. Text cannot be dragged.
- Show Invisibles.
- On screen, table cells are lines labelled with their row and column instead of a grid,
  text does not flow around pictures, and justified paragraphs look left-aligned. The
  document keeps these settings.

`SRC/TK/README.txt` ships with that build and repeats this list for its users.

## Guides

- `SRC/DOC/UserGuide.pdf` (source `SRC/DOC/UserGuide.tex`) is the short user guide. Every
  build carries it, and Help > LeanWrite User Guide opens it. Its last page covers Windows
  and Linux.
- The developer document (specifications in detail, architecture, verification work,
  tests, bug reports and feature requests) is kept by the author and is not in this
  repository or in any download.

## Source layout

Everything that is built, tested or shipped is under `SRC`. The root holds only what
tools expect there.

```text
SRC/
  LEAN/
    CODE/    the LeanWrite library (the engine) and the Lean unit tests
    SPECS/   the LeanWriteSpec library: the specifications
      LeanWriteSpec/
        SPECS_FOR_HUMAN/   61 primary specifications (proof-graph roots), by category
        SECONDARY_SPECS/   13 supporting specifications used by other proofs
    PROOFS/  the LeanWriteProof library: one proof per specification
    SPEC/    the VeriApps Challenge: the primary specifications restated for VeriLib
  NATIVE/    the macOS window (AppKit) and its tests
  TK/        the Linux and Windows window (Tcl/Tk) and its self-tests
  TEST/      Python tests of the engine's request and reply protocol
  TOOLS/     build, release and verification tools
  DATA/      spelling word list, example documents, icons, version.txt
  DOC/       the two guides, as LaTeX and PDF
```

At the root: `LICENSE` and `README.md`; `Makefile`; `lakefile.toml`, `lake-manifest.json`
and `lean-toolchain` (the Lake project that builds the app); `veriapps-build.toml` (the
release recipe VeriLib reads); `specs.csv` (the primary specifications, generated);
`verification.json` (the record of the last proof check).

Dependencies point from `LeanWriteProof` to `LeanWriteSpec` to `LeanWrite`. CODE imports
neither other library, and SPECS imports no PROOFS. `SRC/LEAN` is also a Lake project of
its own (`SRC/LEAN/lakefile.toml`), which is the one VeriLib certifies.

## Specifications and proofs

There are 74 specifications, each with a proof of exactly that statement: 61 primary
(Privacy & Security 16, Stability 11, Correctness 34) and 13 supporting. The
[specification index](SRC/LEAN/SPECS/README.md) explains the grouping. Primary means a
root of the proof dependency graph; supporting means used in another specification's
proof. There is no separate catalogue: the folder, file name, description and definition
name in the Lean files are the inventory, and `specs.csv` is generated from them by
`SRC/TOOLS/specs_csv.py`.

What the proofs cover is the Lean engine. They do not cover the window code (AppKit on
macOS, Tcl/Tk on Windows and Linux), the C compiler and runtime, the operating system or
the file system; those are tested or trusted. One primary specification, about the
engine's only contact with the outside world, is an equation that holds by definition;
its description says which of its consequences are true by construction and not theorems.
The proofs do not establish whole-app crash freedom, that nothing leaves the computer, or
round trips through other programs' file formats.

## Build and test

Requirements on a Mac: Xcode Command Line Tools and the pinned toolchain
`leanprover/lean4:v4.35.0-rc3` (set `LEANWRITE_TOOLCHAIN` if it is not under
`~/.elan/toolchains`).

```sh
make app          # compile Lean through C, build the AppKit window, sign ad hoc: dist/LeanWrite.app
make test         # the proof checks, then the Lean, protocol and headless AppKit tests
make test-proofs  # fresh check of every proof, axiom audit, specs.csv, Challenge and version checks
make test-gui     # the app's own checks in a real window; needs a desktop session
make docs         # compile the two guides
```

`make test-proofs` rebuilds all Lean modules from scratch, checks each proof against its
specification, permits only Lean's three standard axioms, and writes `verification.json`.
It also checks that `specs.csv` and the VeriApps Challenge are exactly what the tools
generate from the specifications, and that the version is the same in every place.

Linux and Windows:

```sh
# Linux x86_64: Tcl/Tk 9.0.4 installed in DIR, and gcc, libX11, libXft and libjpeg-turbo headers
python3 SRC/TOOLS/build_release_tk.py --toolchain LEAN --tcltk-prefix DIR
dist/LeanWrite/bin/LeanWrite                    # run it
dist/LeanWrite/bin/LeanWrite --self-test        # engine, file, clipboard and preferences checks
dist/LeanWrite/bin/LeanWrite --gui-self-test    # editing in real windows (needs a display)
```

On Windows, `SRC/TOOLS/release_windows.ps1` builds everything from the pinned archives
listed in `veriapps-build.toml`.

## Versions

`SRC/DATA/version.txt` holds the release version (now `0.7.1`) and a build
number that goes up with each release. Every build shows both in its About box.
`SRC/TOOLS/version.py --check` fails if the Mac `Info.plist`, the lakefiles or the user
guide disagree with that file, or if `LEANWRITE_RELEASE_VERSION` names a different
version; the release builds run it.

## Third-party material

The spelling word list `SRC/DATA/words.txt` is derived from SCOWL by Kevin Atkinson; its
notice, `SRC/DATA/SCOWL-Copyright.txt`, ships with every build (see `SRC/DATA/README.md`).
Each release archive also carries the licences of Lean and its bundled libraries, and on
Linux and Windows those of Tcl/Tk, libjpeg-turbo (Linux) and the MinGW-w64 runtime
(Windows), beside LeanWrite's own.
