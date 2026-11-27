# Mac downloads

This folder is the download location in the repository's **Code** view.
Sign in with an account that has access to this private repository.

- [LeanWrite 0.4.1 for Apple Silicon](LeanWrite-0.4.1-macOS-arm64.zip) — complete Mac app, about 36 MB. Open the file page and use its download button.
- [SHA-256 checksum](LeanWrite-0.4.1-macOS-arm64.zip.sha256).

Unzip the archive, then open `LeanWrite.app` or move it into Applications. Lean,
the icon, examples and the Help guide are included. No developer tools are needed.
The app is locally ad-hoc signed, not Apple-notarized; macOS may require explicit
approval to open a downloaded copy. It targets Apple Silicon and macOS 14 or
later; older-system compatibility and desktop GUI/Pages acceptance remain open.

After downloading both files into one folder, run there:

```sh
shasum -a 256 -c LeanWrite-0.4.1-macOS-arm64.zip.sha256
```

The ZIP and checksum are byte-for-byte identical to the previously published
GitHub release assets. The app was built from revision
`17f1601503f6fd71a213d40ca942e86d50f2c407`. Its bundled guide reflects that build;
the current repository guide and README point to this folder.

Validation for that build: 405 automated application checks and all 71 Lean
proofs passed. The extracted app's signature and a bundled-engine state request
were checked. No new desktop GUI pass is claimed.

Future `make release` runs place their ZIP and checksum in this folder. The
unpacked build app remains in `dist/LeanWrite.app`. The original GitHub Release
page points here; the downloads are maintained in this Code-view folder.
