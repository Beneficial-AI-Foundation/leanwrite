#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
make docs
make test
version=$(/usr/libexec/PlistBuddy -c 'Print :CFBundleShortVersionString' dist/LeanWord.app/Contents/Info.plist)
archive="dist/LeanWord-${version}-macOS-arm64.zip"
/usr/bin/ditto -c -k --keepParent dist/LeanWord.app "$archive"
shasum -a 256 "$archive" > "$archive.sha256"
echo "Packaged $archive; checksum written beside it."
