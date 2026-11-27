#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
make docs
make test
version=$(/usr/libexec/PlistBuddy -c 'Print :CFBundleShortVersionString' dist/LeanWrite.app/Contents/Info.plist)
archive="dist/LeanWrite-${version}-macOS-arm64.zip"
/usr/bin/ditto -c -k --keepParent dist/LeanWrite.app "$archive"
(cd dist && shasum -a 256 "${archive#dist/}") > "$archive.sha256"
echo "Packaged $archive; checksum written beside it."
