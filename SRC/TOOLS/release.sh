#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
make docs
make test
version=$(/usr/libexec/PlistBuddy -c 'Print :CFBundleShortVersionString' dist/LeanWrite.app/Contents/Info.plist)
mkdir -p RELEASES
archive="RELEASES/LeanWrite-${version}-macOS-arm64.zip"
/usr/bin/ditto -c -k --keepParent dist/LeanWrite.app "$archive"
(cd RELEASES && shasum -a 256 "${archive#RELEASES/}") > "$archive.sha256"
echo "Packaged $archive; checksum written beside it."
