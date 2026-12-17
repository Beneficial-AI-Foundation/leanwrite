#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export MACOSX_DEPLOYMENT_TARGET=14.0
bash SRC/TOOLS/lake.sh build leanwriteCore
# Where the finished app goes. Set LEANWRITE_DIST to build beside a copy that is in use.
dist="${LEANWRITE_DIST:-dist}"
mkdir -p "$dist" tmp
app_stage="$(mktemp -d tmp/leanwrite-app.XXXXXX)"
trap 'rm -rf "$app_stage"' EXIT
bundle="$app_stage/LeanWrite.app/Contents"
mkdir -p "$bundle/MacOS" "$bundle/Resources"
xcrun clang -fobjc-arc -O2 -Wall -Wextra -Wno-unused-parameter \
  -framework Cocoa -framework UniformTypeIdentifiers -framework PDFKit -lz \
  SRC/NATIVE/App.m SRC/NATIVE/Bridge.m SRC/NATIVE/Layout.m SRC/NATIVE/Features.m SRC/NATIVE/Interface.m SRC/NATIVE/Interchange.m SRC/NATIVE/Office.m SRC/NATIVE/Smoke.m -o "$bundle/MacOS/LeanWrite"
cp .lake/build/bin/leanwriteCore "$bundle/MacOS/leanwriteCore"
cp SRC/NATIVE/Info.plist "$bundle/Info.plist"
cp SRC/NATIVE/PagesConvert.applescript "$bundle/Resources/PagesConvert.applescript"
# Word list for the spelling checker built into the Lean engine: SCOWL (see
# SRC/DATA/README.md) plus this project's additions. SCOWL's notice ships with it.
cat SRC/DATA/words.txt SRC/DATA/words-extra.txt > "$bundle/Resources/words.txt"
cp SRC/DATA/SCOWL-Copyright.txt "$bundle/Resources/SCOWL-Copyright.txt"
# Help > LeanWrite User Guide opens the short guide for users. The long
# developer document (SRC/DOC/LeanWrite.pdf) is not put into the app.
if [[ -f SRC/DOC/UserGuide.pdf ]]; then cp SRC/DOC/UserGuide.pdf "$bundle/Resources/LeanWrite User Guide.pdf"; fi
mkdir -p "$bundle/Resources/Licenses"
cp LICENSE "$bundle/Resources/Licenses/LeanWrite-LICENSE"
if [[ -f SRC/DATA/icons/LeanWrite.icns ]]; then
  cp SRC/DATA/icons/LeanWrite.icns "$bundle/Resources/LeanWrite.icns"
  /usr/libexec/PlistBuddy -c 'Set :CFBundleIconFile LeanWrite.icns' "$bundle/Info.plist" 2>/dev/null || \
    /usr/libexec/PlistBuddy -c 'Add :CFBundleIconFile string LeanWrite.icns' "$bundle/Info.plist"
fi
for sample in SRC/DATA/examples/*.rtf SRC/DATA/examples/*.leanwrite SRC/DATA/examples/*.json; do
  if [[ -f "$sample" ]]; then cp "$sample" "$bundle/Resources/"; fi
done
codesign --force --deep --sign - "$app_stage/LeanWrite.app"
codesign --verify --deep --strict "$app_stage/LeanWrite.app"
# Replace the bundle only after a successful build/sign, without overwriting
# executable files that a running copy may still have mapped.
if [[ -e "$dist/LeanWrite.app" ]]; then mv "$dist/LeanWrite.app" "$app_stage/previous.app"; fi
if ! mv "$app_stage/LeanWrite.app" "$dist/LeanWrite.app"; then
  if [[ -e "$app_stage/previous.app" ]]; then mv "$app_stage/previous.app" "$dist/LeanWrite.app"; fi
  exit 1
fi
echo "Built $dist/LeanWrite.app (Lean core compiled through C)."
