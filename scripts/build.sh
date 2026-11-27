#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
toolchain="$(tr -d '\n' < lean-toolchain)"
toolchain_dir="${toolchain//\//--}"
toolchain_dir="${toolchain_dir//:/---}"
leanword_toolchain="${LEANWORD_TOOLCHAIN:-$HOME/.elan/toolchains/$toolchain_dir}"
if [[ ! -x "$leanword_toolchain/bin/lean" ]]; then
  echo "Install $toolchain with elan, or set LEANWORD_TOOLCHAIN to its directory." >&2
  exit 1
fi
export PATH="$leanword_toolchain/bin:$PATH"
export LEAN_SYSROOT="$leanword_toolchain"
# Lake otherwise tags this toolchain's output with a future macOS version.
export MACOSX_DEPLOYMENT_TARGET=14.0
lake build leanwordCore leanwordTests
mkdir -p dist tmp
app_stage="$(mktemp -d tmp/leanword-app.XXXXXX)"
trap 'rm -rf "$app_stage"' EXIT
bundle="$app_stage/LeanWrite.app/Contents"
mkdir -p "$bundle/MacOS" "$bundle/Resources"
xcrun clang -fobjc-arc -O2 -Wall -Wextra -Wno-unused-parameter \
  -framework Cocoa -framework UniformTypeIdentifiers -framework PDFKit -lz \
  native/App.m native/Bridge.m native/Layout.m native/Features.m native/Interchange.m native/Office.m native/Smoke.m -o "$bundle/MacOS/LeanWrite"
cp .lake/build/bin/leanwordCore "$bundle/MacOS/leanwordCore"
cp native/Info.plist "$bundle/Info.plist"
cp native/PagesConvert.applescript "$bundle/Resources/PagesConvert.applescript"
if [[ -f LeanWord.pdf ]]; then cp LeanWord.pdf "$bundle/Resources/LeanWord.pdf"; fi
if [[ -f assets/icons/LeanWord.icns ]]; then
  cp assets/icons/LeanWord.icns "$bundle/Resources/LeanWord.icns"
  /usr/libexec/PlistBuddy -c 'Set :CFBundleIconFile LeanWord.icns' "$bundle/Info.plist" 2>/dev/null || \
    /usr/libexec/PlistBuddy -c 'Add :CFBundleIconFile string LeanWord.icns' "$bundle/Info.plist"
fi
for sample in examples/*.rtf examples/*.leanword examples/*.json; do
  if [[ -f "$sample" ]]; then cp "$sample" "$bundle/Resources/"; fi
done
codesign --force --deep --sign - "$app_stage/LeanWrite.app"
codesign --verify --deep --strict "$app_stage/LeanWrite.app"
# Replace the bundle only after a successful build/sign, without overwriting
# executable files that a running copy may still have mapped.
if [[ -e dist/LeanWrite.app ]]; then mv dist/LeanWrite.app "$app_stage/previous.app"; fi
if ! mv "$app_stage/LeanWrite.app" dist/LeanWrite.app; then
  if [[ -e "$app_stage/previous.app" ]]; then mv "$app_stage/previous.app" dist/LeanWrite.app; fi
  exit 1
fi
if [[ -d dist/LeanWord.app ]]; then mv dist/LeanWord.app "$app_stage/renamed-from-LeanWord.app"; fi
echo "Built dist/LeanWrite.app (Lean core compiled through C)."
