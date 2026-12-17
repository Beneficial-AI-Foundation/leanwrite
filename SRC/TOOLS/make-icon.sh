#!/bin/bash
# Package a chosen original PNG into the standard macOS icon sizes.
set -euo pipefail
cd "$(dirname "$0")/../.."
choice="${1:-}"
case "$choice" in
  A) source_icon="SRC/DATA/icons/option-a-folded-page.png" ;;
  B) source_icon="SRC/DATA/icons/option-b-proof-page.png" ;;
  C) source_icon="SRC/DATA/icons/option-c-writers-quill.png" ;;
  *) echo "Usage: bash SRC/TOOLS/make-icon.sh A|B|C" >&2; exit 2 ;;
esac
mkdir -p tmp
icon_work="$(mktemp -d tmp/leanwrite-icon.XXXXXX)"
trap 'rm -rf "$icon_work"' EXIT
iconset="$icon_work/LeanWrite.iconset"
mkdir "$iconset"
for base in 16 32 128 256 512; do
  for scale in 1 2; do
    pixels=$((base * scale))
    suffix=""
    if [[ "$scale" == 2 ]]; then suffix="@2x"; fi
    sips -z "$pixels" "$pixels" "$source_icon" \
      --out "$iconset/icon_${base}x${base}${suffix}.png" >/dev/null
  done
done
# Some managed macOS sessions cannot use iconutil's encoder. The fallback
# packages the same sips-generated PNG representations in the documented ICNS
# chunk format; it does not redraw or modify the original artwork.
if ! iconutil -c icns "$iconset" -o SRC/DATA/icons/LeanWrite.icns 2>/dev/null; then
  python3 SRC/TOOLS/pack-icon.py "$iconset" SRC/DATA/icons/LeanWrite.icns
fi
printf '%s\n' "$choice" > SRC/DATA/icons/selected.txt
echo "Packaged icon $choice as SRC/DATA/icons/LeanWrite.icns; original PNGs retained."
