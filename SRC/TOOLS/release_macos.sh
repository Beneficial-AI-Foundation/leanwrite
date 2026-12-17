#!/bin/bash
# LeanWrite release build for macOS on Apple silicon (arm64), from pinned sources.
# VeriLib's macOS builder runs it (veriapps-build.toml, [platform.macos-arm64]). The app is
# the AppKit app of SRC/TOOLS/build.sh; only GMP and libuv are built here.
#
#   bash SRC/TOOLS/release_macos.sh <deps_dir> <out_dir>
#
# Writes <out_dir>/LeanWrite-macos-arm64.zip. The build is offline and byte for byte
# reproducible: the same commit, sources, Lean toolchain and Xcode Command Line Tools
# give the same ZIP.
#
# Inputs, and nothing else:
#   - <deps_dir>: the macOS [[source]] archives of veriapps-build.toml (gmp, libuv), either
#     as <deps_dir>/<name>/<file> (VeriLib layout) or <deps_dir>/<file>. Each sha256 is checked.
#   - The Lean toolchain leanprover/lean4:v4.35.0-rc3: $LEAN_TOOLCHAIN, default
#     ~/.elan/toolchains/leanprover--lean4---v4.35.0-rc3.
#   - Xcode Command Line Tools (clang, ld, make, codesign, python3) in /usr/bin.
#   - SOURCE_DATE_EPOCH: the commit time; taken from git when unset and in a checkout.
#
# Steps: build static GMP and libuv for macOS 14, check the proofs (SRC/TOOLS/check_proofs.py,
# as `make test-proofs`; the release fails if it fails), build dist/LeanWrite.app with
# build_release.py (Lean unit tests, protocol tests, AppKit headless tests, ad-hoc
# signature), run the app's desktop checks (--smoke-test; the release fails on any FAIL),
# pack the ZIP deterministically and check that the packed app still verifies.
# VeriLib then signs the app with its Developer ID and has Apple notarize it.
set -euo pipefail

if [ $# -ne 2 ]; then
    echo "usage: bash SRC/TOOLS/release_macos.sh <deps_dir> <out_dir>" >&2
    exit 2
fi

ROOT=$(cd "$(dirname "$0")/../.." && pwd -P)
DEPS=$(cd "$1" && pwd -P)
mkdir -p "$2"
OUT=$(cd "$2" && pwd -P)
TOOLCHAIN=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc3}
OUTPUT=LeanWrite-macos-arm64.zip

# Pinned sources: name, file, sha256 (the same entries as veriapps-build.toml).
SOURCES="
gmp   gmp-6.3.0.tar.xz           a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898
libuv libuv-v1.53.0-dist.tar.gz  21425fa398be98b51181a1885df31428092d5435c4373a396351e427322e5f1b
"

fail() { echo "release_macos.sh: $*" >&2; exit 1; }
step() { echo; echo "=== $*"; }

[ "$(uname -s)" = Darwin ] || fail "macOS required"
[ "$(uname -m)" = arm64 ] || fail "Apple silicon (arm64) required"
for tool in /usr/bin/clang /usr/bin/make /usr/bin/python3 /usr/bin/codesign /usr/bin/xcrun /usr/bin/otool /usr/bin/ditto; do
    [ -x "$tool" ] || fail "missing $tool (install the Xcode Command Line Tools)"
done
[ -x "$TOOLCHAIN/bin/lean" ] || fail "Lean toolchain not found at $TOOLCHAIN (set LEAN_TOOLCHAIN)"
"$TOOLCHAIN/bin/lean" --version | grep -q 'version 4.35.0-rc3,' || fail "$TOOLCHAIN is not Lean 4.35.0-rc3"

if [ -z "${SOURCE_DATE_EPOCH:-}" ]; then
    SOURCE_DATE_EPOCH=$(git -C "$ROOT" log -1 --format=%ct 2>/dev/null) ||
        fail "SOURCE_DATE_EPOCH is unset and $ROOT is not a git checkout"
fi
export SOURCE_DATE_EPOCH

# A fixed environment: no locale, timezone or user settings leak into the build.
export TZ=UTC LC_ALL=C LANG=C PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1
export PATH=/usr/bin:/bin:/usr/sbin:/sbin
export MACOSX_DEPLOYMENT_TARGET=14.0
export ZERO_AR_DATE=1  # ar/libtool/ld: no timestamps in archives or debug maps
unset CFLAGS CPPFLAGS LDFLAGS CC CXX LEANWRITE_TOOLCHAIN
JOBS=$(sysctl -n hw.ncpu)

WORK=$(mktemp -d "${TMPDIR:-/tmp}/leanwrite-release.XXXXXX")
WORK=$(cd "$WORK" && pwd -P)
trap 'rm -rf "$WORK"' EXIT
# Paths that differ between runs never reach the binaries: the build directory is
# mapped to a constant and nothing is compiled with debug information.
COMPAT=$WORK/compat
MAP="-g0 -ffile-prefix-map=$WORK=/build"
mkdir -p "$WORK/src" "$COMPAT/licenses"

step "Checking pinned sources in $DEPS"
archive_path() {
    if [ -f "$DEPS/$1/$2" ]; then echo "$DEPS/$1/$2"
    elif [ -f "$DEPS/$2" ]; then echo "$DEPS/$2"
    else fail "missing source archive $2 (expected $DEPS/$1/$2)"
    fi
}
echo "$SOURCES" | while read -r name file sha; do
    [ -n "$name" ] || continue
    path=$(archive_path "$name" "$file")
    actual=$(shasum -a 256 "$path" | cut -d' ' -f1)
    [ "$actual" = "$sha" ] || fail "sha256 mismatch for $file: $actual, expected $sha"
    echo "ok  $sha  $file"
    mkdir -p "$WORK/src/$name"
    tar -xf "$path" -C "$WORK/src/$name" --strip-components=1
done

step "GMP 6.3.0 (static)"
(cd "$WORK/src/gmp" &&
    ./configure --build=aarch64-apple-darwin --host=aarch64-apple-darwin \
        --prefix="$WORK/gmp" --enable-static --disable-shared CFLAGS="-O2 $MAP" &&
    make -j"$JOBS" && make install)
cp "$WORK/gmp/lib/libgmp.a" "$COMPAT/"
for name in COPYING COPYING.LESSERv3 COPYINGv2; do cp "$WORK/src/gmp/$name" "$COMPAT/licenses/gmp-$name"; done

step "libuv 1.53.0 (static)"
(cd "$WORK/src/libuv" &&
    ./configure --prefix="$WORK/libuv" --enable-static --disable-shared CFLAGS="-O2 $MAP" &&
    make -j"$JOBS" && make install)
cp "$WORK/libuv/lib/libuv.a" "$COMPAT/"
for name in LICENSE LICENSE-extra; do cp "$WORK/src/libuv/$name" "$COMPAT/licenses/libuv-$name"; done

cd "$ROOT"

step "Proof check (SRC/TOOLS/check_proofs.py)"
LEANWRITE_TOOLCHAIN="$TOOLCHAIN" python3 SRC/TOOLS/check_proofs.py

step "LeanWrite.app (self-tests, ad-hoc signature)"
python3 SRC/TOOLS/build_release.py --toolchain "$TOOLCHAIN" --compat-libs "$COMPAT"

APP=dist/LeanWrite.app
for binary in "$APP/Contents/MacOS/LeanWrite" "$APP/Contents/MacOS/leanwriteCore"; do
    if otool -L "$binary" | tail -n +2 | grep -v -e '^\s*/usr/lib/' -e '^\s*/System/Library/'; then
        fail "$binary links libraries outside the OS"
    fi
    otool -l "$binary" | grep -A3 LC_BUILD_VERSION | grep -q 'minos 14.0' || fail "$binary does not target macOS 14.0"
done

step "Desktop checks (LeanWrite --smoke-test)"
# The app's own checks in a real window (SRC/NATIVE/Smoke.m, `make test-gui`). They need a
# desktop session. Any FAIL, a non-zero exit or a run of more than ten minutes fails the
# release. Without a desktop session they cannot run and are skipped with a notice; set
# LEANWRITE_REQUIRE_SMOKE=1 to make that fail the release too.
if [ "$(launchctl managername 2>/dev/null)" = Aqua ]; then
    mkdir "$WORK/smoke"
    "$ROOT/$APP/Contents/MacOS/LeanWrite" --smoke-test "$WORK/smoke" > "$WORK/smoke.log" 2>&1 &
    smoke=$!
    ( sleep 600; kill "$smoke" 2>/dev/null ) &
    watchdog=$!
    status=0; wait "$smoke" || status=$?
    kill "$watchdog" 2>/dev/null || true
    tail -n 3 "$WORK/smoke.log"
    if [ "$status" -ne 0 ] || grep -q '^FAIL' "$WORK/smoke.log" || ! grep -q 'native integration checks passed' "$WORK/smoke.log"; then
        grep '^FAIL' "$WORK/smoke.log" >&2 || true
        fail "the desktop checks failed (exit status $status)"
    fi
elif [ "${LEANWRITE_REQUIRE_SMOKE:-0}" = 1 ]; then
    fail "no desktop session for the desktop checks, and LEANWRITE_REQUIRE_SMOKE=1"
else
    echo "SKIPPED: the desktop checks need a desktop session, and this build has none."
fi

step "Packing $OUTPUT"
python3 SRC/TOOLS/pack_zip.py "$APP" "$OUT/$OUTPUT"
# The packed app must be exactly the built app, still validly signed.
mkdir "$WORK/unpacked"
/usr/bin/ditto -x -k "$OUT/$OUTPUT" "$WORK/unpacked"
diff -r "$APP" "$WORK/unpacked/LeanWrite.app"
codesign --verify --deep --strict "$WORK/unpacked/LeanWrite.app"
if xattr -r "$WORK/unpacked/LeanWrite.app" | grep -v com.apple.provenance | grep -q .; then fail "extended attributes in $OUTPUT"; fi
echo
echo "Built: $OUT/$OUTPUT"
shasum -a 256 "$OUT/$OUTPUT"
