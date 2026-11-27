#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
toolchain="$(tr -d '\n' < lean-toolchain)"
toolchain_dir="${toolchain//\//--}"
toolchain_dir="${toolchain_dir//:/---}"
leanwrite_toolchain="${LEANWRITE_TOOLCHAIN:-$HOME/.elan/toolchains/$toolchain_dir}"
if [[ ! -x "$leanwrite_toolchain/bin/lean" ]]; then
  echo "Install $toolchain with elan, or set LEANWRITE_TOOLCHAIN to its directory." >&2
  exit 1
fi
export PATH="$leanwrite_toolchain/bin:$PATH"
export LEAN_SYSROOT="$leanwrite_toolchain"
# Lake otherwise tags this toolchain's output with a future macOS version.
export MACOSX_DEPLOYMENT_TARGET=14.0
exec lake "$@"
