#!/usr/bin/env bash
# Set up Lean without Docker and build the project. Safe to run again.
#
#   bash tools/setup_native.sh        default build
#   bash tools/setup_native.sh all    everything, with the three large sets of certificates
#
# Installs elan (the Lean version manager) if it is missing, fetches Mathlib's compiled files,
# and runs the build. On a fresh Linux machine the default build takes about an hour and a
# half after the downloads (estimated); "all" (see FermatHeavy.lean) takes about two hours
# and 15 GB. PARI/GP, used by the .gp experiments only, comes from the system packages.
set -euo pipefail
cd "$(dirname "$0")/.."

# libuv's io_uring backend has been seen to hang lake in restored cloud sessions.
export UV_USE_IO_URING=0

if [ ! -x "$HOME/.elan/bin/elan" ] && ! command -v elan >/dev/null 2>&1; then
  curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"

lake exe cache get
# Three files need about 9 GB of memory each; built one after the other they fit in 15 GB.
for m in ThirtySeven.Eighteen FortyOne.Twenty FortyThree.TwentyOne; do
  lake build "Fermat.$m.Principal"
done
if [ "${1:-}" = "all" ]; then
  lake build Fermat FermatHeavy
else
  lake build
fi

if ! command -v gp >/dev/null 2>&1; then
  echo "note: PARI/GP not found; install the package pari-gp to run experiments/*.gp"
fi
