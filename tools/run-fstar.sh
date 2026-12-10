#!/usr/bin/env bash
# Run F* with the pal-csharp Pulse support library on the include path.
#
# The F* used is $FSTAR_HOME/bin/fstar.exe when FSTAR_HOME is set (an F* source
# checkout built with `make`, or a binary release), and otherwise the pinned
# toolchain that `make tools` installs into tools/fstar.
#
# Mirrors pal/opt/run-fstar.sh.

set -euo pipefail

TOOLS_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="$(dirname "$TOOLS_DIR")"
FSTAR="$("$TOOLS_DIR/fstar-exe.sh")"

exec "$FSTAR" ${OTHERFLAGS:-} --include "$REPO_DIR/pulse" "$@"
