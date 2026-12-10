#!/usr/bin/env bash
# Print the path of the fstar.exe this repository uses, or fail saying why there is none.
#
#  * $FSTAR_HOME/bin/fstar.exe, when FSTAR_HOME is set;
#  * otherwise tools/fstar/bin/fstar.exe, the pinned toolchain from `make tools`.

set -euo pipefail

TOOLS_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

if [[ -n "${FSTAR_HOME:-}" ]]; then
  FSTAR="$FSTAR_HOME/bin/fstar.exe"
  HINT="FSTAR_HOME=$FSTAR_HOME has no built F*; build it there with 'make'"
else
  FSTAR="$TOOLS_DIR/fstar/bin/fstar.exe"
  HINT="run 'make tools' (or tools/install-fstar.sh), or set FSTAR_HOME"
fi

if [[ ! -x "$FSTAR" ]]; then
  echo "error: $FSTAR not found; $HINT" >&2
  exit 1
fi
echo "$FSTAR"
