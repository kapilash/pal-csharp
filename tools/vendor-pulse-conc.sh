#!/usr/bin/env bash
# Vendor Pulse.Lib.Conc.* from pulse-conc into pulse/conc (doc/translation.md R34.1).
#
#   tools/vendor-pulse-conc.sh <pulse-conc checkout> [<commit>]   copy, and rewrite the PIN
#   tools/vendor-pulse-conc.sh --check                            the gate: files match the PIN
#
# Files are taken from the commit's tree (`git show <commit>:lib/<file>`), never from
# the checkout's working directory, so an uncommitted edit there cannot be vendored
# under a commit id that does not contain it. The commit defaults to the checkout's
# HEAD. The PIN records the upstream repository, the commit, and the SHA-256 of every
# vendored file; --check fails if a vendored file was edited in place, added or removed.
# A change to the library is made upstream and re-vendored, not patched here.

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
DEST="$ROOT/pulse/conc"
PIN="$DEST/PIN"
UPSTREAM="https://github.com/kapilash/pulse-conc"

hashes() { (cd "$DEST" && find . -maxdepth 1 -name 'Pulse.Lib.Conc.*.fst*' -printf '%f\n' | LC_ALL=C sort | xargs -r sha256sum); }

if [[ "${1:-}" == "--check" ]]; then
  if [[ ! -f "$PIN" ]]; then echo "pulse-conc: $PIN missing" >&2; exit 1; fi
  expected="$(sed -n '/^# files$/,$p' "$PIN" | tail -n +2)"
  if [[ "$(hashes)" != "$expected" ]]; then
    echo "pulse-conc: pulse/conc differs from its PIN; change pulse-conc upstream and re-run tools/vendor-pulse-conc.sh" >&2
    diff <(echo "$expected") <(hashes) >&2 || true
    exit 1
  fi
  echo "pulse-conc: OK ($(sed -n 's/^commit=//p' "$PIN"))"
  exit 0
fi

SRC="${1:?usage: tools/vendor-pulse-conc.sh <pulse-conc checkout> [<commit>] | --check}"
COMMIT="$(git -C "$SRC" rev-parse "${2:-HEAD}^{commit}")"

mkdir -p "$DEST"
find "$DEST" -maxdepth 1 -name 'Pulse.Lib.Conc.*.fst*' -delete
git -C "$SRC" ls-tree --name-only "$COMMIT" lib/ | grep -E '^lib/Pulse\.Lib\.Conc\..*\.fsti?$' | while read -r f; do
  git -C "$SRC" show "$COMMIT:$f" > "$DEST/$(basename "$f")"
done

{
  echo "# Pulse.Lib.Conc.*, vendored by tools/vendor-pulse-conc.sh. Do not edit these files"
  echo "# here: change pulse-conc and re-vendor. Checked by tools/vendor-pulse-conc.sh --check."
  echo "repo=$UPSTREAM"
  echo "commit=$COMMIT"
  echo "# files"
  hashes
} > "$PIN"

echo "vendored pulse-conc $COMMIT into pulse/conc:"
sed -n '/^# files$/,$p' "$PIN" | tail -n +2 | awk '{print "  " $2}'
