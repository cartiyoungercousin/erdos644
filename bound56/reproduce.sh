#!/bin/sh
# usage: reproduce.sh OUT_DIR
# Checks every module of the 5k/6 + 1 proof with the Lean kernel and prints the axioms.
#   LEAN_BIN  directory holding `lean`       (default: already on PATH)
#   MATHLIB_PATH  LEAN_PATH of the Mathlib project (required)
set -e
src=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
[ -n "$LEAN_BIN" ] && export PATH=$LEAN_BIN:$PATH
export LEAN_PATH=$out:$MATHLIB_PATH
cd "$src"
for m in Nine.Defs Six.Blocks Six.Anchors Six.Lemma3 Six.Lemma4a Six.Lemma4b Six.Lemma4 Six.Tools Six.Gap \
         Six.Reply1 Six.Reply2 Six.Compare Six.C4 Six.Colour Six.C9 Six.Trace Six.Numeric Six.Final \
         Audit IndependentAudit; do
  f=$(echo $m | tr . /); mkdir -p "$out/$(dirname $f)"
  echo "== $m"; lean -s 262144 -j1 -M 8000 -o "$out/$f.olean" $f.lean
done
echo DONE
