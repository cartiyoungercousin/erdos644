#!/bin/sh
# usage: reproduce.sh OUT_DIR
# Generates the certificate data for the budget below and checks everything with the Lean kernel.
# Needs: python3 with numpy and highspy, g++, Lean 4.37.0-rc1 and a built Mathlib.
#   LEAN_BIN  directory holding `lean`       (default: already on PATH)
#   MATHLIB_PATH  LEAN_PATH of the Mathlib project (required)
set -e
BUDGET=156700          # the only place to change besides new data; see lean/Cand/Final.lean for the range
src=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
[ -n "$LEAN_BIN" ] && export PATH=$LEAN_BIN:$PATH
g++ -O3 -march=native -shared -fPIC -o $src/gen2/libdlpcover.so $src/gen2/dlp.cpp
TNUM=$BUDGET OMP_NUM_THREADS=1 ORDER=G,R,N,D,O \
  python3 $src/gen2/gen.py $out 2400 > $out/gen.log     # about 5 min, 1.5 GB at most
grep -E "^CLOSED|^tree|^export" $out/gen.log
sh $src/assemble.sh $out $BUDGET
cd $out
export LEAN_PATH=$out/out:$MATHLIB_PATH
one() {                              # module name, e.g. Cand.Check
  f=$(echo $1 | tr . /); mkdir -p out/$(dirname $f)
  echo "== $1"; lean -s 262144 -j1 -M 8000 -o out/$f.olean $f.lean
}
for m in Nine.Defs Cand.Check Cand.Rep Cand.Sem Cand.Req Cand.Fast Cand.Blocks Cand.Cover Cand.Main \
         Cand.Data.Pats Cand.Top; do one $m; done
n=$(ls Cand/P/P[0-9]*.lean | wc -l); i=0
while [ $i -lt $n ]; do one Cand.P.P$i; i=$((i+1)); done
for m in Cand.Run Bound157.Blocks Bound157.Anchors Bound157.Lemma3 Bound157.Lemma4a Bound157.Lemma4b Bound157.Lemma4 Cand.Final; do one $m; done
if [ "$BUDGET" = 156700 ]; then one Cand.Bound1567; fi
