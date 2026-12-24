#!/bin/sh
# usage: reproduce.sh OUT_DIR
# Generates the certificate data for the budget below and checks everything with the Lean kernel.
# Needs: python3 with numpy and highspy, g++, Lean 4.37.0-rc1 and a built Mathlib.
#   LEAN_BIN  directory holding `lean`       (default: already on PATH)
#   MATHLIB_PATH  LEAN_PATH of the Mathlib project (required)
#   JOBS          pieces built at once (default 1)
set -e
BUDGET=156900          # the only place to change besides new data; see lean/Cand/Final.lean for the range
src=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
[ -n "$LEAN_BIN" ] && export PATH=$LEAN_BIN:$PATH
g++ -O3 -march=native -shared -fPIC -o $src/gen2/libdlpcover.so $src/gen2/dlp.cpp
TNUM=$BUDGET OMP_NUM_THREADS=1 ORDER=G,I,Wig,Wif,Wgik,H2,H1,F \
  python3 $src/gen2/gen.py $out 1400 > $out/gen.log     # about 5 min, 1.5 GB at most
grep -E "^CLOSED|^tree|^export" $out/gen.log
sh $src/assemble.sh $out $BUDGET
# elan picks the Lean version from the current directory, so take the repository's pin along
if [ -f $src/../lean-toolchain ]; then cp $src/../lean-toolchain $out/; fi
cd $out
export LEAN_PATH=$out/out:$MATHLIB_PATH
one() {                              # module name, e.g. Cand.Check
  f=$(echo $1 | tr . /); mkdir -p out/$(dirname $f)
  echo "== $1"; lean -j1 -M 9000 -o out/$f.olean $f.lean
}
for m in Nine.Defs Cand.Check Cand.Rep Cand.Sem Cand.Req Cand.Fast Cand.Blocks Cand.Cover Cand.Main \
         Cand.Data.Pats Cand.Top; do one $m; done
n=$(ls Cand/P/P[0-9]*.lean | wc -l); mkdir -p out/Cand/P
# the pieces are independent; JOBS=2 or more builds several at once (up to 4 GB each)
seq 0 $((n-1)) | xargs -P ${JOBS:-1} -I{} sh -c 'lean -j1 -M 9000 -o out/Cand/P/P{}.olean Cand/P/P{}.lean && echo "== Cand.P.P{}"'
for m in Cand.Run Bound157.Blocks Bound157.Anchors Bound157.Lemma3 Bound157.Lemma4 Cand.Final; do one $m; done
if [ "$BUDGET" = 156900 ]; then
  one Cand.Bound1569
  cp $src/audit/AuditSpec.lean $src/audit/AuditProof.lean .
  one AuditSpec          # the statement restated over Mathlib only
  one AuditProof         # proved from the theorems above; prints the axioms used
fi
echo DONE
