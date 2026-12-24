#!/bin/sh
# assemble DATA_DIR BUDGET : copy the hand-written modules next to the generated ones
set -e
src=$(cd "$(dirname "$0")" && pwd)/lean
dst=$1
mkdir -p $dst/Cand $dst/Nine $dst/Bound157
for m in Check Rep Sem Req Fast Blocks Cover Main Final Bound1569; do cp $src/Cand/$m.lean $dst/Cand/; done
cp $src/Bound157/*.lean $dst/Bound157/
cp $src/Nine/Defs.lean $dst/Nine/
sed -i "s/^def BUDGET : Nat := .*/def BUDGET : Nat := $2/" $dst/Cand/Check.lean
