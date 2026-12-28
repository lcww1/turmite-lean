#!/bin/bash
# The optional LEAN_PATH supplies the pinned dependencies as documented.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out="${1:?new scratch directory}"
mkdir "$out";out=$(cd "$out" && pwd)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0 LEAN_NUM_THREADS=4
export LEAN_PATH="$out:${LEAN_PATH:?include the checked earlier modules and their dependencies}"
cd "$src"
lean -v
for m in Outflow PhaseFlow ReverseFlow West ChecksFlow;do
 lean -s65536 -o "$out/$m.olean" "$m.lean" >"$out/$m.log" 2>&1 || { cat "$out/$m.log";exit 1; }
 if [ "$m" = ChecksFlow ];then
   cmp "$out/$m.log" axioms.txt
   cat "$out/$m.log"
 else
   test ! -s "$out/$m.log"
 fi
done
leanchecker Outflow PhaseFlow ReverseFlow West ChecksFlow
echo "Recompiled five modules and replayed them with leanchecker. All 22 axiom reports matched."
