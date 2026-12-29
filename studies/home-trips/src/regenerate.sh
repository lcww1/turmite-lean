#!/bin/bash
# Full dynamics regeneration in empty scratch, using a sibling checkout named public.
set -eu -o pipefail
test ! -e work && test ! -e run && test ! -e evidence || { echo 'Use empty scratch with src and public only.';exit 1; }
export PUB="$PWD/public" BASE="$PWD/public/studies/completed-trips"
test "$(git -C public rev-parse HEAD)" = "79ce03a8a623b609d3919b1468cee03a8a09990c"
mkdir -p work/seed bin evidence/test
case "${1:-}" in
LRRLL)
 glslangValidator -V src/step.comp -o bin/step.spv
 g++ -O3 -std=c++20 src/vulkan.cpp -lvulkan -o bin/gpu
 bash src/cpu.sh >work/cpu.log 2>&1
 cp run/stages evidence/
 bash src/vk.sh >work/vk.log 2>&1
 bash src/crossing.sh
 python3 -B src/check25.py public
 python3 -B src/record.py public
 python3 -B src/survival.py public --write
 python3 -B src/next26.py public >forecast26.txt
 ;;
LLRRL)
 export OLD3="$PWD/work/early" OLD6="$PWD/work/prior"
 mkdir -p "$OLD3" "$OLD6"
 (cd "$OLD3";ln -s "$PUB/studies/return-costs/src" src;bash src/regenerate.sh;ln -s "$OLD3/evidence/boundary.csv.gz" work/all.csv.gz)
 (cd "$OLD6";bash "$BASE/src/continuation.sh" >prior.log 2>&1)
 for m in head middle reverse;do ln -s "$OLD3/work/$m.seeds" "$OLD3/work/$m.end" work/seed;done
 for x in end seeds;do ln -s "$OLD6/work/test.$x" "work/seed/past.$x";done
 g++ -O3 -std=c++20 -fopenmp -march=native src/walk.cpp -o work/walk
 OMP_NUM_THREADS=3 work/walk work/seed work/baseline >work/baseline.log 2>&1
 bash src/continuation.sh >work/test.log 2>&1
 bash src/follow.sh >work/fresh.log 2>&1
 bash src/radeon.sh
 bash src/after.sh
 bash src/profiles.sh
 python3 -B src/bands.py --write
 python3 -B src/extract_pair.py
 g++ -std=c++20 -O3 src/isolated.cpp -o work/isolated
 work/isolated >evidence/pair/replay.txt
 bash src/continue-six.sh
 bash src/audit-six.sh
 python3 -B src/bands.py --six --write
 ;;
*) echo 'Choose LRRLL or LLRRL';exit 1 ;;
esac
