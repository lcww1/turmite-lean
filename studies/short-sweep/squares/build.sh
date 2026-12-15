#!/usr/bin/env bash
# Usage: bash build.sh NEW_OUTPUT_DIRECTORY
set -euo pipefail
if [ "$#" != 1 ]; then
    printf '%s\n' 'Give one new output directory.' >&2
    exit 2
fi
mkdir "$1"
out=$(cd "$1" && pwd -P)
cd "$(dirname "$0")"
export LEAN_PATH="$out" LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python3 -B verify.py
base=(StripGeometry StretchGeometry Motion Copies Section Block Bounds Infinite Palette Frontiers Packed Finite Rows)
generic=(Approach Area Counted Asymptotics Extents Density Sample Window Crossing)
first=(Short14 Measured14 Samples14 Windows14)
second=(Short15 Measured15 Samples15 Windows15)
results=(Landings Results)
{
    lean --version
    for module in "${base[@]}" "${generic[@]}" "${first[@]}" "${second[@]}" "${results[@]}"; do
        printf 'Elaborating %s\n' "$module"
        lean -j1 -M1600 -DElab.async=false -DmaxErrors=1 -o "$out/$module.olean" "$module.lean"
    done
    echo 'Replaying all 32 modules with leanchecker'
    leanchecker "${base[@]}"
    leanchecker "${generic[@]}"
    leanchecker "${first[@]}"
    leanchecker "${second[@]}"
    leanchecker "${results[@]}"
    echo 'Kernel replay complete'
} 2>&1 | tee "$out/build.log"
python3 -B verify.py "$out/build.log"
