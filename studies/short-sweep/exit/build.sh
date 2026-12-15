#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
    printf '%s\n' 'Usage: bash build.sh NEW_OUTPUT_DIRECTORY [TURMITE_LEAN_GIT_CHECKOUT]' >&2
    exit 2
fi
mkdir "$1"
out=$(cd "$1" && pwd -P)
if [ "$#" = 2 ]; then
    repo=$(cd "$2" && pwd -P)
fi
cd "$(dirname "$0")"
here=$PWD
export LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python3 -B verify.py
mkdir "$out/src" "$out/obj"
cp -- *.lean lean-toolchain "$out/src/"
cd "$out/src"
export LEAN_PATH="$out/obj"
modules=(Physical Runway Rigidity Panel Reset Literal History Checkpoint Frames Early Entrance Onset Support Results)
compile() {
    lean -j1 -M1600 -DElab.async=false -DmaxErrors=1 -o "$out/obj/$1.olean" "$1.lean"
}
{
    lean --version
    if [ "$#" = 2 ]; then
        python3 -B "$here/upstream.py" "$repo" "$PWD"
        while IFS= read -r module; do
            path=$(printf '%s' "$module" | tr . /)
            mkdir -p "$out/obj/$(dirname "$path")"
            compile "$path"
        done < upstream.txt
    else
        echo 'Standalone physical model'
    fi
    for module in "${modules[@]}"; do
        echo "Checking $module"
        compile "$module"
    done
    echo 'Replaying the 14 proof modules'
    leanchecker "${modules[@]}"
    echo 'Kernel replay complete'
} 2>&1 | tee "$out/build.log"
python3 -B "$here/verify.py" "$out/build.log"
