#!/bin/bash
set -euo pipefail
here="$PWD"
mkdir -p work/radeon/bin
glslangValidator -V src/test.comp -o work/radeon/bin/step.spv
g++ -O3 -std=c++20 src/test.cpp -lvulkan -o work/radeon/bin/check
cd work/radeon
if [ "${1:-}" = smoke ];then
 head -c $((9232*512)) ../test.seeds >sample
 dd if=../test.seeds of=end bs=9232 skip=512 count=1 status=none
 bin/check sample end $((512<<24)) >report
 head -1 report
 exit
fi
until grep -q 'work/test.end' ../test.log;do sleep 30;done
TERM=xterm timeout 16s script -qec nvtop nvtop.log </dev/null >/dev/null 2>&1 &
bin/check ../test.seeds ../test.end 1500000000000 >"$here/evidence/test/radeon.txt"
date -u
