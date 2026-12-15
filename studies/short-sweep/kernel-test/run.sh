#!/bin/bash
# Use a fresh copy on the research volume.
set -eu
export LEAN_PATH=. LEAN_NUM_THREADS=1
date -u
lean --version
if [ "$#" -eq 1 ];then
   mkdir n49 n8
   c++ -std=c++17 -O3 "$1/scripts/single_right_classification/finite.cpp" -o propose
   ./propose n49 49 418 667 7054464 983040
   ./propose n8 8 2048 4096 714701696 714636160
   set -- n49/7.txt n8/1.txt
fi
shasum -a 256 "$1" "$2" | awk '{print $1}'
python3 cases.py blank 11 17920 9 First
python3 cases.py "$1" 47 32768 9 Small
python3 cases.py "$2" 6 65536 10 Wide
python3 audit.py "$1" "$2"
python3 negative.py
for t in Routing Packet First Negative Small Wide;do
   echo "$t"
   if ! /usr/bin/time -l lean -o "$t.olean" "$t.lean" >"$t.build" 2>&1;then head -c 320 "$t.build";exit 1;fi
   /usr/bin/time -l leanchecker -v "$t" >"$t.replay" 2>&1
   head -5 "$t.build"
   head -4 "$t.replay"
   wc -c "$t.olean"
done
shasum -a 256 First.dat Negative.dat Small.dat Wide.dat
date -u
