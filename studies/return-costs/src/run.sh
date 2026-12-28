#!/bin/bash
# Run from a new workspace with BASE pointing at the published west-returns study.
set -euo pipefail
mkdir -p work evidence/lrrll
test ! -e run
bash src/cpu.sh >work/cpu.log 2>&1 &
cpid=$!
trap 'kill "$cpid" 2>/dev/null || :' EXIT
until [ -f run/progress-1 ];do kill -0 "$cpid" || { tail work/cpu.log;exit 3; };sleep 1;done
bash src/monitor.sh >work/mon.log 2>&1 &
mpid=$!
trap 'kill "$cpid" "$mpid" 2>/dev/null || :' EXIT
while kill -0 "$cpid" 2>/dev/null && kill -0 "$mpid" 2>/dev/null;do sleep 3;done
if ! kill -0 "$mpid" 2>/dev/null;then wait "$mpid" || { tail work/mon.log;exit 1; };fi
wait "$cpid" || { tail work/cpu.log;exit 1; }
if kill -0 "$mpid" 2>/dev/null;then wait "$mpid" || { tail work/mon.log;exit 1; };fi
trap - EXIT
test -s evidence/lrrll/end.bin
cp run/stages evidence/stages
tail -2 work/cpu.log;tail -2 work/mon.log
