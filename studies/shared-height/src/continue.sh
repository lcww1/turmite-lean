#!/bin/bash
# New blocks are aligned to the start of this independent extension.
set -euo pipefail
mkdir -p work/twelve evidence/twelve
root=work/twelve
if ! test -s $root/jobs; then
 python3 -B - <<'PY' >$root/jobs
s=6000000000000
i=0
while s<12000000000000:
    t=min(s+2**36,12000000000000)
    i+=1;print(f'{i:02}',s,t);s=t
PY
fi
prev=original/study/evidence/six/test.end
while read -r i a b;do
 d=$root/$i;mkdir -p "$d"
 if ! test -f "$d/ready";then
    echo "starting $i $a $b";date -u
    nice -n 15 work/continuation "$prev" "$d/test.csv" "$d/test.seeds" "$d/test.end" "$a" "$b" 22 0 2>"$d/log"
    cmp -n 9232 "$prev" "$d/test.seeds"
    tail -1 "$d/log"
    touch "$d/ready"
 fi
 prev="$d/test.end"
done <"$root/jobs"
cp "$prev" evidence/twelve/test.end
cp "$root/jobs" evidence/twelve/jobs
date -u
