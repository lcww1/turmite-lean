#!/bin/bash
# New blocks are aligned to the start of this independent extension.
set -euo pipefail
mkdir -p work/six evidence/six
root=work/six
if ! test -s $root/jobs; then
 python3 -B - <<'PY' >$root/jobs
s=3000000000000
i=0
while s<6000000000000:
    t=min(s+2**36,6000000000000)
    i+=1;print(f'{i:02}',s,t);s=t
PY
fi
prev=evidence/test/test.end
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
cp "$prev" evidence/six/test.end
cp "$root/jobs" evidence/six/jobs
date -u
