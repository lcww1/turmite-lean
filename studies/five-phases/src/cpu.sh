#!/bin/bash
set -euo pipefail
# BASE points at the published visit study.
mkdir -p run evidence/lrrll
cp "$BASE/transfer/end.bin" run/c0.bin
cp "$BASE/transfer/next.txt" evidence/lrrll/forecast.txt
python3 -B - <<'PY'
import struct,csv,os
from pathlib import Path
base=Path(os.environ['BASE'])/'transfer'
x,y,d,z,a=struct.unpack('<iiii16384s',Path('run/c0.bin').read_bytes())
assert (x,y,d,z)==(0,-2,2,0) and max(a)<5 and sum(a)%5==377957122048%5
stats=[(0,)*5]*64
for row in csv.DictReader((base/'terminal.csv').open()):
    assert int(row['T'])==377957122048 and int(row['R'])==45
    stats[int(row['r'])]=tuple(int(row[k]) for k in ('visits','firstVisit','lastVisit','widestGap','firstHeavy'))
assert stats[21][0]==850733 and stats[21][-1]==0
assert sum(r[0] for r in stats)==377957122048
Path('run/report0.bin').write_bytes(struct.pack('<qii',377957122048,45,2)+Path('run/c0.bin').read_bytes()+b''.join(struct.pack('<5q',*h) for h in stats))
T=377957122048;B=1<<18;i=0
with open('run/stages','w') as f:
    while T<750000000000:
        end=min(T+(65536 if T<715000000000 else 16384)*B,750000000000)
        i+=1
        print(i,T//B,(end-T+B-1)//B,(end-1)%B+1,end,file=f)
        T=end
PY
clang++ -O3 -std=c++20 -mcpu=native src/cpu.cpp -o work/forward
while read -r i offset count len end;do
  work/forward run/c$((i-1)).bin run/starts-$i.bin run/c$i.tmp "$count" "$offset" "$len" 2>run/progress-$i || { tail -2 run/progress-$i;exit 4; }
  test "$(tail -1 run/progress-$i|cut -d, -f1)" = "$end"
  mv run/c$i.tmp run/c$i.bin
  tail -1 run/progress-$i
done <run/stages
date -u
