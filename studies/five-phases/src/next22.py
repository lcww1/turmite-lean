"""Make the next comparison from the published LLRRL benchmark and the completed panels."""
from pathlib import Path
from fractions import Fraction
import sys,csv
root=Path(sys.argv[1])
def read(f):
    with (root/f).open() as h:return list(csv.DictReader(h))
v=read("lrrll/terminal.csv")[22]
assert (int(v['T']),int(v['r']),int(v['visits']),int(v['firstHeavy']))==(750000000000,22,900180,0)
need=int(v['threshold'])+1
assert need==1725151
# Published LLRRL results at 10^12, layer 22.
a=read("llrrl22.csv")[0]
assert [int(a[k]) for k in ['T','r','threshold','firstHeavy']]==[10**12,22,862750,720786827228]
z=next(row for row in read('layer_counts.csv') if row['mode']=='power' and int(row['end'])==2**38 and int(row['layer'])==22)
x=sum(int(z[w]) for w in ['LLLRR','LLRRL','RRLLL','RLLLR'])
print("LRRLL layer 22. Locked locally at 750,000,000,000 moves on 28 December 2026.")
print("Target is visit 1,725,151. One-based moves. Report all errors (observed / predicted - 1), tolerance +/-1%.")
for name,num,den in [
    ('LLRRL first threshold',int(a['firstHeavy']),int(a['threshold'])+1),
    ('LRRLL endpoint rate',int(v['T']),int(v['visits'])),
    ('Four other phases pooled, equal exposure',4*(1<<38),x)]:
    y=Fraction(need*num,den)
    print(f"{name}  {need} * {num} / {den} = {float(y):,.3f} moves")
print("This file schedules no work. These are deterministic forecasts, not confidence limits.")
