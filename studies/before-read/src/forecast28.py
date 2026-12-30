"""Repeat the previously specified comparison, with the new LRRLL exposure."""
from pathlib import Path
from decimal import Decimal as D,getcontext
import csv
getcontext().prec=45
import sys
s=Path(sys.argv[1])/'studies'
def rows(f):
    with f.open() as src:return list(csv.DictReader(src))
a=rows(Path(__file__).resolve().parents[1]/'evidence/lrrll/terminal.csv')[28]
assert [int(a[k]) for k in ['T','r','visits','threshold','firstHeavy']]==[48000000000000,28,1329846,2195550,0]
b=rows(s/'layer-visits/llrrl/terminal.csv')[28]
assert [int(b[k]) for k in ['T','r','visits']]==[10**12,28,27370]
c,=[r for r in rows(s/'five-phases/evidence/layer_counts.csv') if (r['mode'],int(r['end']),int(r['layer']))==('power',2**38,28)]
pooled=sum(int(c[w]) for w in ['LLLRR','LLRRL','RRLLL','RLLLR'])
need=int(a['threshold'])+1
print('Prospective LRRLL layer 28. Fixed at 48 trillion LRRLL moves, before any further extension.')
print('First one-based move reaching 2,195,551 visits to pre-turn face layer 28.')
print('Primary model LRRLL. Score observed / predicted - 1 at full precision. Tolerance +/-1% for each.')
for label,t,count in [('LRRLL',int(a['T']),int(a['visits'])),('LLRRL',int(b['T']),int(b['visits'])),('Other four phases pooled',2**40,pooled)]:
    print(f'{label} {need} * {t} / {count} = {D(need*t)/count:,.3f}')
