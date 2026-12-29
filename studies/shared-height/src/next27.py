"""Repeat the previously specified comparison, with the new LRRLL exposure."""
from pathlib import Path
from decimal import Decimal as D,getcontext
import csv
getcontext().prec=45
s=Path(__file__).resolve().parents[2]
def rows(f):
    with f.open() as src:return list(csv.DictReader(src))
a=rows(s/'shared-height/evidence/lrrll/terminal.csv')[27]
assert [int(a[k]) for k in ['T','r','visits','threshold','firstHeavy']]==[24000000000000,27,1244376,2117150,0]
b=rows(s/'layer-visits/llrrl/terminal.csv')[27]
assert [int(b[k]) for k in ['T','r','visits']]==[10**12,27,52418]
c,=[r for r in rows(s/'five-phases/evidence/layer_counts.csv') if (r['mode'],int(r['end']),int(r['layer']))==('power',2**38,27)]
pooled=sum(int(c[w]) for w in ['LLLRR','LLRRL','RRLLL','RLLLR'])
need=int(a['threshold'])+1
print('Prospective LRRLL layer 27. Fixed at 24 trillion moves before extending either phase.')
print('First one-based move reaching 2,117,151 visits to pre-turn face layer 27.')
print('Primary model LRRLL. Score observed / predicted - 1 at full precision. Tolerance +/-1% for each.')
for label,t,count in [('LRRLL',int(a['T']),int(a['visits'])),('LLRRL',int(b['T']),int(b['visits'])),('Other four phases pooled',2**40,pooled)]:
    print(f'{label} {need} * {t} / {count} = {D(need*t)/count:,.3f}')
