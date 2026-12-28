"""Set a prospective layer 23 test, fixed at 1.5 trillion LRRLL moves."""
from pathlib import Path
from decimal import Decimal as D
import sys,csv
E=Path(__file__).resolve().parents[1]/'evidence'
pub=Path(sys.argv[1])/'studies'
def read(f):
 with f.open() as h:return list(csv.DictReader(h))
x=read(E/'lrrll/terminal.csv')[23]
threshold=int(x['threshold'])+1
assert int(x['T'])==1500000000000 and int(x['firstHeavy'])==0 and threshold==1803551
a=read(pub/'layer-visits/llrrl/terminal.csv')[23]
b=next(z for z in read(pub/'five-phases/evidence/layer_counts.csv') if z['mode']=='power' and int(z['end'])==2**38 and int(z['layer'])==23)
assert int(a['firstHeavy'])==0
print('Prospective LRRLL layer 23. Set at 1.5 trillion moves. No continuation implied.')
print('One-based visit',threshold,'to the pre-turn face. Score observed / predicted - 1, +/-1% for all forecasts.')
print('LLRRL had no layer 23 qualifying time at 1T. That forecast now uses its endpoint rate.')
for label,m,j in [('LRRLL',int(x['T']),int(x['visits'])),('LLRRL',int(a['T']),int(a['visits'])),('Other four',4*2**38,sum(int(b[z]) for z in ['LLLRR','LLRRL','RRLLL','RLLLR']))]:
 print(label,threshold,'*',m,'/',j,'=',f'{D(threshold*m)/j:,.3f}')
