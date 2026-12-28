"""Fixed layer 24 test at 3T. No timing claim for the next site record."""
from pathlib import Path
from decimal import Decimal as D,getcontext
import csv,sys
getcontext().prec=44
here=Path(__file__).resolve().parents[1]
pub=Path(sys.argv[1])/'studies'
def read(f):
 with f.open() as h:return list(csv.DictReader(h))
x=read(here/'evidence/lrrll/terminal.csv')[24]
goal=int(x['threshold'])+1
assert int(x['T'])==3000000000000 and int(x['firstHeavy'])==0 and goal==1881951
a=read(pub/'layer-visits/llrrl/terminal.csv')[24]
b=next(z for z in read(pub/'five-phases/evidence/layer_counts.csv') if z['mode']=='power' and int(z['end'])==2**38 and int(z['layer'])==24)
print('Prospective LRRLL layer 24. Set at three trillion moves.')
print('First one-based move with',goal,'visits to pre-turn face layer 24.')
print('Score observed / predicted - 1, +/-1% for all forecasts. No extension included.')
for label,m,j in [('LRRLL',int(x['T']),int(x['visits'])),('LLRRL',int(a['T']),int(a['visits'])),('Other four',4*2**38,sum(int(b[z]) for z in ['LLLRR','LLRRL','RRLLL','RLLLR']))]:
 print(label,goal,'*',m,'/',j,'=',f'{D(goal*m)/j:,.3f}')
