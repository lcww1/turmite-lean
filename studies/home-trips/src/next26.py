"""Fixed layer 26 test at 12T. No timing claim for the next site record."""
from pathlib import Path
from decimal import Decimal as D,getcontext
import csv,sys
getcontext().prec=44
here=Path(__file__).resolve().parents[1]
pub=Path(sys.argv[1])/'studies'
def read(f):
 with f.open() as h:return list(csv.DictReader(h))
x=read(here/'evidence/lrrll/terminal.csv')[26]
goal=int(x['threshold'])+1
assert int(x['T'])==12000000000000 and int(x['firstHeavy'])==0 and goal==2038751
a=read(pub/'layer-visits/llrrl/terminal.csv')[26]
b=next(z for z in read(pub/'five-phases/evidence/layer_counts.csv') if z['mode']=='power' and int(z['end'])==2**38 and int(z['layer'])==26)
print('Prospective LRRLL layer 26. Set at twelve trillion moves.')
print('First one-based move with',goal,'visits to pre-turn face layer 26.')
print('Score observed / predicted - 1, +/-1% for all forecasts. No extension included.')
for label,m,j in [('LRRLL',int(x['T']),int(x['visits'])),('LLRRL',int(a['T']),int(a['visits'])),('Other four',4*2**38,sum(int(b[z]) for z in ['LLLRR','LLRRL','RRLLL','RLLLR']))]:
 print(label,goal,'*',m,'/',j,'=',f'{D(goal*m)/j:,.3f}')
