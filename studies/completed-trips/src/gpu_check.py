"""Compare Metal's switch counts with the two independently tabulated CPU site counts."""
from pathlib import Path
from collections import Counter
import sys,struct
from pairs import rows
if not __debug__:raise RuntimeError('enable assertions')
b=Path(sys.argv[1])/'studies/return-costs/evidence'
D=Path(__file__).resolve().parents[1]/'evidence/test'
def price(x,y,n,s):
 r=max(-x,x+1,-y,y+1)
 v[r]+=s*(2*(n//5)+min(2,max(0,n%5-2)))
 if r>=22:v[0]+=s*n
v=Counter()
for t,x,y,n in rows(b/'sites.csv.gz'):
 if t==10**12:price(x,y,n,-1)
for x,y,n in rows(D/'sites.csv.gz'):price(x,y,n,1)
x,y,d,pad=struct.unpack_from('<4i',(D/'test.end').read_bytes())
blocks=(500000000000+2**24-1)//2**24
t=(D/'metal.txt').read_text().splitlines()
assert t[0]==f'LLRRL Metal matched 500000000000 moves in {blocks} blocks, end {x} {y} {d}' and not pad
assert t[1:]==[f'{k},{v[k]}' for k in range(48)]
print(t[0],'all ring counts agree, exterior reads',v[0])
