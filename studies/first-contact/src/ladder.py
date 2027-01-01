from pathlib import Path
from collections import defaultdict
from bisect import bisect_left,bisect_right
import gzip,csv,sys,re,io
import nested
if not __debug__:raise RuntimeError("enable assertions")
D=Path(sys.argv[1])
nested.birth={}
with gzip.open(D/'firstfour.csv.gz','rt') as src:L=nested.demands(src)
dates=[];H=[];R=defaultdict(list)
with gzip.open(D/'heights.csv.gz','rt') as src:
 next(src);t=h=0
 for l in src:
    a,b,r=map(int,l.split(','));t+=a;h+=b
    assert min(a,b,r)>0
    dates.append(t);H.append(h);R[r].append(h)
last=list(map(int,re.search(r'last\[\]=\{([^}]*)\}',Path(__file__).with_name('walk.cpp').read_text()).group(1).split(',')))
def safe(r):
 return H[bisect_right(dates,last[r+3])-1] if r+3<len(last) else H[-1]
def fees(r,C):
 return bisect_left(R[r],min(safe(r),C))

from fractions import Fraction
from functools import cache
out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
cut=len(last)-3
print('floor',cut,'last recorded',H[-1],dates[-1])
@cache
def old(k,C):
 return sum(bisect_left(V,C) for i,V in R.items() if i>=k)
O={}
for a,t,r,x,y,A,C,fx,fy in L:
 O.setdefault(r+1,(t,C))
assert list(O)==list(range(2,max(O)+1))
with (out/'first-open.csv').open('w') as f:
 print('shell,move,trip',file=f)
 for s,(t,C) in O.items():print(s,t,C,sep=',',file=f)
for q in range(1,6):
 print('gap',q,'min opening ratio',min((float(C/O[s-q][1]),s,C,O[s-q][1]) for s,(t,C) in O.items() if s-q in O))
 rows=[]
 for s,(t,C) in O.items():
    for k in range(1,s-q):
        if k<cut and C>safe(k):continue
        near,far=old(k,C),old(k+q,C)
        rows.append((s,t,C,k,near,far,near+1-2*(far+1),near-2*(far+1)))
 for minimum in (1,cut):
    U=[r for r in rows if r[3]>=minimum]
    print('from',minimum,'N',len(U),'min ratio',min((Fraction(a+1,b+1),s,k) for s,t,C,k,a,b,*_ in U),'defects',sum(r[-2]<0 for r in U),'worst',min((r[-2],r[0],r[3]) for r in U))
    if minimum==cut:assert len(U)==sum(max(0,s-q-minimum) for s in O)
 with (out/f'ladder-{q}.csv').open('w') as f:
    print('shell,move,trip,k,near,far,margin,strict',file=f)
    for r in rows:print(*r,sep=',',file=f)
