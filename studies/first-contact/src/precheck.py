"""Check the pre-read theorem at every potential trigger. Select the
physical owner without relying on a future activation or the current trip's peak."""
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

import collections
from collections import Counter
from itertools import groupby
owners=set();F=Counter();reads=Counter()
W=[['move','home','shell','x','y','old','n','m','g','f','h','priorA','priorB','openA','openB','exact','singleAfterA','singleAfterB']]
seen=0
with gzip.open(D/'firstfour.csv.gz','rt') as f:
 for r in csv.reader(f):
    t,x,y,d,c,s,b=map(int,r[:7])
    if s<2:continue
    assert (x+y)%2==d%2 and c==reads[x,y]
    reads[x,y]+=1
    if c!=2:continue
    face=x+int(d in (2,3)),y+int(d in (1,2))
    other=2*x+1-face[0],2*y+1-face[1]
    norm=lambda a:max(map(abs,a))
    assert sorted(map(norm,[face,other]))==[s-1,s]
    owner=face if norm(face)==s else other
    if owner in owners:continue
    assert b%2
    C=(b+1)//2
    if t>38724000 and s>=19:
        n=F[s];m=F[s+1]
        g,f,h=(fees(i,C) for i in (s-2,s-1,s))
        ca=f+(0 if m else h)-n
        cb=g+(0 if m else f)-2*n
        oa=ob=''
        if n==0 and s>=20:
            oa=g-F[s-1];ob=fees(s-3,C)-2*F[s-1]
            seen+=1
        exact=all(C<=safe(i) for i in range(s-(3 if oa!='' else 2),s+1))
        W.append([t,C,s,x,y,c,n,m,g,f,h,ca,cb,oa,ob,int(exact),f-n-1,g-2*(n+1)])
    F[s]+=1;owners.add(owner)
assert len(W)-1==sum(t>38724000 and r>=18 for a,t,r,*_ in L)
out=io.StringIO()
csv.writer(out,lineterminator='\n').writerows(W)
file=D/'precheck.csv'
if '--write' in sys.argv:file.write_text(out.getvalue())
else:assert file.read_text()==out.getvalue()
print('Pre-read decisions',len(W)-1,'openings',seen,'exact trip inputs',sum(r[15] for r in W[1:]))
for c in [11,12,13,14]:
    a=min((r[c],r[0],r[2],r[15]) for r in W[1:] if r[c]!='')
    print(W[0][c],a)
for row in W[1:]:
 if min(row[16:])<0:print('Temporary shortage',row)
bad=[r for r in W[1:] if r[11]<1 or r[12]<2 or r[13]!='' and min(r[13:15])<0]
print('Unresolved checks',len(bad),bad[:3])
assert not bad
