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

from collections import Counter
out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
F=[Counter() for _ in range(3)];seen=[set() for _ in range(3)]
thirds=[];rows=[];P={};Q={};details=[]
with gzip.open(D/'firstfour.csv.gz','rt') as f:
 for row in csv.reader(f):
    t,x,y,d,c,s,b=map(int,row[:7])
    if s<3 or c>=3:continue
    assert (x+y)%2==d%2 and b%2
    C=(b+1)//2
    face=x+int(d in (2,3)),y+int(d in (1,2))
    other=2*x+1-face[0],2*y+1-face[1]
    assert sorted(max(map(abs,p)) for p in (face,other))==[s-1,s]
    owner=max((face,other),key=lambda p:max(map(abs,p)))
    if owner in seen[c]:continue
    if c>0:assert owner in seen[c-1]
    seen[c].add(owner)
    F[c][s]+=1
    if s>=4:
        thirds.append((c+1,t,s,x,y,C,F[c][s],fees(s-3,C),fees(s-3,C)-F[c][s],int(C<=safe(s-3))))
    f,g,h=fees(s-1,C),fees(s-2,C),fees(s,C)
    n=F[c][s];later=F[2][s+1]>0
    assert C<=safe(s-2) or min(f,g)>4*s
    rows.append((c+1,t,s,x,y,C,n,f,g,h,int(later),f+(0 if later else h)-n,g+(0 if later else f)-2*n,f-n,g-2*n,g-n,2*f-n,int(C<=safe(s-2))))
    if c<2:P[c,owner]=(t,C)
    else:
        a,A=P[0,owner];e,E=P[1,owner]
        details.append((t,s,x,y,C,a,A,e,E,t-e,C-E, int(owner==face)))
with (out/'reserves.csv').open('w') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow('read move shell x y trip cumulative f g h later A B singleA singleB lag2 twiceF exactG'.split());w.writerows(rows)
with (out/'prepared.csv').open('w') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow('move shell x y trip first firstTrip second secondTrip wait trips outer'.split());w.writerows(details)
for read in (1,2,3):
 allrows=[r for r in rows if r[0]==read]
 print('read',read,'owners',len(allrows))
 for t0 in (0,38724000,24000000000000):
    V=[r for r in allrows if r[1]>t0 and (not t0 or r[2]>=19)]
    if not V:continue
    print('after',t0,'N',len(V),'defects/minima A B f g/2 g 2f',[(sum(a[i]<0 for a in V),min(a[i] for a in V)) for i in range(11,17)])
    if t0==38724000:print('worst',[(z[1],z[2]) for z in [min(V,key=lambda r:r[i]) for i in [11,12,15,16]]])
print('first owner trip same',sum(z[6]==z[4] for z in details),'second same',sum(z[8]==z[4] for z in details),'outer',sum(z[-1] for z in details))

with (out/'back3.csv').open('w') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow('read move shell x y trip cumulative back3 margin exact'.split());w.writerows(thirds)
for read in (1,2,3):
 U=[z for z in thirds if z[0]==read]
 print('read',read,'lag3 n',len(U),'failures',sum(z[-2]<0 for z in U),'min',min((z[-2],z[1],z[2],z[-1]) for z in U),'lag2 x 2',min((2*z[8]-z[6],z[1],z[2],z[-1]) for z in rows if z[0]==read))
