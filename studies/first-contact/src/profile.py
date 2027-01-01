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
from fractions import Fraction
out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
def table(title,head,data):
 with (out/(title+'.csv')).open('w') as f:
    w=csv.writer(f,lineterminator='\n');w.writerow(head.split());w.writerows(data)
log=defaultdict(list)
with gzip.open(D/'firstfour.csv.gz','rt') as f:
 for row in csv.reader(f):
    t,x,y,d,c,r,h=map(int,row[:7])
    if r<2:continue
    q=max(abs(x+int(d in (2,3))),abs(y+int(d in (1,2))))
    assert c==len(log[x,y]) and r-1<=q<=r
    log[x,y].append((t,(h+1)//2,d,q))
F=Counter();per=Counter();peaks={h:k for k,V in R.items() for h in V}
dec=[];early=[];pertrip=Counter();thin=[]
for a,t,r,x,y,A,C,fx,fy in L:
 s=r+1;F[s]+=1;per[C]+=1;pertrip[C,s]+=1
 (a1,h1,d1,q1),(a2,h2,d2,q2),(a3,h3,d3,q3)=log[x,y][:3]
 assert (a1,a3,h1,h3)==(a,t,A,C)
 def at(h):
    if h>=C:return -1
    if h>=safe(s-1):return -2
    return peaks[h]
 v,w=at(h1),at(h2)
 if min(v,w)>=0:assert min(v,w)>=s-1
 f,g,h=fees(s-1,C),fees(s-2,C) if s>=3 else 0,fees(s,C)
 was=F[s+1]==0
 early.append((s,t,x,y,C,a1,h1,d1,q1,v,a2,h2,d2,q2,w,d3,q3,int(was),F[s],f,g,h))
 for p in range(min(s-1,6)):
    k=s-1-p
    m=fees(k,C)
    dec.append((t,C,s,k,p,F[s],m,m-F[s],int(C<=safe(k)),int(was)))
    if C<=safe(k) and p>0:
        near=sum(bisect_left(Q,C) for j,Q in R.items() if j>=k)
        far=sum(bisect_left(Q,C) for j,Q in R.items() if j>=s-1)
        tot=sum(b for i,b in F.items() if i>=s)
        thin.append((p,t,s,k,C,tot,near,far+1))
table('charges','move trip shell peak p active supplyLower marginLower exact frontier',dec)
table('precursors','shell move x y trip first trip1 d1 face1 peak1 second trip2 d2 face2 peak2 d3 face3 frontier n f g h',early)
table('ratios','p move shell peak trip demand earlierNear earlierFarPlusOne',thin)
table('bursts','trip shell active',[(t,s,n) for (t,s),n in pertrip.items()])
print('events',len(L),'multi',len(per),'max trip',per.most_common(4),'max single shell',pertrip.most_common(3))
for p in range(6):
 U=[a for a in dec if a[4]==p]
 print('p',p,'N',len(U),'fail',sum(a[7]<0 and a[8] for a in U),'inconclusive',sum(a[7]<0 and not a[8] for a in U),'min exact',min((a[7],a[0],a[2]) for a in U if a[8]),'late min',min((a[7],a[0],a[2]) for a in U if a[0]>38724000 and a[8]))
 if p:
    S=[a for a in thin if a[0]==p]
    print('ratios on own activation',max((Fraction(a[5],a[7]),a[1]) for a in S),min((Fraction(a[6],a[7]),a[1]) for a in S))
for t0 in [0,38724000,24000000000000]:
 Y=[u for u in early if u[1]>t0]
 print('after',t0,'N',len(Y),'first+second face delta',Counter((u[0]-u[8],u[0]-u[13]) for u in Y),'distinct old trips paying f',Counter(len({u[6+i] for i in (0,5) if u[9+i]==u[0]-1}) for u in Y),'unknown',sum(-2 in (u[9],u[14]) for u in Y))
for u in early:
 if u[1] in (8550909263,8550909267):print(u)
