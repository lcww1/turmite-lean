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
# Evaluate at every shell birth and every first opening. The conservative
# counts stop at the last home known safe for each individual peak height.
# An exact comparison is required to report a failed or exceptional case.
acts=defaultdict(int);rises=[];first=[];windows=[];high=1
for a,t,r,x,y,A,C,fx,fy in L:
 s=r+1; acts[s]+=1
 if acts[s]==1:
    assert s==high+1
    high=s
    if s>=6:
        J=[fees(s-j,C) for j in range(1,6)]
        E=[int(safe(s-j)>=C) for j in range(1,6)]
        first.append([s,t,C,4*s,*J,*E,J[3]-4*s,J[4]-4*s])
 if s>=19:
    assert t>12405772
    n=acts[s];m=acts[s+1]
    g,f,h=[fees(q,C) for q in (s-2,s-1,s)]
    one=min(f-n,g-2*n)
    bridge=min(f+h-n,g+f-2*n)
    if one<0:assert C<=min(safe(q) for q in (s-2,s-1,s)),('unsafe',s,t)
    rises.append([s,t,C,n,m,g,f,h,one,bridge,int(one>=0 or (not m and bridge>=0))])
 if s>=20 and acts[s]==1:
    n=acts[s-1]
    g,f=fees(s-3,C),fees(s-2,C)
    windows.append([s,t,C,n,g,f,f-n,g-2*n,int(C<=min(safe(s-3),safe(s-2)))])
def save(name,head,L):
 buf=io.StringIO()
 csv.writer(buf,lineterminator='\n').writerows([head.split(),*L])
 path=D/(name+'.csv')
 if '--write' in sys.argv:path.write_text(buf.getvalue())
 else:assert path.read_text()==buf.getvalue()
save('arrivals','shell move home capacity back1 back2 back3 back4 back5 exact1 exact2 exact3 exact4 exact5 margin4 margin5',first)
save('rises','shell move home n outer g f h single bridge pass',rises)
save('opening','opened move home previousFaces g f marginA marginB exact',windows)
for i in [4,5]:
 q=i-6
 failed=[(r[0],r[3+i],r[3]) for r in first if r[q]<0 and r[i+8]]
 unknown=[r[0] for r in first if r[q]<0 and not r[i+8]]
 print('lag',i,'tested',len(first),'failed',failed,'unknown',unknown,'min',min((r[q],r[0]) for r in first))
print('shell range',high,'activations',len(rises),'new from 12T',sum(r[1]>12000000000000 for r in rises),'short',[(r[1],r[8],r[9]) for r in rises if r[8]<0])
print('new shell tests',len(windows),'all exact',all(r[-1] for r in windows),'closest A,B',*[min((r[c],r[0]) for r in windows) for c in (6,7)])
print('shortfalls at opening',[r for r in windows if min(r[6:8])<0],'rise failures',[r for r in rises if not r[-1]])
