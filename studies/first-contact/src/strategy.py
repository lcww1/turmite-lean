"""Gemini strategy checks on saved LLRRL trajectories.
d = k-1. Exact peak at k. F(k+p) starts on shell s=k+p+1.
When the peak recording floor is above k, use only certified earlier fees.
For cumulative thinning, stop before censorship, never infer a ratio
between incomplete lower bounds. Report every domain restriction.
"""
from pathlib import Path
from collections import defaultdict,Counter
from bisect import bisect_left,bisect_right
from fractions import Fraction
from heapq import merge
import gzip,csv,sys,re
import nested
if not __debug__:raise RuntimeError('enable assertions')
D=Path(sys.argv[1]);dest=Path(sys.argv[2]);dest.mkdir(exist_ok=True)
nested.birth={}
with gzip.open(D/'firstfour.csv.gz','rt') as src:L=nested.demands(src)
cross={}
with gzip.open(D/'firstfour.csv.gz','rt') as src:
 for row in src:
    u=list(map(int,row.split(',')))
    if u[4]==2 and u[5]>=2:cross[u[0]]=u[6:]
with gzip.open(D/'sites.csv.gz','rt') as src:
 next(src);H0=T=0
 for l in src:
    x,y,n=map(int,l.split(','));T+=n
    if max(-x,x+1,-y,y+1)==1:H0+=2*(n//5)+min(2,max(0,n%5-2))
end=(H0+1)//2
last=list(map(int,re.search(r'last\[\]=\{([^}]*)\}',Path(__file__).with_name('walk.cpp').read_text()).group(1).split(',')))
assert len(last)==26
R=defaultdict(list)
with gzip.open(D/'heights.csv.gz','rt') as src:
 next(src);t=h=0;lim=[0]*len(last);p=0
 for l in src:
    a,b,r=map(int,l.split(','))
    assert a>0 and b>0 and r>0
    while p<len(last) and last[p]<t+a:lim[p]=h;p+=1
    t+=a;h+=b;R[r].append(h)
assert t<=T and h<=end and p==len(last)
def safe(k):return lim[k+3] if k+3<len(lim) else end
def fee(k,C):return bisect_left(R[k],min(C,safe(k)))
def near(k,C):return sum(bisect_left(V,min(C,safe(k))) for r,V in R.items() if r>=k)
def table(stem,head,rows):
 with (dest/(stem+'.csv')).open('w') as src:
    w=csv.writer(src,lineterminator='\n');w.writerow(head.split());w.writerows(rows)
W=[];Y=[];B=[];X=[];opened={};F=Counter()
for a,t,r,x,y,A,C,fx,fy in L:
 s=r+1;F[s]+=1;first=F[s]==1
 opened.setdefault(s,(t,C))
 for w in range(1,5):
    for start in range(max(9,s-w),s+1):
        # A at k=start-1 and B at k=start-2. Also test B on shell 10+.
        if s==start+w and not first:continue
        n=sum(F[i] for i in range(start,start+w))
        bridge=int(not F[start+w])
        for shift in range(2):
            k=start-1-shift
            if k<8:continue
            due=n*(1+shift)
            credit=sum(fee(i,C) for i in range(k,k+w+bridge))
            W.append((w,shift,k,t,C,s,start,n,bridge,credit,due,credit-due,int(C<=safe(k))))
 for p in range(5):
    k=s-1-p
    if k<1:continue
    n=F[s]
    if n&(n-1)==0:
        bound=min(2*n-1,4*s)
        credit=fee(k,C)
        Y.append((p,s,k,t,C,n,bound,credit,credit-bound,int(C<=safe(k))))
    if p<2:continue
    for q in (2,3):
        for k0 in range(max(1,k-q+1),k+1):
            band=sum(F[i] for i in range(k0+p+1,k0+p+q+1))
            m=sum(bisect_left(V,C) for j,V in R.items() if j>=k0)
            B.append((p,q,t,C,k0,s,band,m,m-2*band,int(C<=safe(k0))))
 for k in (27,28):
    if s>k and C<=safe(k):
        e=(cross[t][k-1]+1)//2
        m=near(k,C)
        X.append((t,s,k,C,e,m))
table('bridges','width shift k move trip shell start count emptyOuter creditLower demand marginLower exact',W)
table('dyadic','p shell k move trip occupancy need creditLower marginLower exact',Y)
table('band','p q move trip k shell band Mlower marginLower exact',B)
table('multiplicity','move shell k trip excursions M',X)
print('T',T,'home',end,'owners',len(L),'max shell',max(F))
def summary(key,Z):
 if not Z:return
 exact=[u for u in Z if u[-1]]
 print(key,'n',len(Z),'fail',sum(u[-2]<0 for u in exact),'unknown',sum(u[-2]<0 and not u[-1] for u in Z),'min',min(u[-2] for u in Z),'e.g.',min(Z,key=lambda u:u[-2])[:-2])
for w in (1,2,3,4):
 for p in range(2):
    summary(('bridge',w,p),[u for u in W if u[0:2]==(w,p)])
    summary(('late',w,p),[u for u in W if u[0:2]==(w,p) and u[3]>38724000 and u[6]>=19])
for p in range(5):
 summary(('dyadic',p),[u for u in Y if u[0]==p])
for p in (2,3,4):
 for q in (2,3):summary(('band',p,q),[u for u in B if u[:2]==(p,q)])
for k in (27,28):
 V=[(Fraction(u[-2],u[-1]),u[0]) for u in X if u[2]==k and u[-1]]
 if V:print('excursions at activation',k,len(V),'last',V[-1],'max',max(V))
# The first time with positive demand is the opening at k+p+1.
# Before a new high trip becomes eligible the difference near-2*far
# cannot decrease. Include activation and all subsequent high increments.
Z=[]
for k in range(1,max(F)-2):
 cap=safe(k)
 offsets={p:opened[k+p+1][1] for p in (2,3,4) if k+p+1 in opened and opened[k+p+1][1]<=cap}
 if not offsets:continue
 for q in (2,3):
    bins={}
    for p,C in offsets.items():
        near0,far0=near(k,C),near(k+q,C)
        bins[p]=[1,int(near0<2*far0),near0-2*far0,C,near0,far0,near0 if far0 else 0,far0]
    ordered=sorted(offsets.items(),key=lambda x:x[1]);ii=0;seen=[]
    u=0
    for j in merge(*(V for r,V in R.items() if r>=k+q)):
        if j>=cap:break
        u+=1
        while ii<len(ordered) and ordered[ii][1]<=j:seen.append(ordered[ii][0]);ii+=1
        if not seen:continue
        m=u+sum(bisect_right(R[r],j) for r in range(k,k+q))
        margin=m-2*u
        for p in seen:
            v=bins[p]
            v[0]+=1;v[1]+=int(margin<0)
            if margin<v[2]:v[2:6]=[margin,j+1,m,u]
            if not v[-1] or m*v[-1]<v[-2]*u:v[-2:]=[m,u]
    for p in bins:
        Z.append((p,q,k,offsets[p],cap,int(k>=23),*bins[p]))
table('thinning','p q k firstEligibleCut lastCut full checks fail margin cut near far minNumer minDenom',Z)
for p in (2,3,4):
 for q in (2,3):
    U=[u for u in Z if u[:2]==(p,q)]
    print('thinning',p,q,'cuts',len(U),'complete',sum(u[5] for u in U),'checks',sum(u[6] for u in U),'fail',sum(u[7] for u in U),'min',min(u[8] for u in U),'ratio',min((Fraction(u[-2],u[-1]),u[2]) for u in U if u[-1]))
