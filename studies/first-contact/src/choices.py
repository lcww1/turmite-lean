"""Recheck the chosen obligations directly from the two published streams.
Increment counts by owner (frame position), not by winning site. No use
of the earlier analysis module to reconstruct activations or charges.
"""
from pathlib import Path
from collections import Counter,defaultdict
import sys,gzip,csv,re
from fractions import Fraction
if not __debug__:raise RuntimeError("enable assertions")
D,A=map(Path,sys.argv[1:])
def live():
 with gzip.open(D/'heights.csv.gz','rt') as f:
    h=t=0;next(f)
    for l in f:
        dt,dj,k=map(int,l.split(','));t+=dt;h+=dj
        yield h,k
def rows(file):
 with open(A/file) as src:yield from csv.DictReader(src)
peak=live();P=next(peak)
exact=Counter();F=Counter();seen=set()
decisions={(int(r['move']),int(r['k']),int(r['shift'])):r for r in rows('bridges.csv') if r['width']=='2'}
doublings={(int(r['move']),int(r['shell'])):r for r in rows('dyadic.csv') if r['p']=='1' and int(r['shell'])>=12}
event=[];margins=Counter();fail=[];Dy=[];WW=[]
with gzip.open(D/'firstfour.csv.gz','rt') as f:
 for l in f:
    t,x,y,d,c,s,h=map(int,l.split(',')[:7])
    if c!=2 or s<2:continue
    f1=(x+(d==2 or d==3),y+(d==1 or d==2));f2=(2*x+1-f1[0],2*y+1-f1[1])
    own=max((f1,f2),key=lambda p:max(map(abs,p)))
    assert max(map(abs,own))==s
    if own in seen:continue
    seen.add(own)
    C=(h+1)//2
    assert h%2
    while P and P[0]<C:
        exact[P[1]]+=1;P=next(peak,None)
    F[s]+=1
    for p in [0,1]:
        for k in range(max(s-3-p,8),s-p):
            b=k+p+1
            if s==b+2 and F[s]!=1:continue
            r=decisions.pop((t,k,p))
            demand=(F[b]+F[b+1])*(p+1)
            credit=exact[k]+exact[k+1]+(0 if F[b+2] else exact[k+2])
            assert demand==int(r['demand'])
            if r['exact']=='1':assert credit==int(r['creditLower'])
            # For censored exact peaks only use the certified lower bound
            # from strategy.py, since a missing higher visit may downgrade a trip.
            slack=int(r['marginLower'])
            WW.append((t,p,k,slack))
            if slack<0:fail.append(('bridge',p,k,t,slack))
    n=F[s]
    if s>=12 and n&(n-1)==0:
        r=doublings.pop((t,s));need=min(2*n-1,4*s)
        assert need==int(r['need'])
        if r['exact']=='1':assert exact[s-2]==int(r['creditLower'])
        slack=int(r['marginLower'])
        Dy.append((t,s,n,slack))
        if slack<0:fail.append(('hybrid',s,n,t,slack))
    for k in range(23,s-2):
        near=sum(v for j,v in exact.items() if j>=k)
        far=near-exact[k]-exact[k+1]
        band=F[k+3]+F[k+4]
        event.append((t,C,s,k,near,far,band,near-2*far,near-2*band))
        if near<2*max(far,band):fail.append(('high',k,t,near,far,band))
assert not decisions and not doublings
with open(A/'high-events.csv','w') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow('move trip shell k near far band dropMargin bandMargin'.split());w.writerows(event)
for low in (0,24000000000000):
 V=[r for r in WW if r[0]>low];U=[r for r in Dy if r[0]>low];G=[r for r in event if r[0]>low]
 if V:print('After',low,'bridge',len(V),'A,B margins',*[min(v[3] for v in V if v[1]==p) for p in (0,1)])
 if U:print('After',low,'hybrid',len(U),'min',min(v[3] for v in U))
 if G:print('After',low,'high events',len(G),'minima',min(r[-2] for r in G),min(r[-1] for r in G),'ratio',min(Fraction(r[4],r[5]) for r in G if r[5]))
print('violations',len(fail),fail[:4])
