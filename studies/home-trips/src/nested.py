"""Assign a single home excursion to each far face. A trip of height b
supplies a separate crossing of every ring 1..b on the way out and back."""
from bisect import bisect_left,bisect_right,insort
from collections import Counter,defaultdict,deque
from pathlib import Path
import csv,sys,gzip,io
if not __debug__:raise RuntimeError("enable assertions")
def demands(history):
 rep={}
 for l in history:
    t,x,y,d,c,r,h,*_=map(int,l.split(','))
    if r<=1:continue
    u=max(((x+i,y+j) for i in (0,1) for j in (0,1) if (x+i+y+j)%2==0),key=lambda q:max(map(abs,q)))
    assert max(map(abs,u))==r and h%2==1
    if c==0:birth[x,y]=t,(h+1)//2
    if c==2 and u not in rep:
       a,A=birth[x,y];rep[u]=(a,t,r-1,x,y,A,(h+1)//2,*u)
 return list(rep.values())
def records(history):
 p=0;H={}
 for t,h,r,q,x,y,d,c in history:
    assert p<=h and c in (2,3)
    p=h
    if h not in H or H[h][0]<r:H[h]=(r,t,q,x,y,d,c)
 return H
def solve(L,H,slack=1,cap=1,exclude=(),fixed=0):
 # Bucket by required height, then binary search a contiguous range of home numbers.
 levels={k:[j for j,(r,*_) in H.items() if r>=k and j not in exclude] for k in set(max(1,z[2]-slack) for z in L[fixed:])}
 owner=defaultdict(set);allocated={};lost=[];why=[]
 for i in range(fixed,len(L)):
    todo=deque([i]);seen={i};via={};free=0
    while todo and not free:
        j=todo.popleft()
        a,c,k,x,y,A,C,*_=L[j]
        g=levels[max(1,k-slack)]
        for ix in range(bisect_right(g,A),bisect_left(g,C)):
            h=g[ix]
            if h in via:continue
            via[h]=j
            if len(owner[h])<cap:free=h;break
            for old in sorted(owner[h]):
                if old not in seen:todo.append(old);seen.add(old)
    if not free:
        assert len(seen)>len(via)*cap
        lost.append(i);why.append((sorted(seen),sorted(via)));continue
    while free:
        j=via[free];owner[free].add(j)
        old=allocated.get(j);allocated[j]=free
        if old:owner[old].remove(j)
        free=old
 return allocated,lost,why

def read(ledger,peaks):
 global birth
 birth={}
 L=demands(ledger)
 H=records(tuple(map(int,l.split(','))) for l in peaks)
 return L,H
if __name__=='__main__':
 L,H=read(open(sys.argv[1]+'.csv'),open(sys.argv[1]+'.peaks'))
 print(len(L),'representatives',len(H),'excursions',max(H))
 for p,q in [(0,1),(0,2),(1,1),(2,1)]:
    X,V,W=solve(L,H,p,q)
    print(p,q,'lost',len(V),'first',L[V[0]] if V else None,'first witness',[(len(a),len(b)) for a,b in W[:3]],'events',Counter(L[i][2] for i in V).most_common(5))
