#!/usr/bin/env python3
"""Independent direct walks, two ways to recover lap counts, and extrapolation tests.
Python 3.9+, standard library. Finite checks, not a proof. Coordinates have y increasing north.
"""
from collections import Counter
from itertools import product
import json

POSES = {(0,0,0):'N',(1,0,1):'E',(1,-1,2):'S',(0,-1,3):'W'}
CORNERS = tuple(key[:2] for key in POSES)
MOVE=((0,1),(1,0),(0,-1),(-1,0))

def walk(word,k,limit,e):
    rule=''.join(c*k for c in word)
    n=len(rule)
    board={}
    a=b=d=0
    out=Counter()
    laps=Counter()
    start=None
    last=0
    for t in range(limit+1):
        pose=(a,b,d)
        if pose==(0,0,0):
            last=t
            if k==1:
                i,j=((board.get(pos,0)+e)%n for pos in CORNERS[:2])
                if start is not None:
                    # Counts taken by direct visitation, even when n=2.
                    laps[start+(x,y)] += 1
                start=(i,j)
                x=y=0
        if t==limit:
            break
        if pose in POSES:
            row=tuple((board.get(p,0)+e*k)%n for p in CORNERS)
            out[(POSES[pose],)+row]+=1
        if k==1:
            x+=int((a,b)==(0,0))
            y+=int((a,b)==(1,0))
        c=board.get((a,b),0)
        board[(a,b)]=(c+1)%n
        d=(d+(1 if rule[c]=='R' else -1))%4
        da,db=MOVE[d]
        a+=da
        b+=db
    return last,laps,out

def decode(w,obs,north_only):
    n=len(w)
    H=Counter()
    origins=Counter()
    for (h,a,b,c,d),count in obs.items():
        if h=='N':
            assert a==d and b==c
            if a%2==0 and b%2==0:
                if a%4==0 and b%4==0:
                    origins[(a//2,b//2)]+=count
                continue
            x=1 if a%2 else 2
            y=1 if b%2 else (2 if w[a//2]=='R' else 0)
            H[((a-x)//2,(b-y)//2,x,y)]+=count
        elif h=='S' and not north_only:
            if (a-d)%(2*n)==(b-c)%(2*n)==2 and d%4==c%4==0:
                H[(d//2,c//2,2,2)]+=count
    if north_only:
        for (i,j),tot in origins.items():
            rem=tot-sum(H[(i,j,x,y)] for x,y in ((1,0),(1,1),(1,2),(2,1)))
            assert rem>=0
            if rem: H[(i,j,2,2)]=rem
    return H

def expand(w,H,k):
    mod=k*len(w)
    out=Counter()
    for (i,j,x,y),count in H.items():
        right=w[i]=='R'
        B=right or x==2
        little_b=y-int(B)
        assert little_b in (0,1)
        u,v= (1 if right else 2),int(little_b and w[j]=='R')
        S= (B and w[j]=='R') or (little_b and w[j]=='L')
        for m in range(k):
            p,q=k*i+m*x,k*j+m*y
            out['N',p,q,q,p]+=count
            if B:
                out['E',(p+u)%mod,(q+v)%mod,q,p]+=count
                out['W',(p+x)%mod,(q+y)%mod,(q+y-v)%mod,(p+x-u)%mod]+=count
            if S:
                out['S',(p+x)%mod,(q+y)%mod,q,p]+=count
    return out

def extrapolate(c,k):
    # Counts are multiplied by 4 to avoid floating point operations.
    a=c[5]-c[1]
    return 4*c[1]+(k-1)*a+int(k%2==0)*(4*(c[2]-c[1])-a)+int(k%3==0)*(4*(c[3]-c[1])-2*a)

def trial(word,limit):
    e=int(any(word[i]!=word[i+1] for i in range(0,len(word),2)))
    w=word[-1]+word[:-1] if e else word
    assert all(w[i]==w[i+1] for i in range(0,len(w),2))
    T,H,_=walk(word,1,limit,e)
    assert T>0
    _,_,twice=walk(word,2,2*T,e)
    decoded=decode(w,twice,False)
    assert H==decoded==decode(w,twice,True), (word,T,H-decoded,decoded-H)
    counts={}
    for k in range(1,13):
        t,_,actual=walk(word,k,k*T,e)
        predicted=expand(w,decoded,k)
        assert t==k*T and predicted==actual, (word,T,k)
        counts[k]=Counter((key[0],v) for key,v in actual.items())
    for h in set().union(*counts.values()):
        c={k:counts[k][h] for k in counts}
        for k in counts:
            assert extrapolate(c,k)==4*c[k], (word,T,h,c,k)
    return dict(word=word,phase=e,T=T,laps=sum(H.values()),signatures=len(H),records=[sum(c.values()) for c in counts.values()])

def main():
    words=set()
    for p in range(1,5):
        for half in product('RL',repeat=p):
            w=''.join(x*2 for x in half)
            words.update((w,w[1:]+w[:1]))
    rows=[trial(w,L) for w in sorted(words,key=lambda s:(len(s),s)) for L in (72,5000)]
    print(json.dumps(dict(words=len(words),shifted=sum(x['phase'] for x in rows)//2,
          prefixes=len(rows),compared=12*len(rows),holdout=8*len(rows),results=rows),indent=1))

if __name__=='__main__':
    main()

