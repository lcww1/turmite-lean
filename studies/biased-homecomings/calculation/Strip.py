"""Exact box sweep for an R exterior. Uses integer weights, no strip extrapolation.
Run python3 Strip.py. Replace widths and heights below by larger even integers
for slower tests. Each box is [-w/2,w/2) x [0,h), w divisible by four.
Reflecting gives the OTHER box (-w/2,w/2] with an L exterior.
"""
from collections import defaultdict
from fractions import Fraction as F
import sys
def join(t,i,j):
    # Nonnegative stubs point to mates. Negative ones lead to a terminal
    # (-1 left of home, -2 right, -3 home). Last entry saves the outcome.
    a,b=t[i],t[j]
    if a==j:
        assert b==i
        return 2
    if a>=0: t[a]=b
    if b>=0: t[b]=a
    if min(a,b)==-3 and max(a,b)<0:
        assert t[-1]==0
        t[-1]=-max(a,b)
    return 1
def swap(t,i,j):
    a,b=t[i],t[j]
    if a==j: return
    if a>=0:t[a]=j
    if b>=0:t[b]=i
    t[i],t[j]=b,a
def plus(w,h,p):
    assert not w%4 and not h%2
    R,L=p.numerator,p.denominator-p.numerator
    # R outside pairs adjacent stubs about odd corners on each of three sides.
    states={tuple([i^1 for i in range(h)]+[-4,-4,0]):1}
    for x in range(-w//2,w//2):
        states={s[:h]+(-1 if x<0 else -2 if x>0 else -3,)+s[h+1:]:v for s,v in states.items()}
        for y in range(h):
            weights=defaultdict(int)
            cross,cup=(L,R) if (x+y)%2 else (R,L)
            for s,v in states.items():
                t=list(s)
                swap(t,y,h)
                weights[tuple(t)]+=cross*v
                t=list(s)
                mult=join(t,y,h)
                t[y],t[h]=h,y
                weights[tuple(t)]+=cup*v*mult
            states=weights
        weights=defaultdict(int)
        for s,v in states.items():
            t=list(s)
            if x%2:
                v*=join(t,h,h+1)
                t[h]=t[h+1]=-4
            else:
                swap(t,h,h+1)
            weights[tuple(t)]+=v
        states=weights
    total=[0]*3
    for s,v in states.items():
        t=list(s)
        for y in range(0,h,2):
            v*=join(t,y,y+1)
        total[t[-1]]+=v
    assert not total[0]
    return F(total[2]-total[1],sum(total))
def bound(w,h,p):
    d=2*p-1
    lo,hi=-plus(w,h,1-p),plus(w,h,p)
    assert hi>=max(d,lo)
    return d/(4*hi),d/(4*max(d,lo))
if __name__=='__main__':
    for a in sys.argv[1:] or ['2/3','3/5','3/4']:
        p=F(a)
        prev=(0,1)
        for w,h in [(8,4),(16,6),(32,8),(48,10)]:
            lower,upper=bound(w,h,p)
            assert prev[0]<=lower<=upper<=prev[1]
            prev=lower,upper
            print(a,w,h,float(lower),float(upper),flush=True)
