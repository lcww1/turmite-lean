"""Integer certificate for longest active read gap. No data fitted from replay.
All times are affine in n, represented here by slope and intercept.
"""
from typing import NamedTuple
from collections import defaultdict
from pathlib import Path
import csv
from join import save
from profiles import length,top

class A(NamedTuple):
    s:int
    c:int
    def __add__(a,b):return A(a.s+b.s,a.c+b.c)
    def __sub__(a,b):return A(a.s-b.s,a.c-b.c)
    def at(a,n):return a.s*n+a.c
    def __str__(a):return f'{a.s}*n{a.c:+d}'
    def le(a,b):return a.s<=b.s and a.at(60)<=b.at(60)

tiles=defaultdict(list)
with Path('sweeper/inputs/tiles.csv').open() as f:
    for row in csv.DictReader(f):
        q,st,i,x,z,h,c=row.values()
        dest=tiles[int(q),st]
        assert int(i)==len(dest)
        dest.append(tuple(map(int,(x,z,h,c))))
for q in range(3):
    assert [len(tiles[q,st]) for st in ['start','down','bottom','up','finish']]==[top(q),20,216,4,[355,483,323][q]]
    for st in ['down','up']:
        assert all(0<=z<=2 and -2<=x<=2 for x,z,h,c in tiles[q,st])
    assert max(v[1] for st in ['start','finish'] for v in tiles[q,st])<=0
    assert min(v[1] for v in tiles[q,'bottom'])>=0

def start(q,k):
    elapsed=sum(length(q+j) for j in range(min(0,k),max(0,k)))*(1 if k>0 else -1)
    return A(24*k,elapsed-24*k*q)

def visits(q):
    """Top z<=16 or bottom z>=2n-16. No other tiles can meet these rows."""
    by=defaultdict(list)
    for k in range(-16,17):
        phase=(q+k)%3
        begin=start(q,k)
        def add(cap,stage,t,r):
            for i,(x,z,h,c) in enumerate(tiles[phase,stage]):
                row=z+r
                if (row<=16 if cap=='T' else row>=-16):
                    key=cap,x-3*k,row
                    stamp=begin+t+A(0,i)
                    if by[key]:
                        a,u=by[key][-1]
                        assert (a+A(0,1)).le(stamp)
                        assert c==(u+1)%6
                    by[key].append((stamp,c))
        t=top(phase)
        add('T','start',A(0,0),-k)
        for j in range(17):
            add('T','down',A(0,t+20*j),2*j-k)
        for j in range(17,0,-1):
            add('B','down',A(20,20*k+t-20*j),k-2*j)
        add('B','bottom',A(20,20*k+t),k)
        for j in range(1,18):
            add('B','up',A(20,20*k+t+216+4*(j-1)),k-2*j)
        for j in range(16,-1,-1):
            add('T','up',A(24,24*k+t+216-4*(j+1)),2*j-k)
        add('T','finish',A(24,24*k+t+216),-k)
    return by

def links(q):
    one=A(0,1)
    stop=start(q,1)
    for key,v in visits(q).items():
        for (a,u),(b,c) in zip(v,v[1:]):
            if c==0 or b.le(A(0,-1)) or (stop-one).le(a):continue
            assert A(0,0).le(b) and (a+one+one).le(stop)
            yield key,a+one,b+one,b-a,c

def target(q):
    end=start(q,1)
    return [[(A(0,0),end,A(72,2780))],[
        (A(0,0),A(24,764),A(72,2708)),(A(24,764),A(24,779),A(72,2684)),
        (A(24,779),A(24,882),A(48,1996)),(A(24,882),A(24,910),A(48,1836)),
        (A(24,910),A(24,946),A(48,1908)),(A(24,946),end,A(72,2924))],
        [(A(0,0),end,A(72,2852))]][q]

def check():
    out=[];witness=[]
    for q in range(3):
        v=list(links(q))
        print('phase',q,'cap links touching cycle',len(v))
        for (cap,x,z),l,r,g,c in v:
            out.append(dict(q=q,cap=cap,x=x,z=z,read=c,left=str(l),right=str(r),gap=str(g)))
        last=A(0,0)
        for lo,hi,value in target(q):
            assert lo==last and (lo+A(0,1)).le(hi)
            assert A(48,1836).le(value)
            last=hi
            # Every cap link has at most this gap or misses the entire segment.
            for key,l,r,g,c in v:
                assert g.le(value) or r.le(lo) or hi.le(l),(q,key,l,r,g,c,lo,hi,value)
            # One and the same maximal link spans the entire segment.
            key,l,r,g,c=next(lk for lk in v if lk[3]==value and lk[1].le(lo) and hi.le(lk[2]))
            cap,x,z=key
            witness.append(dict(q=q,cut_from=str(lo),cut_before=str(hi),gap=str(value),cap=cap,x=x,z=z,read=c,write=str(l-A(0,1)),reread=str(r-A(0,1))))
        assert last==start(q,1)
    save('cap-links.csv',out)
    save('gap-witnesses.csv',witness)
if __name__=='__main__':check()
