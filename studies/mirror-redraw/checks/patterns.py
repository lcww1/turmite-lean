#!/usr/bin/env python3
"""Check the 4R/6L result by direct entry lists and expanded walks.
Python 3.9+. Uses an unbounded dictionary. No inferred visit counts.
"""
import json
from collections import Counter
directions=[(0,-1),(1,0),(0,1),(-1,0)]
corner=((0,0),(1,0),(1,1),(0,1))
keys={(0,0,0):'A',(0,0,2):'a',(1,0,1):'B',(1,0,3):'b'}
tables={'RR':['AB'],'RL':['AB','ABa','ABb','ABab'],
        'LR':['A','AaB','AbaB'],'LL':['A','AaB','Ab','AaBb']}

def catalogue(w):
    out=set()
    for i,a in enumerate(w):
        for j,b in enumerate(w):
            for s in tables[a+b]:
                if 'a' in s and i%2:continue
                if 'B' in s and 'b' in s and j%2:continue
                if s=='Ab' and i%2!=j%2:continue
                out.add((i,j,s))
    return out

def visit(w,end,collect):
    g={}
    x=y=d=0
    i=j=0
    entries=''
    sig={}
    seen={}
    for t in range(end):
        pos=x,y
        if collect and (x,y,d) in keys: entries+=keys[x,y,d]
        if corner[d]==pos:
            r=(d,)+tuple(g.get(c,0) for c in corner)
            seen.setdefault(r,t)
        c=g.get(pos,0)
        g[pos]=(c+1)%len(w)
        d=(d+(1 if w[c]=='R' else -1))%4
        dx,dy=directions[d]
        x+=dx
        y+=dy
        if collect and (x,y,d)==(0,0,0):
            sig.setdefault((i,j,entries),t+1)
            i,j=g.get(corner[0],0),g.get(corner[1],0)
            assert g.get(corner[2],0)==j and g.get(corner[3],0)==i
            entries=''
    assert (x,y,d)==(0,0,0)
    return sig,seen

def verify(w,end):
    sig,seen=visit(w,end,True)
    assert set(sig)==catalogue(w) and len(sig)==193
    assert max(sig.values())==end
    rows=[]
    for k in (1,2,3):
        if k>1: _,seen=visit(''.join(c*k for c in w),k*end,False)
        counts=Counter(key[0] for key in seen)
        assert len(seen)==475*k-144-6*(k%2==0)-36*(k%3==0)
        rows.append(dict(k=k,count=len(seen),last_new=max(seen.values()),
                         NESW=[counts[d] for d in range(4)]))
    return dict(rule=w,complete_return=end,signatures=len(sig),
                last_signature=max(sig,key=sig.get),direct=rows)

if __name__=='__main__':
    print(json.dumps([verify('RRRRLLLLLL',1909260),verify('RRLLRRLLLL',2930896)],indent=2))
