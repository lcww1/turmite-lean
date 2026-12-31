"""Two literal mirror redraws coupled by turn-sorted, integer ranks.
Python 3.9+, independent of Lean. Sparse grid. No field-size cutoff.
Counts moves made from home poses. A completed lap ends on landing at home.
"""
import json
from random import Random

MOVES=((0,1),(1,0),(0,-1),(-1,0))
CELLS=((0,0),(1,0),(1,-1),(0,-1))
WORDS=('RRRRLLLLLL','RRLLRRLLLL')

def require(b):
    if not b:
        raise ValueError('redraw check failed')

def make_classes(w):
    raw=[(w[:i].count('L')%2,w[:i].count('R')%2) for i in range(len(w))]
    choices=[sorted([j for j,p in enumerate(raw) if p==q],key=lambda j:w[j]!='R') for q in raw]
    return raw,choices

def pair(seed,limit):
    rng=Random(seed)
    grid=[{},{}]
    classes=[make_classes(w) for w in WORDS]
    seen={}
    distinct=set()
    x=y=d=tours=draws=twice=different=0
    heads=[0]*4
    initial=[]
    for t in range(limit):
        a=x,y
        b=x,-1-y
        distinct.add(a)
        if a==CELLS[d]:
            heads[d]+=1
        old=[g.get(a,0) for g in grid]
        require(classes[0][0][old[0]]==classes[1][0][old[1]])
        if a not in seen:
            require(y>=0 and b not in seen)
            lists=[c[1][i] for c,i in zip(classes,old)]
            require(len(lists[0])==len(lists[1]))
            rank=rng.randrange(len(lists[0]))
            draws+=1
            old=[l[rank] for l in lists]
            for g,v in zip(grid,old):
                require(g.get(a,0)==g.get(b,0))
                g[a]=g[b]=v
            seen[a]=seen[b]=0
        if seen[a]:
            require(seen[a]==1 and all(i%2==1 for i in old))
            twice+=1
        seen[a]+=1
        different+=int(old[0]!=old[1])
        turns=[w[i] for w,i in zip(WORDS,old)]
        require(turns[0]==turns[1])
        for g,i,w in zip(grid,old,WORDS):
            g[a]=(i+1)%len(w)
        d=(d+(1 if turns[0]=='R' else -1))%4
        dx,dy=MOVES[d]
        x+=dx
        y+=dy
        if (x,y,d)==(0,0,0):
            for c,h in seen.items():
                m=c[0],-1-c[1]
                require(seen[m]==h)
                require(all(g[c]==g[m] for g in grid))
            seen.clear()
            tours+=1
            if tours<=6: initial.append(t+1)
    return dict(seed=seed,moves=limit,completed=tours,first_returns=initial,
                NESW=heads,home=sum(heads),distinct_cells=len(distinct),fresh=draws,
                second_reads=twice,unequal_indices=different,last_pose=[x,y,d])

if __name__=='__main__':
    print(json.dumps([pair(s,1000000) for s in (3,4)],indent=2))
