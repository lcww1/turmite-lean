"""Enumerate finite marked-side patterns in a box with no top or lateral leaks.
Local states are empty, all four sides, or an adjacent pair. No claim of reachability.
"""
from collections import Counter
from itertools import product
if not __debug__:raise RuntimeError()
def inspect(w,h,limit=4):
    ox=w//2
    counts=Counter()
    # Bits W=1, E=2, S=4, N=8.
    shapes=(0,5,6,9,10,15)
    def scan(j,x,bottom,top,west,cost,cells,odd):
        if j==h:
            if bottom:return
            counts[odd,cost]+=1
            if not odd:
                if cost==0:assert not cells
                else:
                    xs=[p[0] for p in cells];ys=[p[1] for p in cells]
                    assert cost==len(cells)==4 and max(xs)-min(xs)==max(ys)-min(ys)==1
            else:
                assert cost in [2,4] and all(abs(x-ox)<cost and y<cost for x,y in cells)
            return
        if x==w:
            if not west:scan(j+1,0,top,0,0,cost,cells,odd)
            return
        for t in shapes:
            if (t&1)!=west or ((t>>2)&1)!=((bottom>>x)&1):continue
            nxt=cost+(t not in [0,15])
            if nxt>limit:continue
            scan(j,x+1,bottom,top|(((t>>3)&1)<<x),(t>>1)&1,nxt,cells+[(x,j)] if t else cells,odd)
    scan(0,0,0,0,0,0,[],False)
    for x in range(w):
        if (x-ox)%2:scan(0,0,(1<<ox)|(1<<x),0,0,0,[],True)
    assert counts[False,4]==(w-1)*(h-1)
    print(w,h,sorted(counts.items()))
for w,h in [(7,4),(11,7),(17,9)]:inspect(w,h)
