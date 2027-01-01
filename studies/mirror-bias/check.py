"""Independent finite checks on the unwalled redraw. Python >= 3.10, run without -O.
Literal wheel moves, upper arc and integer bounds. Fixed seed. These are not proofs.
"""
from collections import Counter
from random import Random
from fractions import Fraction as F
import sys
if not __debug__: raise ValueError('Use assertions')
dir4=((0,1),(1,0),(0,-1),(-1,0))
def ring(c):
    x,y=c
    return max(-x,x-1,y)
# L graph corner for vertical or horizontal arrival
def node(x,y,d):
    return ((x+1,y),(x,y),(x,y+1),(x+1,y+1))[d]
def trial(a,b,K,record=None):
    rng=Random(104021+13*a+b);word='R'*(2*a)+'L'*(2*(b-a))
    known={}
    board={};pending={};vis=Counter();sg=Counter();deficit=Counter()
    total=0;fresh=0;ss=0;exitSign=0;left=0;maxrad=0;Z=0;high=0
    pairStart=[];clock=0;doubleR=0;doubleL=0;seenWest=0;single=0;forcedEdges=0
    for k in range(1,K+1):
        x=y=d=0;seen=set();up=True;arc=[];occ=Counter();h=0;prior=pending.copy();checkWest=False
        if k%2:pairStart.append(pending.get((0,0),'F'))
        if not k%2:prev=sides
        sides=set()
        while True:
            c=x,y;u=x,max(y,-1-y);v=x,-u[1]-1
            if u not in seen:
                assert up and board.get(u,0)==board.get(v,0)
                seen.add(u)
                expected=pending.get(u)
                if not expected: j=2*rng.randrange(b)
                elif expected=='R':j=2*rng.randrange(a)+1
                else:j=2*(a+rng.randrange(b-a))+1
                board[u]=board[v]=j
            i=board[c];w=word[i];turn=1 if w=='R' else -1
            board[c]=(i+1)%len(word)
            prevCorner=node(x,y,d)
            if up:
                assert y>=0 and (c,d) not in sides
                sides.add((c,d))
                if checkWest:
                    assert c==(-1,0) and d==3
                    if occ[c] or c in prior:
                        assert w=='L'
                        seenWest+=1
                    checkWest=False
                if c==(0,0) and occ[c] and k%2:
                    assert c not in prior and d==2
                    if w=='R':
                        doubleR+=1;checkWest=True
                    else:
                        doubleL+=1
                        assert (-1,0) not in prior and board[-1,0]%2 and word[board[-1,0]]=='R'
                if k==2: assert (c,d) in prev
                r=ring(c);maxrad=max(maxrad,r)
                h+=turn;arc.append((r,turn));occ[c]+=1
                if i%2:
                    assert pending.pop(c)==w
                else:
                    assert c not in pending and occ[c]==1
                    pending[c]=w;fresh+=1;ss+=turn
                vis[c]+=1;sg[c]+=turn
                deficit[c]=max(deficit[c],(2*a-b)*vis[c]-2*b*sg[c])
            d=(d+turn)%4;dx,dy=dir4[d];x+=dx;y+=dy;total+=1
            if up:
                nxt=node(x,y,d)
                if w=='R': assert nxt==prevCorner
                else:
                    assert abs(prevCorner[0]-nxt[0])==abs(prevCorner[1]-nxt[1])==1
                    edge=frozenset([prevCorner,nxt])
                    if c in prior:
                        assert edge==known[c]
                        forcedEdges+=1
                    else:known[c]=edge
                if y<0:
                    assert x%2==1 and h==(2 if x>0 else -2)
                    if k%2:mate=x
                    else:assert x==mate
                    left+=x<0;exitSign+=h//2;up=False
            if (x,y,d)==(0,0,0):break
            if total>10000000:raise RuntimeError((a,b,k,total))
        assert not up and total-clock==2*len(arc);clock=total
        assert total%4==0 and total+2*len(pending)==4*fresh
        assert 2*exitSign==2*ss-sum(1 if w=='R' else -1 for w in pending.values())
        if k%2:
            if (0,0) not in prior:
                assert prior.get((-1,0),'L')=='L' and prior.get((1,0),'R')=='R'
        if k%2 and len(arc)==2:
            if (0,0) not in prior:must=True
            else:must=False
        elif k%2:must=False
        elif must:assert (0,0) not in pending
        if k%2 and pairStart[-1]!='F': assert (0,0) not in pending
        if len(arc)==2:single+=1
        for r in range(max(i for i,_ in arc)):
            net=0
            for m,t in arc+[(0,0)]:
                if m>r:net+=t
                else:
                    assert abs(net)<=8
                    high=max(high,abs(net));net=0
        if record:record(k,total,vis,pending)
        sizes=Counter();err=Counter()
        for c,t in vis.items():
            sizes[ring(c)]+=t;err[ring(c)]+=deficit[c]
        for i in range(maxrad+1):
            v=0
            for j in range(i+1,maxrad+2):
                v+=(2*a-b)*sizes[j]-err[j]
                assert v<=16*b*(sizes[i]+sizes[j])
                Z+=1
    f=pairStart.count('F');r=pairStart.count('R');l=len(pairStart)-f-r
    print(a,b,K,total,maxrad,len(vis),len(pending),left,single,f,r,l,high,forcedEdges,Z,doubleR,doubleL,seenWest,sep=',')
if __name__=='__main__':
    print('a,b,laps,moves,outer_ring,upper_tiles,final_locks,left_exits,short,free_starts,R_starts,L_starts,max_excursion_turn,forced_L_checks,ring_tests,doubleR,doubleL,west_known')
    for a,b in [(13,25),(11,20),(3,5),(2,3),(3,4)]:
        trial(a,b,2000)
