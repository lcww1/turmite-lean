#!/usr/bin/env python3
"""Three-state projection of the mirror redraw. Finite tests with exact rational ranks.
The stream is for coupling, not for estimating probabilities. Standard library only.
"""
from fractions import Fraction
from itertools import product
from random import Random
import json
MOVE=((0,1),(1,0),(0,-1),(-1,0))

def classes(w):
    r=l=0
    out=[]
    for c in w:
        out.append((r%2,l%2))
        if c=='R':r+=1
        else:l+=1
    assert r%2==l%2==0 and r*l>0
    return [[j for j in range(len(w)) if out[i]==out[j]] for i in range(len(w))]

def model(w,tape,steps,sort_by_turn):
    q=classes(w)
    if sort_by_turn:
        q=[sorted(v,key=lambda i:w[i]!='R') for v in q]
    board={}
    seen={}
    x=y=d=lap=draws=0
    trace=bytearray()
    for _ in range(steps):
        if (x,y,d)==(0,0,0):
            lap+=1
        pos=x,y
        c=board.get(pos,0)
        if seen.get(pos)!=lap:
            r=q[c]
            c=r[tape[draws]*len(r)//2**32]
            draws+=1
            mirror=x,-1-y
            seen[pos]=seen[mirror]=lap
            board[mirror]=c
        board[pos]=(c+1)%len(w)
        d=(d+(1 if w[c]=='R' else -1))%4
        trace.append(d)
        dx,dy=MOVE[d]
        x+=dx
        y+=dy
    return trace,draws,lap

def projection(p,initial,tape,steps):
    board={}
    x=y=d=lap=draws=0
    first={}
    trace=bytearray()
    for _ in range(steps):
        if (x,y,d)==(0,0,0):
            lap+=1
        point=x,y
        reflected=x,-1-y
        status=board.get(point,initial)
        if first.get(point)!=lap:
            assert y>=0
            first[point]=first[reflected]=lap
            if status=='*':
                ch='R' if tape[draws]*p.denominator < p.numerator*2**32 else 'L'
                status='*'+ch
            draws+=1
            board[reflected]=status
        turn=status[-1]
        assert turn in 'RL'
        board[point]=turn if len(status)==2 else '*'
        d=(d+(1 if turn=='R' else -1))%4
        trace.append(d)
        dx,dy=MOVE[d]
        x+=dx
        y+=dy
    return trace,draws,lap

def main():
    steps=12000
    words=set()
    for j in range(2,5):
        for v in product('LR',repeat=j):
            if len(set(v))==1: continue
            w=''.join(c*2 for c in v)
            words.update((w,w[1:]+w[:1]))
    sizes=[]
    pairs=0
    for seed in (3,4):
        rng=Random(seed)
        tape=[rng.getrandbits(32) for _ in range(steps)]
        sample={}
        for w in sorted(words):
            aligned=all(w[i]==w[i+1] for i in range(0,len(w),2))
            key=Fraction(w.count('R'),len(w)),('*' if aligned else w[0])
            if key not in sample: sample[key]=projection(*key,tape,steps)
            assert model(w,tape,steps,True)==sample[key]
            if aligned:
                short=model(w,tape,steps,False)
                for k in (2,3):
                    long=model(''.join(c*k for c in w),tape,steps,False)
                    assert short==long
                    pairs+=1
        sizes.append(len(sample))
    a,b='RLLR','RRLLLLRR'
    tape=[3*2**29]
    outcome=[model(w,tape,1,False)[0][0] for w in (a,b)]
    assert outcome==[1,3]
    print(json.dumps(dict(rules=len(words),seeds=2,steps=steps,classes_per_seed=sizes,
          projected_runs=2*len(words),ordered_dilation_pairs=pairs,
          first_turn_at_three_eighths={a:'R',b:'L'}),indent=2))
if __name__=='__main__':
    main()
