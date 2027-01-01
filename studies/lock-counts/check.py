"""Independent finite checks, not proofs. Python 3.9+. Assertions required."""
from collections import Counter
from fractions import Fraction
D=((0,1),(1,0),(0,-1),(-1,0))
def upper(s,w):
    x=y=d=0
    turns={}; visits=Counter(); a=b=0
    for c in w:
        assert y>=0
        t=(x,y)
        if t in s: assert c==s[t]
        elif t not in turns:
            a+=c=='R'; b+=c=='L'
        assert c==turns.setdefault(t,c)
        visits[t]+=1
        assert visits[t]<=1+(t not in s)
        d=(d+(1 if c=='R' else -1))%4
        dx,dy=D[d];x+=dx;y+=dy
    assert y==-1 and d==2
    out=s.copy()
    for t,count in visits.items():
        if count==1:
            if t in s: del out[t]
            else: out[t]=turns[t]
    return out,x,(a,b)
def step(s,w):
    z,x,(a,b)=upper(s,w)
    back,x2,(e,f)=upper(z,w)
    assert back==s and x==x2
    u,v=Counter(s.values()),Counter(z.values())
    assert (u['R']+a,u['L']+b)==(v['R']+e,v['L']+f)
    return z,x
def words(s,limit):
    def rec(x,y,d,seen,w):
        if y<0:
            yield w
        elif len(w)<limit:
            t=(x,y)
            for c in seen.get(t,s.get(t,'RL')):
                h=(d+(1 if c=='R' else -1))%4
                dx,dy=D[h]
                yield from rec(x+dx,y+dy,h,{**seen,t:c},w+c)
    yield from rec(0,0,0,{},'')
def literal(pair,word):
    board={};routes=[]
    for w in pair:
        x=y=d=0;seen=set();traj=[]
        for j in range(2*len(w)):
            t=x,max(y,-1-y);r=(x,-1-t[1])
            if t not in seen:
                seen.add(t)
                i=board.get(t,0)
                assert i==board.get(r,0) and j<len(w)
                if i%2==0:
                    i=next(k for k in range(0,len(word),2) if word[k]==w[j])
                board[t]=board[r]=i
            i=board[x,y]
            if j<len(w): assert w[j]==word[i]
            board[x,y]=(i+1)%len(word)
            traj.append((x,y,d))
            d=(d+(1 if word[i]=='R' else -1))%4
            dx,dy=D[d];x+=dx;y+=dy
            if j+1==len(w):assert y==-1
            assert ((x,y,d)==(0,0,0))==(j+1==2*len(w))
        assert len(set(traj))==len(traj)
        assert all(board[t]==board[r] for t in seen for r in [(t[0],-1-t[1])])
        routes.append(traj)
    return {(a,b):word[i] for (a,b),i in board.items() if b>=0 and i%2}, routes

def run():
    if not __debug__: raise RuntimeError()
    sets={};edges=0
    for w in words({},16):
        s,_=step({},w)
        sets[tuple(sorted(s.items()))]=s;edges+=1
    print('Free paths through 16 upper moves',edges,'distinct targets',len(sets))
    for s in sets.values():
        for w in words(s,16):
            step(s,w);edges+=1
    print('Total reversible paths and symbolic weight identities checked',edges)
    for n in range(129):
        # east, north, east, south repeated n times
        common=('RLRR'+'LLRR'*(n-1)+'L') if n else 'R'
        a=common+'LRRRL';b=common+'R'
        z,x=step({},a);t,x2=step(z,b)
        assert x==x2==2*n+1
        assert t=={(i,j):'R' for i in (x,x+1) for j in (0,1)}
        for wheel in ('RRLL','RRLLLL','RRRRLL'):
            actual,tracks=literal([a,b,b,a],wheel)
            assert actual=={} and tracks[:2]==tracks[2:][::-1]
            assert literal([a,b],wheel)[0]==t
    print('Translated four-lock family and exact reversal passed for n=0..128 on three wheels')
if __name__=='__main__':run()
