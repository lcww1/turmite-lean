"""A reproducible search for a mismatch of successive paired exits on a uniform locked board."""
import random
D=((0,1),(1,0),(0,-1),(-1,0))
def run(seed, witness=False):
    rng=random.Random(seed)
    wheel='RRLL';board={};out=[]
    for r in range(2 if witness else 100):
        x=y=d=0;seen=set();exits=[];upper=''
        for j in range(100000):
            a=x,max(y,-1-y);b=x,-1-a[1]
            if a not in seen:
                seen.add(a);i=board.get(a,1)
                assert board.get(b,1)==i
                board[a]=board[b]=(2*(1 if witness else rng.randrange(2)) if i%2==0 else i)
            i=board[x,y]
            if y>=0:upper+=wheel[i]
            board[x,y]=(i+1)%4
            d=(d+(1 if wheel[i]=='R' else -1))%4
            dx,dy=D[d];x+=dx;y+=dy
            if y==-1 and d==2:exits.append((x,j+1))
            if (x,y,d)==(0,0,0):break
        assert (x,y,d)==(0,0,0) and len(exits)==1 and 2*exits[0][1]==j+1
        out.append((exits[0][0],upper))
        if r%2 and out[-2][0]!=out[-1][0]:return out
    if witness: return out
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    w=run(0,True)
    assert [(j,2*len(turns)) for j,turns in w]==[(1,4),(1,20)]
    print('Length counterexample, exit and upper turns',w)
    for s in range(100):
        a=run(s)
        if a:
            print(s,len(a),a);break
    else:print('No mismatch in 10,000 laps')
