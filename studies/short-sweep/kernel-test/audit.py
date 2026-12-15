"""Independent, direct turn replay and boundary composition on all packets."""
from pathlib import Path
from collections import defaultdict
import sys

def replay(src,m,label,log,expected):
    k=1<<log
    f=open(src)
    bx,by,h,t,rows,b=map(int,next(f).split())
    dx=(0,1,0,-1)
    dy=(1,0,-1,0)
    x,y=bx+(h<2),by+(h in (0,3))
    def key(x,y):
        assert 0<=x<8192 and -4096<=y<4096
        return ((y+4096)<<13)+x
    def pose(x,y,h):
        return key(x-(h<2),y-(h in (0,3)))*4+(-h%4)
    state=defaultdict(int)
    for i,line in enumerate(f):
        for j,part in enumerate(reversed(list(map(int,line.split())))):
            for p in range(5):
                v=(part>>(12*p))&4095
                if v:
                    z=v^m
                    assert z<=m+1
                    state[key(5*j+p,by+i-b)]=(m-z)%(m+2)
    assert i+1==rows
    t0=t
    n=0
    def ahead(i):
        return (m-state[i])%(m+2)
    for it,line in enumerate(open(label+'.dat')):
        a,end,duration,*sp=map(int,line.split())
        assert a==pose(x,y,h)
        assert len(sp)==k*3
        cuts={}
        for v in sp[k:]:
            addr=v>>32
            if addr>=1<<26:
                assert (v&65535)==0
                continue
            assert addr not in cuts
            cuts[addr]=v&255
            assert ahead(addr)==(v>>8)&255
        block=t
        for tape in sp[:k]:
            base=pose(x,y,h)>>2
            assert base==tape%(1<<26)
            for j,s in enumerate((8193,8192,0,1)):
                assert ahead(base+s)==(tape>>(34+6*j))&63
            p=t
            while True:
                idx=key(x,y)
                assert idx in cuts
                c=state[idx]
                right=(c==m)
                state[idx]=(c+1)%(m+2)
                if right:
                    assert (t-p)//4==(tape>>28)&63
                    assert (-h)%4==(tape>>26)&3
                h=(h+(1 if right else 3))%4
                x+=dx[h]
                y+=dy[h]
                t+=1
                if right:break
            n+=1
        assert duration==t-block and end==pose(x,y,h)
        for idx,v in cuts.items():
            assert ahead(idx)==v
    print(label,it+1,"packets,",n,"right turns,",t-t0,"physical moves.",t,x,y,h)
    assert (t,x,y,h)==expected
    if m==11:
        while state[key(x,y)]!=m:
            i=key(x,y)
            state[i]=(state[i]+1)%(m+2)
            h=(h+3)%4
            x+=dx[h]
            y+=dy[h]
            t+=1
        q=(t,x-2048,y,h,sum(v!=0 for v in state.values()))
        assert q==(250768,34,-58,0,3119),q
        print('Finish before right 17921',q)

if __name__=='__main__':
    replay('blank',11,'First',9,(250740,2082,-58,0))
    replay(sys.argv[1],47,'Small',9,(343756959,113,-47,1))
    replay(sys.argv[2],6,'Wide',10,(5731784895,1019,891,1))
