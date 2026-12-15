import sys
from pathlib import Path
def events(path,m,count):
    # Faithful import of the 4096-radix delay rows. Header direction is clockwise.
    f=open(path)
    x,y,h,t,n,b=map(int,next(f).split())
    rows={}
    for i,line in enumerate(f):
        a=0
        for v in line.split():a=(a<<60)+int(v)
        rows[y+i-b]=a
    assert n==len(rows)
    coord=[(1,1),(0,1),(0,0),(1,0)]
    origin=(x,y,h,t)
    direction=-h%4
    addresses=set()
    tally=0
    for i in range(count):
        cells=[(x+dx,y+dy) for dx,dy in coord]
        pending=[((rows.get(v,0)>>(12*u))&4095)^m for u,v in cells]
        assert max(pending)<=m+1
        delay,k=min((z,(j-direction)%4) for j,z in enumerate(pending))
        win=(direction+k)%4
        pack=[]
        for j,((u,v),old) in enumerate(zip(cells,pending)):
            after=m+1 if j==win else old-delay-int((j-direction)%4 < k)
            assert 0<=after<=m+1
            rows[v]=rows.get(v,0)^(((old^after))<<(12*u))
            assert 0<=u<8192 and -4096<=v<4096
            addr=((v+4096)<<13)+u
            addresses.add(addr)
            pack.append((addr<<32)+(old<<7)+after)
        dx,dy=coord[win]
        x+=2*dx-1
        y+=2*dy-1
        direction=(win-1)%4
        t+=4*delay+k+1
        tally+=4*delay+k+1
        yield (pack, (x,y,direction,t),win,delay,origin)
    print(m,origin,(x,y,-direction%4,t),len(addresses),tally,flush=True)

import random
def point(x,y,d,t):
    assert 0<=x<8192 and -4096<=y<4096
    return (((y+4096)*8192+x)<<2)+d
def make(src,m,count,log,file):
    length=1<<log
    assert length<=32768 and count%length==0
    words=events(src,m,count)
    stats=[]
    last=None
    rng=random.Random(61)
    with open(file+".dat","w") as f:
        for step in range(count//length):
            z=[]
            head={}
            tail={}
            for i in range(length):
                pack,nxt,win,q,orig=next(words)
                if last is None:
                    x,y,h,t=orig
                    last=(x,y,(-h)%4,t)
                if i==0:start=last
                assert q<64
                w=(point(*last)>>2)+(win<<26)+(q<<28)
                for j,rec in enumerate(pack):
                    addr=rec>>32
                    v=(rec>>7)&127
                    a=rec&127
                    assert 0<=v<=m+1<64 and a<=m+1
                    head.setdefault(addr,v)
                    if addr in tail:assert tail[addr]==v
                    tail[addr]=a
                    w+=v<<(34+j*6)
                z.append(w)
                last=nxt
            boundary=[(key<<32)+(head[key]<<8)+tail[key] for key in sorted(head)]
            stats.append(len(head))
            assert len(head)<=2*length,stats
            boundary+=[((1<<26)+i)<<32 for i in range(len(head),2*length)]
            header=[point(*start),point(*last),last[3]-start[3]]
            print(*header,*z,*boundary,file=f)
    assert next(words,0)==0
    print("footprint",min(stats),sum(stats)/len(stats),max(stats))
    Path(file+".lean").write_text(f'import Packet\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\n#packet ok {m} {log} "{file}.dat"\n#print axioms ok.case0\n')
if __name__=="__main__":
    make(sys.argv[1],*map(int,sys.argv[2:5]),sys.argv[5])
