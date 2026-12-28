"""Short physical LLRRL traces. --seeds DIR imports aligned first-segment starts."""
import csv,gzip,sys,struct,io
from collections import Counter,defaultdict
from pathlib import Path
assert __debug__
ev=Path(__file__).resolve().parents[1]/'evidence'
def save(p,b):
 if '--write' in sys.argv:p.write_bytes(b)
 assert p.read_bytes()==b
def table(p,rows):
 dst=io.StringIO();csv.writer(dst,lineterminator='\n').writerows(rows)
 save(p,dst.getvalue().encode())
def state(name,lo):
 if not lo:return 0,0,0,bytearray(96**2)
 s=struct.Struct('<iiii9216s')
 p=ev/(name+'.bin')
 if '--seeds' in sys.argv:
    with (Path(sys.argv[sys.argv.index('--seeds')+1])/'head.seeds').open('rb') as f:
        f.seek(lo//2**24*s.size)
        x,y,d,pad,b=s.unpack(f.read(s.size));assert not pad
    b=bytearray(b)
    for _ in range(lo%2**24):
        j=96*(y+48)+x+48;c=b[j];b[j]=(c+1)%5
        d=(d+(1 if c==2 or c==3 else -1))&3
        x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
    save(p,s.pack(x,y,d,0,b))
 x,y,d,pad,b=s.unpack(p.read_bytes())
 assert not pad and max(b)<5 and (sum(b)-lo)%5==0
 return x,y,d,bytearray(b)
def ring(x,y):return max(-x,x+1,-y,y+1)
def site(x,y):return (y+48)*96+x+48
def run(name,lo,hi,ledger):
 x,y,d,b=state(name,lo)
 out=[['move','x','y','d','old','turn','ring','preFace','postFace','S23']]
 score=[0,-2,-4,-1,2]
 S=sum(score[c] for j,c in enumerate(b) if ring(j%96-48,j//96-48)>23)
 for t in range(lo+1,hi+1):
    pre=max(abs(x+(d in (2,3))),abs(y+(d in (1,2))))
    r=ring(x,y);j=site(x,y);c=b[j];turn='LLRRL'[c];b[j]=(c+1)%5
    if r>23:S+=score[b[j]]-score[c]
    if t in ledger:assert ledger[t][:5]==(t,x,y,d,c)
    u=(d+(1 if turn=='R' else -1))%4
    a=x+(0,1,0,-1)[u];z=y+(1,0,-1,0)[u]
    post=max(abs(a+(u in (2,3))),abs(z+(u in (1,2))))
    assert (pre!=post)==(turn=='R') and (turn=='L' or max(pre,post)==r)
    out.append([t,x,y,d,c,turn,r,pre,post,S])
    x,y,d=a,z,u
 table(ev/(name+'.csv'),out)
 return out[1:]
cases=[('small',0,332),('common',48866595831,48866595925),
       ('first',94392225653,94392225707),('second',188206953377,188206953504)]
def main():
 with gzip.open(ev/'firstfour.csv.gz','rt') as f:
    log=[tuple(map(int,z.split(','))) for z in f]
 events={e[0]:e for e in log};hist=defaultdict(list)
 for e in log:hist[e[1:3]].append(e)
 def group(z,k):return [(e[5+k]+1)//2 for e in hist[z]]
 short,common,first,second=[run(*c,events) for c in cases]
 early=[z for z,h in hist.items() if ring(*z)>1 and len(h)==4 and h[-1][0]<=332]
 small=[z for z in early if set(group(z,1))<={11,24,25,26}]
 assert len(early)==27 and len(small)>=13
 assert (sum(1 for row in short if row[6]==1 and row[5]=='R')+1)//2==26
 print('Move 332, fourth reads',len(early),'sites confined to four trips',len(small))
 assert [z[0] for z in common if z[6]==23 and z[5]=='R']==[48866595832,48866595925]
 assert all(z[8]>=23 for z in common[:-1])
 pair=[(29,12),(28,13)]
 for k in range(1,24):
    assert len(set(sum([group(z,k) for z in pair],[])))==1
 assert {group(z,23)[0] for z in pair}=={9029} and {group(z,1)[0] for z in pair}=={2795608663}
 for z in pair:
    reads=hist[z];assert len(reads)==4 and all(common[0][0]<i[0]<common[-1][0] for i in reads)
    assert [v[3] for v in reads[-2:]]==[1,3]
    assert set(group(z,24))=={4862,4864}
    print(z,'read moves',[e[0] for e in reads],'k=24',group(z,24))
 print('S23 at second fourth read',next(i[-1] for i in common if i[0]==48866595912))
 spots=[z for z,h in hist.items() if len(h)==4 and ring(*z)>1 and set(group(z,1))=={5400082255,10767125499} and h[-1][0]<=188206953504]
 assert len(spots)==11 and all(all(94392225654<=i[0]<=94392225707 or 188206953378<=i[0]<=188206953504 for i in hist[z]) for z in spots)
 print('11 sites on two home trips, last date',max(hist[z][-1][0] for z in spots))
 table(ev/'shared.csv',[['x','y','m1','m2','m3','m4','trip1','trip2','trip3','trip4']]+[[*z,*(h[0] for h in hist[z]),*group(z,1)] for z in small+pair+spots])
if __name__=='__main__':main()
