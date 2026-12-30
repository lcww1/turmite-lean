"""Check the post-pass column and predict-or-score its next contacts.
The shortest return word here is an abstract column schedule only."""
from collections import Counter
from pathlib import Path
import sys,csv,struct
if not __debug__:raise RuntimeError("enable assertions")
root=Path(__file__).resolve().parent.parent
folder=root/'evidence/lrrll'
base=Path(sys.argv[1])/'evidence/lrrll'
def board(p):
 x,y,d,pad,b=struct.unpack('<4i16384s',p.read_bytes())
 assert 0<=d<=3 and not pad and max(b)<5
 return {(i,j):b[(j+64)*128+i+64] for i in range(-64,64) for j in range(-64,64)}
start=board(base/'end.bin')
profile={y:3 if -22<=y<=27 else int(y==-23 or 28<=y<=32) for y in range(-64,64)}
assert all(start[-53,y]==c and start[-54,y]==0 for y,c in profile.items())
def turn(c):return 'LRRLL'[c]
def pair(v,y):
 assert y%2==0
 a=turn(v[y]);z=y+(1 if a=='R' else -1);b=turn(v[z])
 for i in [y,z]:v[i]=(v[i]+1)%5
 return a+b,z
def forward(v,y,m=128):
 b={(-53,j):c for j,c in v.items()};x=-54;d=3;word='';pos=[]
 for _ in range(m):
    pos.append((x,y));c=b.get((x,y),0);b[x,y]=(c+1)%5
    word+=turn(c);d=(d+(1 if word[-1]=='R' else -1))%4
    x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
 return word,pos
def simulate():
 word=[-24]*3+[y for y in range(-22,28,2) for i in range(3)]+[28]*5+[30]*5+[34]+[32]*5
 assert len(word)==94
 v=profile.copy()
 for y in word:assert pair(v,y)[0] in ('LL','RR')
 assert all(turn(v[y])=='R' for y in range(-23,33))
 assert pair(v,32)==('RL',33)
 path,_=forward(v,33,115)
 assert path=='LLRR'*28+'LLL'
 print('Abstract returns',len(word),'then top exit. First 115 turns:',path)
 for y,z,k in [(-22,-23,2),(32,33,11)]:
    v=profile.copy()
    p,r=pair(v,y)
    assert p[0]!=p[1] and r==z
    path,_=forward(v,z,16)
    assert next(i for i,c in enumerate(path) if c!='LLRR'[i%4])==k
simulate()
with (folder/'edge.csv').open() as f:rows=[tuple(map(int,row.values())) for row in csv.DictReader(f)]
records=list(csv.DictReader((folder/'records.csv').open()))
first=int(next(iter(records[0].values()))) if records else None
if first:assert first==54
end=int(list(records[0].values())[1]) if records else 48000000000000
hits=[r for r in rows if r[1]==-53 and r[0]<=end]
print('Reads x<=-47',len(rows),'x=-53 through first record or end',len(hits),'deepest x',min((r[1] for r in rows),default='>-47'))
assert len(hits)%2==0
v=profile.copy();changes=Counter();pairs=Counter();exit_y=None
for i in range(0,len(hits),2):
 t,x,y,d,c,_=hits[i];u,_,z,w,b,_=hits[i+1]
 assert t+1==u and d==3 and y%2==0 and v[y]==c and v[z]==b
 pairType,nextrow=pair(v,y)
 assert nextrow==z and w==(0 if pairType[0]=='R' else 2)
 changes.update([y,z]);pairs[pairType]+=1
 if pairType[0]!=pairType[1]:
    assert records and u==end
    exit_y=z
 if i<10:print(t,y,pairType,z)
print('Pair totals',dict(pairs),'band sites visited',sum(-22<=y<=27 for y in changes),'band sites turning right',sum(turn(v[y])=='R' for y in range(-22,28)))
if not records and (folder/'end.bin').exists():
 final=board(folder/'end.bin')
 assert all(final[-53,y]==c and final[-54,y]==0 for y,c in v.items())
 print('Endpoint column equals reconstruction and x=-54 blank.')
if exit_y is not None:
 path,_=forward(v,exit_y,115)
 print('Actual west exit',end,exit_y,'first 115 turns',path)
 if path.startswith('LLRR'*28) and exit_y==33:
    assert len(hits)>=190
