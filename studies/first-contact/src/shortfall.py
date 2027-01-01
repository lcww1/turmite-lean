"""Check the 44th owner of shell 42 against the exact earlier peak supply.
Replay one physical block, optionally with independent Golly endpoints.
The history uses the literal first-four reads and exact high trips.
"""
from pathlib import Path
from collections import Counter
import csv,sys,gzip,struct
if not __debug__:raise RuntimeError("assertions required")
D=Path(sys.argv[1]); F=Path(sys.argv[2]); S=24*10**12+344*2**36+1990*2**24
T=47672892179274
assert S==T-5522250
def state(b,t):
 x,y,d,pad=struct.unpack_from('<4i',b)
 assert len(b)==9232 and not pad and max(b[16:])<5
 return dict(format='turmite-golly-state-v1',rule='LLRRL',step=t,head=[x,y,d,1],cells=sorted([i%96-48,i//96-48,c] for i,c in enumerate(b[16:]) if c))
a=(F/'start.bin').read_bytes();z=(F/'end.bin').read_bytes()
start=state(a,S)
x,y,d,_=start['head'];v=bytearray(a[16:])
def encode():return struct.pack('<4i',x,y,d,0)+v
targets={}
observed={}
for t in range(S+1,S+1+2**24):
 assert max(abs(x),abs(y))<47
 j=(48+y)*96+48+x
 c=v[j]
 if T-3<=t<=T+6:observed[t]=(x,y,d,c)
 v[j]=(c+1)%5
 d=(d+(-1, -1, 1, 1, -1)[c])%4
 x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
 if t==T-1 or t==T:targets[t]=state(encode(),t)
assert encode()==z
targets[S+2**24]=state(z,S+2**24)
print('Full CPU block',S,S+2**24)
assert observed[T-1]==(-8,-42,2,0) and observed[T]==(-7,-42,1,0)
owners=[set(),set(),set()];before=None
with gzip.open(D/'firstfour.csv.gz','rt') as f:
 for row in f:
    t,x,y,d,c,s,j=map(int,row.split(',')[:7])
    if t in observed:
        assert observed.pop(t)==(x,y,d,c)
        print(t,x,y,'NESW'[d],c,'LLRRL'[c])
    if s!=42 or c>=3:continue
    frames=[(x+int(d in (2,3)),y+int(d in (1,2))),(x+int(d in (0,1)),y+int(d in (3,0)))]
    outside,= [u for u in frames if max(map(abs,u))==s]
    owners[c].add(outside)
    if t==T-1:assert len(owners[0])==43
    if t==T:
        assert j%2==1
        before=(j+1)//2
        print('At T, trip',before,'frame',outside,'owners touched, reserved, active',list(map(len,owners)))
        assert len(owners[0])==44
assert before==2727338367920 and not observed
u=h=0;p=Counter()
with gzip.open(D/'heights.csv.gz','rt') as f:
 next(f)
 for line in f:
    dt,dh,r=map(int,line.split(','));u+=dt;h+=dh
    if h<before and r>=39:p[r]+=1
    if h==before:
       assert r==41
       print('Current trip peaks at',r,'first attained',u)
    if h>before:assert r!=40
assert p==Counter({39:100,40:43,41:20,42:1})
print('Earlier peaks',sorted(p.items()),'final counts of owners',list(map(len,owners)))
print('No subsequent recorded trip reaches peak exactly 40 by 48T.')
if '--bridge' in sys.argv:
 G=Path(sys.argv[sys.argv.index('--bridge')+1]).resolve()
 sys.path.insert(0,str(G/'src'));import bridge
 for t,ref in targets.items():
    _,got=bridge.run_golly(start,t,G/f'shortfall-{t}',monitor=False)
    assert got['step']==t and got['head']==ref['head'] and sorted(got['cells'])==ref['cells'] and got['rule']=='LLRRL'
    print('Golly RuleLoader 5.0 PASS',S,t,len(got['cells']))
