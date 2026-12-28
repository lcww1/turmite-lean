"""Replay the driven half-plane example without a finite-grid boundary."""
from pathlib import Path
from collections import defaultdict
import csv,io,sys
if not __debug__:raise RuntimeError('Enable assertions')
P=Path(__file__).resolve().parents[1]/'evidence'
word='00000010000122112222132222'
assert len(word)==26
out=io.StringIO()
rows=csv.writer(out,lineterminator='\n')
rows.writerow('launch step x y heading colour'.split())
b=defaultdict(int);n=[0,0];c=[0,0]
for a,j in enumerate(word,1):
 x,y,d=0,2*int(j)+1,1
 for i in range(1,12):
    if x<0:break
    assert 0<=x<=1 and 0<=y<8
    o=b[x,y];rows.writerow((a,i,x,y,'NESW'[d],o))
    b[x,y]=(o+1)%5
    right='LLRRL'[o]=='R'
    n[x]+=1;c[x]+=right
    d=(d+(1 if right else -1))%4
    x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
 assert x==-1 and d==3
assert n==[80,28] and c==[34,12]
assert [b[x,y] for x in range(2) for y in range(8)]==[4]*6+[3]*2+[2]+[4]*6+[2]
v=[0,-2,-4,-1,2]
loss=[sum(v[b[x,y]] for y in range(8)) for x in range(2)]
assert loss==[5*c[x]-2*n[x] for x in range(2)]==[10,4]
credit=-sum(min(0,v[o]) for o in b.values())
demand=sum(max(0,v[b[1,y]]) for y in range(8))
assert (demand,credit)==(12,10)
print('Driven model only. Entries',len(word),'moves',sum(n),'demand x=1',demand,'credit both columns',credit,'balance',demand-credit)
dest=P/'driven.csv'
if '--write' in sys.argv:dest.write_text(out.getvalue())
else:assert dest.read_text()==out.getvalue()
