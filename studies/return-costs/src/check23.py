"""Physical layer-23 crossing. Independently replay the complete bracket."""
from pathlib import Path
from decimal import Decimal as D, getcontext
import csv,sys,struct,re,io
if not __debug__:raise RuntimeError("assertions required")
getcontext().prec=45
root=Path(__file__).resolve().parents[1]/'evidence'
p=root/'lrrll'
base=Path(sys.argv[1])/'studies/west-returns'
start=1500000000000;target=1803551;B=2**20
def rows(name):
 with name.open() as f:return [tuple(map(int,row.values())) for row in csv.DictReader(f)]
def seed(name):
 x,y,d,pad,b=struct.unpack('<iiii16384s',name.read_bytes())
 assert 0<=d<=3 and not pad and max(b)<5
 return x,y,d,bytearray(b)
assert (p/'forecast.txt').read_bytes()==(base/'forecast23.txt').read_bytes()
tally=rows(base/'evidence/lrrll/terminal.csv')
assert tally[23][3:6]==(960290,target-1,0)
(s,a,z,n),=rows(p/'crossing.csv')
assert (s-start)%B==0 and a<target<=z and 0<z-a<=n<=B
x,y,d,b=seed(p/'crossing-start.bin')
print('Block',s,n,'visits before and after',a,z)
u=a
for i in range(1,n+1):
 assert max(abs(x),abs(y))<63
 j=128*(y+64)+x+64;c=b[j]
 face=(x+(d in (2,3)),y+(d in (1,2)))
 if max(map(abs,face))==23:
    u+=1
    if abs(u-target)<=1:print('Visit',u,'move',s+i,'pose',x,y,'NESW'[d],'colour',c,'face',face)
    if u==target:actual=s+i
 b[j]=(c+1)%5;d=(d+(-1 if 'LRRLL'[c]=='L' else 1))%4
 x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
assert u==z and (x,y,d,b)==seed(p/'crossing-end.bin')
print('Independent endpoint matched',actual)
for model,m,k in [('LLRRL',1000000000000,640166),('LRRLL',start,960290),('pooled',2**40,704953)]:
 pred=D(target*m)/k
 err=actual-pred
 print(model,f'{pred:,.3f}',f'{err:+,.3f}',f'{100*err/pred:+.7f}%', 'inside' if 100*abs(err)<=pred else 'outside')
if '--bracket' in sys.argv:sys.exit()
end=2*start
T=start;count=0
reports=(p/'replay.txt').read_text().splitlines()
check=rows(p/'checkpoints.csv')
stages=[tuple(map(int,a.split())) for a in (root/'stages').read_text().splitlines()]
assert len(reports)==len(stages)==len(check)==202
for i,(k,off,m,tail,t) in enumerate(stages,1):
 assert k==i and T==start+B*off and 1<=tail<=B and (m-1)*B+tail==t-T
 K,R,x,y,d,h=check[i-1]
 assert K==t and reports[i-1].startswith(f'p=2 moves={t} blocks={m} maxRadius={R} maxHeavy={h} end={x},{y},{d} matched ')
 T=t;count+=m
assert T==end and seed(p/'end.bin')[:3]==(x,y,d)
last=rows(p/'terminal.csv')
assert len(last)==R+2 and sum(r[3] for r in last)==end
assert (sum(seed(p/'end.bin')[3])-end)%5==0
for j,(rad,t,r,v,q,f,first,latest,gap) in enumerate(last):
 assert (rad,t,r,q)==(R,T,j,78400*j+350) and (v>q)==(0<f<=t)
 assert v==0 or 0<first<=latest<=t
 if j<len(tally):
    assert v>=tally[j][3] and (not tally[j][5] or tally[j][5]==f)
assert last[23][5]==actual and h==max(r[2] for r in last if r[5])
print('Extension blocks',count,'T',T,'R',R,'pose',x,y,'NESW'[d],'qualifies through',h)
print('Layers 22..25',[(j,last[j][3],last[j][4]+1,last[j][5]) for j in range(22,26)])
for r,t,x,y,d,*_ in rows(p/'records.csv'):
 h=[row for row in rows(p/'layers.csv') if row[0]==r]
 assert len(h)==r+1 and sum(row[3] for row in h)==t
 b={}
 for row in csv.DictReader((p/'grid.csv').open()):
    if int(row['R'])==r:
        for a,c in enumerate(row['colours'],-r):b[a,int(row['y'])]=int(c)
 assert len(b)==(2*r+1)**2
 vals=[0,2,4,6,3];loss=[0]*(r+2)
 for (a,v),c in b.items():
    loss[max(abs(a),abs(a+1),abs(v),abs(v+1))]+=4-vals[(c+2)%5]
 good=[k for k in range(r) if 49*sum(loss[k+1:])<=sum(row[3] for row in h[k+1:])]
 print('Record',r,t,'passing',len(good),'first fail',next((k for k in range(r) if k not in good),r))
