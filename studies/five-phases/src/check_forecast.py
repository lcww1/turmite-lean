"""Check the previously locked forecast, verify the qualifying block and the exact end."""
import csv,struct,sys,re
from fractions import Fraction as Q
from pathlib import Path
if not __debug__:raise RuntimeError('assertions required')
root=Path(sys.argv[1])
def rows(f):
    with (root/f).open() as h:return list(csv.DictReader(h))
def ints(a):return [int(v) for v in a.values()]
T0=377957122048
target=78400*21+351
a=Q(366091467715*target,39200*21+351)
b=Q(T0*target,850733)
s=(root/'forecast.txt').read_text()
for f in [a,b]:assert f'{float(f):,.3f}' in s
fmt=struct.Struct('<iiii16384s')
def load(file):
    x,y,d,k,c=fmt.unpack((root/file).read_bytes())
    assert not k and max(c)<=4 and 0<=d<=3
    return x,y,d,bytearray(c)
block=root/'crossing.csv'
if block.exists():
    start,before,after,n=ints(rows('crossing.csv')[0])
    assert start%262144==0 and before<target<=after and n==262144 and start>=T0
    x,y,d,c=load('crossing-start.bin')
    count=before
    for j in range(1,n+1):
        fx=x+(0,0,1,1)[d];fy=y+(0,1,1,0)[d]
        if max(abs(fx),abs(fy))==21:
            count+=1
            if count==target:
                observed=start+j
                print('Crossing',observed,'pre-turn',x,y,'NESW'[d],'face',fx,fy,'colour',c[(y+64)*128+x+64])
        assert abs(x)<63 and abs(y)<63
        i=(y+64)*128+x+64
        d=(d+(-1 if 'LRRLL'[c[i]]=='L' else 1))%4
        c[i]=(c[i]+1)%5
        x+=(0,1,0,-1)[d]
        y+=(1,0,-1,0)[d]
    assert count==after and (x,y,d,c)==load('crossing-end.bin')
    print('Move bracketing count',target-1,'to',target,'block matches')
    for name,f in [('Transfer',a),('Own rate',b)]:
        diff=observed-f
        print(name,f'{float(f):,.3f}, actual minus predicted {float(diff):+,.3f}, {float(diff/f)*100:+.7f}%,', 'PASS' if abs(diff)*100<=f else 'FAIL')
    if '--witness' in sys.argv:sys.exit(0)
else: observed=0
end=750000000000
t=T0;blocks=0
for m in re.finditer(r'p=2 moves=(\d+) blocks=(\d+) maxRadius=(\d+) maxHeavy=(\d+) end=(-?\d+),(-?\d+),(\d+) matched',(root/'replay.txt').read_text()):
    u,n,R,k,x,y,d=map(int,m.groups())
    assert t<u and (u-t+262143)//262144==n
    if u!=end:assert u%262144==0
    blocks+=n;t=u
assert t==end and blocks==(end-T0+262143)//262144
assert load('end.bin')[:3]==(x,y,d) and sum(load('end.bin')[3])%5==end%5
assert ints(rows('checkpoints.csv')[-1])==[end,R,x,y,d,k]
terminal=rows('terminal.csv')
assert sum(int(r['visits']) for r in terminal)==end
for i,v in enumerate(terminal):
    aT,T,r,B,L,h,f,l,g=ints(v)
    assert (aT,T,r,L)==(R,end,i,78400*i+350)
    assert bool(h)==(B>L) and 0<=f<=l<=end
    if i==21:assert h==observed and B>=850733
assert all(int(v['firstHeavy']) for v in terminal[1:k+1]) and not any(int(v['firstHeavy']) for v in terminal[k+1:])
assert [int(v['R']) for v in rows('records.csv')]==list(range(46,R+1))
print('Matched blocks',blocks,'endpoint',end,x,y,'NESW'[d],'radius',R,'layers ready through',k)
print('New records',rows('records.csv'))
print('Layer 21',terminal[21])
