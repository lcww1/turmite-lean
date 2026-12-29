"""Check the independent scalar rerun of the last challenges to the short tests."""
from pathlib import Path
from collections import defaultdict
import csv,hashlib
if not __debug__:raise RuntimeError('enable assertions')
p=Path(__file__).resolve().parents[1]/'evidence/twelve'
data=(p/'direct.txt').read_bytes()
assert hashlib.sha256(data).hexdigest()=='790a0fcb9bae74767725ab8e82b00efa83bf09438e652071aba9fd89008aaa27'
lines=defaultdict(list)
for line in data.decode('ascii').splitlines():
    key,*row=line.split()
    lines[key].append(tuple(map(int,row)))
def rows(name):
 with (p/name).open() as f:
    for r in csv.DictReader(f): yield list(map(int,r.values()))
idx=(0,1,2,3,4,5,6,7,8,9,10,13,15)
expected=[tuple(r[i] for i in idx) for r in rows('adjacent.csv') if r[1]>=13 and r[2]>2561920]
assert sorted(lines['test'])==sorted(expected)
for (shift,k,t,home,layer,x,y,n,m,q,r,spare,top),(u,w,g,f,h,a,b) in zip(lines['test'],lines['middle'],strict=True):
    assert (u,w)==(t,shift)
    assert (q,r)==((g,f) if shift else (f,h))
    assert a==min(n,max(0,n+m-h)) and b==(0 if 2*n<=g else max(0,2*(n+m)-g))
    assert f>=max(a,b) and top==k+shift+1
closed={(p,t):(j,v,b) for p,t,j,v,b in lines['close']}
assert len(closed)==len(expected)
for p,k,credits,count,t,home,n,m,peak1,peak2,spare,j,u in rows('last.csv'):
 z,v,b=closed[p,t]
 assert j==z and t<v<=u and k<=b<=k+1
 assert sum(1 for r in expected if (r[0],r[1],r[9]+r[10])==(p,k,credits))==count
for t,birth,trip in lines['first']:
    L=[(j,v,pk) for u,j,v,pk in lines['prior'] if u==t]
    assert len(L)==len({j for j,_,_ in L})==7
    assert all(pk==28 and j>trip and birth<v<t for j,v,pk in L)
    assert closed[0,t]==(489180528,8550909387,28)
print('Literal rerun matches all 15 checks and 8 closing groups. Both later sites predate all seven height-28 trips.')
