"""Replay forward from the actual LRRLL record boards, including the two latest."""
from pathlib import Path
import csv,sys
from collections import defaultdict
e=Path(sys.argv[1])
boards=defaultdict(dict)
rec={}
for d in [e/'records'/'2',e/'lrrll']:
    for r in csv.DictReader((d/'grid.csv').open()):
        k=int(r["R"])
        for x,c in enumerate(r['colours'],-k):boards[k][x,int(r['y'])]=int(c)
    for r in csv.DictReader((d/'records.csv').open()):
        rec[int(r["R"])]=tuple(int(r[j]) for j in ['T','x','y','d'])
if not __debug__:raise ValueError("assertions required")
def trace(k):
    m,x,y,d=rec[k];b=boards[k].copy()
    v=[];landing=y
    for i in range(108):
        a=b.get((x,y),0)
        turn='LRRLL'[a]
        f=max(abs(x+(0,0,1,1)[d]),abs(y+(0,1,1,0)[d]))
        if i==4*(k-26)+2 and k>=32:
            assert all(b.get((-k,j),0)==1 for j in range(landing-2*(k-26)-1,landing+1))
            assert b.get((-k,landing-2*(k-26)-2),0)==0
        v.append((x,y,d,a,turn,f))
        b[x,y]=(a+1)%5
        d=(d+(-1 if turn=='L' else 1))%4
        x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
    return v
z={k:trace(k) for k in rec}
rows=[]
for k in range(32,48):
    m,x,y,d=rec[k];g=boards[k]
    assert (x,y,d)==(-k,k-21,3)
    n=k-26
    assert all(g[x,v]==0 for v in range(-k,k+1))
    inside=''.join(str(g[x+1,y-j]) for j in range(1,2*n+2))
    assert set(inside[:-1])<={'1','2'} and inside[-1]=='0'
    a=z[k];t=4*n+2
    assert ''.join(r[4] for r in a[:t+1])=='LLRR'*n+'LLL'
    assert a[t][:4]==(x+1,y-2*n-1,1,0) and a[t+1][:3]==(x+1,y-2*n,0)
    pair=['']*3
    if k<47:
        b=z[k+1]
        read=next(i for i,(v,w) in enumerate(zip(a,b)) if v[3]!=w[3])
        turn=next(i for i,(v,w) in enumerate(zip(a,b)) if v[4]!=w[4])
        pose=next(i for i,(v,w) in enumerate(zip(a,b)) if v[0]-1!=w[0] or v[1]+1!=w[1] or v[2]!=w[2])
        assert (turn,pose)==(t,t+1)
        pair=[read,turn,pose]
    rows.append([k,m,x,y,n,inside,t,2*n+2,*pair])
with (e/'west.csv').open('w') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow('R T x y blocks innerWithStop stopOffset preparedCells nextReadMismatch nextTurnMismatch nextPoseMismatch'.split())
    w.writerows(rows)
import struct
x,y,d,pad,board=struct.unpack('<iiii16384s',(e/'lrrll'/'end.bin').read_bytes())
def col(x,y):return board[(y+64)*128+x+64]
assert all(col(-48,y)==0 for y in range(-63,64))
assert [col(-47,y) for y in range(26,-19,-1)]==[1]*44+[0]
# Translate neither the board nor the observations. This last assertion
# checks compatibility only, without injecting a head into the actual walk.
print('All 16 west landing boards and 15 translated pairs verified.')
print('At 750 billion, column -47 still has ones from y=26 down to -17, then zero at -18.')
print('R48 forecast: (-48,27) W, 22 LLRR groups, LL then L at offset 90. Compare R47/48 at 86 and 87.')
