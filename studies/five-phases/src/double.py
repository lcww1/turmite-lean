"""Verify two distinct record boards inside one continuous departure from home."""
from pathlib import Path
import csv,sys,struct
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError("assertions required")
d=Path(sys.argv[1])
fresh=Path(sys.argv[2]) if len(sys.argv)>2 else None
def table(f):return list(csv.DictReader((d/f).open()))
records=table('records.csv')
assert len(records)==2
T,U=[int(x['T']) for x in records]
B=262144
start=(T-1)//B*B
fmt=struct.Struct('<iiii16384s')
if fresh:
    i=start//B-2850816
    assert 0<=i<10206
    with fresh.open('rb') as h:
        h.seek(i*fmt.size)
        for k in ['start','end']:(d/f'double-{k}.bin').write_bytes(h.read(fmt.size))
x,y,f,pad,b=fmt.unpack((d/'double-start.bin').read_bytes())
board=bytearray(b)
weights=[4,6,3,0,2]
grids=defaultdict(dict)
for a in table('grid.csv'):
    grids[int(a['R'])][int(a['y'])]=a['colours']
layers=defaultdict(dict)
for a in table('layers.csv'):
    layers[int(a['R'])][int(a['r'])]=int(a['visits'])
trace=[];counts=Counter();at=[];last=0;right=None
for t in range(start+1,start+B+1):
    r=max(abs(x+(0,0,1,1)[f]),abs(y+(0,1,1,0)[f]))
    if r==0:
        if t<=T:last=t
        elif right is None:right=t
    j=(y+64)*128+x+64;a=board[j];delta=weights[a]-weights[(a+1)%5]
    if T<t<=U:counts[r]+=1
    if T-10000<t<U+10000:trace.append([t,x,y,f,a,r,delta])
    f=(f+(-1 if 'LRRLL'[a]=='L' else 1))%4;board[j]=(a+1)%5
    x+=(0,1,0,-1)[f];y+=(1,0,-1,0)[f]
    if t in (T,U):
        rec=records[int(t==U)];R=int(rec['R'])
        assert (x,y,f)==tuple(int(rec[k]) for k in ['x','y','d'])
        assert max(abs(x),abs(y))==R
        assert all(''.join(str(board[(k+64)*128+64+i]) for i in range(-R,R+1))==grids[R][k] for k in range(-R,R+1))
        assert sum(board)==sum(int(z) for row in grids[R].values() for z in row)
        at.append(R)
assert fmt.pack(x,y,f,pad,board)==(d/'double-end.bin').read_bytes()
assert at==[46,47] and start<last<T<U<right<start+B
assert all(counts[r]==layers[47][r]-layers[46].get(r,0) for r in range(48))
episode=[z for z in trace if last<z[0]<right]
assert len(episode)==right-last-1==int(table('terminal.csv')[0]['widestGap'])-1
print('Bracketing home moves',last,right,'absent',len(episode),'site records',T,U)
for lo,hi in ((last,T),(T,U),(U,right-1),(last,right-1)):
    seg=[z for z in episode if lo<z[0]<=hi]
    layers_here=[z[5] for z in seg];sites=set((z[1],z[2]) for z in seg);D=sum(z[-1] for z in seg)
    print('After',lo,'through',hi,'moves',hi-lo,'face range',min(layers_here),max(layers_here),'distinct sites',len(sites),'weight loss',D)
    assert min(layers_here)>0 and 2*len(seg)<=49*D+700
for k in (12,21):
    lower=max(z[0] for z in episode if z[0]<=T and z[5]==k)
    upper=min(z[0] for z in episode if z[0]>U and z[5]==k)
    print('Layer',k,'interval',lower,upper,'outside',upper-lower-1)
file=d/'double.csv'
if fresh:
    with file.open('w') as h:
        w=csv.writer(h,lineterminator='\n');w.writerow('move x y heading colour faceLayer netLoss'.split());w.writerows(episode)
else:assert [list(map(int,a.values())) for a in table('double.csv')]==episode
print('Both boards, intervening layer counts and full block independently replayed.')
# Offset zero is the pre-turn state immediately after landing on a record.
i=T-last;j=U-last
assert episode[i][0]==T+1 and episode[j][0]==U+1
def aligned(u,v):
    return u[1]-1==v[1] and u[2]+1==v[2] and u[3]==v[3]
def turn(z):return 'LRRLL'[z[4]]
first_wrong=next(k for k in range(len(episode)-j) if episode[i+k][4]!=episode[j+k][4])
first_turn=next(k for k in range(len(episode)-j) if turn(episode[i+k])!=turn(episode[j+k]))
first_pose=next(k for k in range(len(episode)-j) if not aligned(episode[i+k],episode[j+k]))
x1,x2=episode[i+first_turn],episode[j+first_turn]
changes=[z for z in episode if z[0]<x2[0] and z[1:3]==x2[1:3]]
assert (first_wrong,first_turn,first_pose)==(82,82,83)
assert (x1[4],x2[4])==(0,1) and len(changes)==1 and changes[0][4]==0
assert changes[0][0]==T+81
assert episode[i+first_pose][1]+(-1)!=episode[j+first_pose][1] or episode[i+first_pose][2]+1!=episode[j+first_pose][2]
print('First different read and turn at offset',first_turn,x1,x2,'previous write',changes)
print('First different translated pose',first_pose,episode[i+first_pose],episode[j+first_pose])
