"""Regenerate LRRLL samples from the CPU block sequence or audit small saved seeds."""
import csv,sys,struct
from pathlib import Path
from collections import defaultdict
if not __debug__: raise RuntimeError('use Python without -O')
root=Path(sys.argv[1])
fresh=Path(sys.argv[2]) if len(sys.argv)>2 else None
fmt=struct.Struct('<iiii9216s')
weights=[4,6,3,0,2]
def move():
    global x,y,d
    j=(y+48)*96+x+48
    assert -47<=x<=46 and -47<=y<=46
    c=board[j]
    d=(d+(-1 if 'LRRLL'[c]=='L' else 1))%4
    board[j]=(c+1)%5
    x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
    return j,weights[c]-weights[board[j]]
def face():
    return max(abs(x+(0,0,1,1)[d]),abs(y+(0,1,1,0)[d]))
def mass():
    return sum(weights[c] for c in board)
def load(b):
    global x,y,d,board
    x,y,d,z,b=fmt.unpack(b)
    assert z==0 and d in range(4) and max(b)<=4
    board=bytearray(b)
if fresh:(root/'witness').mkdir(exist_ok=True)
output=[]
gaps=defaultdict(list)
ends={int(r['r']):r for r in csv.DictReader((root/'terminal.csv').open())}
for row in csv.DictReader((root/'gaps.csv').open()):
    k,a,b,n=map(int,[row[i] for i in ('r','left','right','absent')])
    side=row['side']
    assert 0<a<b<=2**38 and b-a==n+1
    gaps[k].append(b-a)
    file=root/'witness'/f"{k}-{side}.bin"
    if fresh:
        i,j=divmod((a-1)//262144,131072)
        with (fresh/f'states-{i+1}.bin').open('rb') as f:
            f.seek(j*fmt.size);load(f.read(fmt.size))
        for _ in range((a-1)%262144):move()
        file.write_bytes(fmt.pack(x,y,d,0,board))
    load(file.read_bytes())
    assert face()==k
    move()
    start=mass()
    touched=set();at_home=delta=0;low=99;peak=-1
    for _ in range(n):
        r=face()
        low=min(low,r);peak=max(peak,r)
        at_home+=int(r==0)
        j,u=move();touched.add(j);delta+=u
    assert face()==k
    assert (low>k if side=='outside' else peak<k)
    assert start-mass()==delta
    assert 2*n<=100*at_home+49*delta+700
    if not at_home:assert n<=147*len(touched)+350
    output.append([k,side,n,low,peak,at_home,len(touched),delta,100*at_home+49*delta+700-2*n])
for k in range(16):
    assert len(gaps[k])==(1 if k==0 else 2) and max(gaps[k])==int(ends[k]['widestGap'])
headers='r side n low peak home distinct netLoss slack'.split()
if fresh:
    with (root/'witness.csv').open('w') as f:
        w=csv.writer(f,lineterminator='\n');w.writerow(headers);w.writerows(output)
else:
    assert list(csv.reader((root/'witness.csv').open()))==[headers]+[[str(x) for x in r] for r in output]
print(len(output),'LRRLL gaps, times, side, clocks and replayed bracketing visits verified')
