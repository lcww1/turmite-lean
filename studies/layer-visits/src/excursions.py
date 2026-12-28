"""Reverse each first-record board to the last home-face visit, then replay it forward."""
import sys,csv
from collections import Counter
from pathlib import Path
from verify import rows,grid,layer
if not __debug__:raise RuntimeError('assertions required')
base=Path(sys.argv[1])
make='--make' in sys.argv
dx,dy=(0,1,0,-1),(1,0,-1,0)
for name,p in [('lrrll',2),('llrrl',1)]:
    folder=base/name
    word=name.upper()
    mass=[0,2,4,6,3]
    m=mass[p:]+mass[:p]
    gs=grid(folder/'grid.csv')
    data={(a['R'],a['r']):a for a in rows(folder/'layers.csv')}
    output=[]
    def face():
        return max(abs(x+int(d>=2)),abs(y+int(1<=d<=2)))
    def invert():
        global x,y,d
        x-=dx[d];y-=dy[d]
        b[x,y]=old=(b[x,y]-1)%5
        d=(d+(1 if word[old]=='L' else -1))%4
    def move():
        global x,y,d
        old=b[x,y]
        d=(d+(-1 if word[old]=='L' else 1))%4
        b[x,y]=(old+1)%5
        x+=dx[d];y+=dy[d]
        return m[old]-m[(old+1)%5]
    for a in rows(folder/'records.csv'):
        R,T,x,y,d,q=(a[k] for k in 'R T x y d quarter'.split())
        b=Counter(gs[R])
        G=layer(q,T,R,data[R,q],2*p)
        early=data[R,q]['firstHeavy']
        l=data[R,0]['lastVisit']
        assert 1<=l<=T
        for _ in range(T-l+1):invert()
        assert face()==0
        move()
        peak=0;net=0;sites=set();last=0
        while True:
            if l+peak==T:
                assert (x,y,d)==(a['x'],a['y'],a['d']) and b==Counter(gs[R])
            if face()==0:break
            if l+peak<T and face()==q:last=l+peak+1
            sites.add((x,y));net+=move();peak+=1
            assert peak<=5_000_000
        right=l+peak+1
        assert T<right and 2*peak<=49*net+700 and peak<=147*len(sites)+350
        if last:assert last==data[R,q]['lastVisit']
        output.append([R,T,q,early,G,int((a['threshold']+1)*G<=T),l,right,peak,len(sites),net,49*net+700-2*peak])
    headers='R T quarter preparedAt gapBound gapPass leftHome rightHome away distinct netLoss slack'.split()
    f=folder/'excursions.csv'
    if make:
        with f.open('w') as h:
            w=csv.writer(h,lineterminator='\n');w.writerow(headers);w.writerows(output)
    else:assert list(csv.reader(f.open()))==[headers]+[list(map(str,r)) for r in output]
    counts=Counter(r[6] for r in output)
    print(name,len(output),'record inversions. Longest record absence',max(output,key=lambda r:r[8]),'Multiple arrivals',[[r[0] for r in output if r[6]==t] for t,k in counts.items() if k>1])
