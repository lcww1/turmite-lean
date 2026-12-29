"""Standalone blank-walk check. One-based moves, with north up."""
from pathlib import Path
import csv,sys
from collections import Counter
if not __debug__:raise RuntimeError('enable assertions')
def main():
 x=y=d=h=0;vis=Counter();P=Counter();seen=set();A={};F=[]
 stop=60000
 direct=[];rescue=[]
 if '--union' in sys.argv:
    with open(Path(__file__).resolve().parents[1]/'evidence/test/obstructions.csv') as f:W=list(csv.DictReader(f))
    W=[z for z in W if int(z['miss'])<=740060]
    J=set().union(*(set(map(int,z['thirdMoves'].split())) for z in W))
    stop=max(J)
 for t in range(1,stop+1):
    z=x,y;c=vis[z]%5;r=max(-x,x+1,-y,y+1)
    pair=[(x+a,y+b) for a in range(2) for b in range(2) if (x+y+a+b)%2==0]
    u=max(pair,key=lambda pt:max(map(abs,pt)))
    assert max(map(abs,u))==r
    v=x+(d in (2,3)),y+(d in (1,2))
    assert v in pair
    if not vis[x,y]:A[x,y]=(h,t)
    vis[x,y]+=1
    d=(d+(-1 if 'LLRRL'[c]=='L' else 1))%4
    x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
    w=x+(d in (2,3)),y+(d in (1,2))
    assert w in pair and (v==w)==(c not in (2,3))
    if v==(0,0) and w!=v:h+=1
    P[h]=max(P[h],max(map(abs,w)))
    if vis[z]==3 and u not in seen and r>=2:
        seen.add(u)
        F.append((t,z,u,r,*A[z],h))
        if t<=60000:
            for p,k in [(0,5),(1,7)]:
                if not k+p<r<=k+p+3:continue
                ns=[sum(k+p<item[3]<=k+p+i for item in F) for i in (1,2,3)]
                ms=[sum(j<h and k<=peak<k+i for j,peak in P.items()) for i in (1,2,3)]
                margins=[m-(p+1)*n for m,n in zip(ms,ns)]
                if max(margins[:2])<0:
                    assert margins[-1]>=0
                    peaks=[j for j,peak in P.items() if j<h and peak==k+2]
                    highest=max(item[3] for item in F)
                    assert highest==k+p+2 and ns[2]==ns[1]
                    assert len(peaks)==ms[2]-ms[1]>=-margins[1]
                    rescue.append((t,k,h,z,A[z][0],highest,-margins[1],len(peaks),sum(j>A[z][0] for j in peaks)))
                    direct.append([p,k,t,r,h,*ns,*ms,*margins,3])
    if t==288:
        six=[a for a in F if a[3]>=3]
        g=[j for j in range(12,26) if P[j]>=2]
        assert len(six)==6 and all(a[4]==11 and a[-1]==26 for a in six)
        assert g==[12,21,22,24,25]
        print('288: representatives (third, site, owner, shell, first trip, first move, third trip)')
        for a in six:print(*a)
        print('Eligible trips reaching two',g)
    if t in (328,51809):
        k,p=(2,0) if t==328 else (7,1)
        f=sum(a[3]>k+p for a in F)
        m=sum(j<h and z>=k for j,z in P.items())
        assert (f,m)==((10,8) if t==328 else (37,81))
        print(t,'height',k,'faces',f,'strictly previous home trips',m)
 assert {a[2] for a in rescue}=={327,2648,2672,2952,3233,3401}
 print('Exceptional moves (move, k, home, site, first home, outermost shell activated, missing at width 2, exact k+2 peaks, of these after first home)')
 for item in rescue:print(item)
 assert len(direct)==16 and direct[1][2]==5340 and direct[1][-4:-1]==[-4,-2,0]
 print('One and two heights both insufficient at 5 or 7, by test',Counter(a[0] for a in direct))
 print('Move 5340, A at 5. Faces, trips and slack by width',direct[1][5:14])
 if '--union' in sys.argv:
    for scope in ['test','six']:
        with open(Path(__file__).resolve().parents[1]/('evidence/'+scope+'/flexible.csv')) as f:
            rows=csv.reader(f);next(rows)
            assert direct==[list(map(int,row)) for row in rows if row[-1]=='3']
    print('All 16 three-height cases in both records independently matched')
    U=set()
    assert J<={a[0] for a in F}
    for t,z,f,r,a,_,b in F:
        if t in J:U.update(j for j in range(a+1,b) if P[j]>=r-1)
    assert U==set().union(*(set(map(int,z['homeTrips'].split())) for z in W))
    print('Direct union through',stop,':',len(J),'faces,',len(U),'trips, deficit',len(J)-len(U))
if __name__=='__main__':main()
