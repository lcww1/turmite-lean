"""Test the new radial weight condition on full first-arrival snapshots."""
import csv,sys
from pathlib import Path
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError('run with assertions')
root=Path(sys.argv[1])
old=Path(sys.argv[2]) if len(sys.argv)>2 else None
words=['LLLRR','LLRRL','LRRLL','RRLLL','RLLLR']
W=[0,2,4,6,3]
def read(path):return list(csv.DictReader(path.open()))
def grids(path):
    b=defaultdict(dict)
    for u in read(path):
        R,y=int(u['R']),int(u['y'])
        assert len(u['colours'])==2*R+1 and -R<=y<=R
        for x,c in enumerate(u['colours'],-R):
            assert c in '01234' and (x,y) not in b[R]
            if max(abs(x),abs(y))==R:assert c=='0'
            b[R][x,y]=int(c)
    for R in b:assert len(b[R])==(2*R+1)**2
    return b
def integer(path):
    return [{k:int(v) for k,v in u.items()} for u in read(path)]
cuts=[];hits=[]
for p,w in enumerate(words):
    folder=root/'records'/str(p)
    boards=grids(folder/'grid.csv')
    times=integer(folder/'records.csv')
    h={(v['R'],v['r']):v for v in integer(folder/'layers.csv')}
    assert len(times)==len(boards)
    if old:
        prev=grids(old/'prospective'/f'grid-{p}.csv')
        assert all(boards[r]==g for r,g in prev.items())
        for a in read(old/'prospective'/f'cuts-{p}.csv'):
            r,d=int(a['R']),int(a['d'])
            assert h[r,d]['visits']==int(a['U'])-int(a['V'])
            assert h[r,d]['T']==int(a['T'])
    last=0
    for R,u in enumerate(times,1):
        T=u['T'];g=boards[R]
        assert R==u['R']==max(abs(u['x']),abs(u['y'])) and last<T<=2**38
        assert sum(g.values())%5==T%5
        last=T
        sides=Counter()
        for (x,y),c in g.items():
            sides[max(abs(x),abs(y),abs(x+1),abs(y+1))]+=W[p]-W[(p+c)%5]
        assert max(sides)<=R+1 and sides[R+1]==0
        B=[h[R,j]['visits'] for j in range(R+1)]
        assert sum(B)==T and all(h[R,j]['T']==T for j in range(R+1))
        good=[]
        for d in range(R):
            out=sum(B[d+1:])
            D=sum(v for k,v in sides.items() if k>d)
            assert 2*out<=98*B[d]+49*D+700
            ok=49*D<=out
            if ok:assert 99*out<=98*(B[d]+out)+700
            cuts.append([w,R,T,d,B[d],out,D,out-49*D,int(ok)])
            good.append(ok)
        prefix=next((j for j,t in enumerate(good) if not t),R)
        n=sum(good)
        hits.append([w,R,T,n,prefix,int(2*prefix>=R),int(4*prefix>=R)])
    profile=Counter()
    for x in read(root/f'p{p}'/'faces.csv'):
        if int(x['T'])==2**38:
            profile[max(abs(int(x['x'])),abs(int(x['y'])))]+=int(x['visits'])
    terminal=read(root/f'p{p}'/'summary.csv')[-1]
    assert int(terminal['R'])==len(times) and sum(profile.values())==2**38
    assert int(terminal["away"])+1>=h[len(times),0]["widestGap"]
    a=[x for x in hits if x[0]==w]
    print(w,'last',a[-1][1:5],'last incomplete inner half',max([x[1] for x in a if not x[5]],default=0),'last incomplete quarter',max([x[1] for x in a if not x[6]],default=0),'min fraction at 30+',min((x[3]/x[1],x[1]) for x in a if x[1]>=30))
for name,header,z in [('cuts','word R T d visits exterior netLoss slack passes',cuts),('density','word R T passed prefix half quarter',hits)]:
    with (root/f'{name}.csv').open('w') as f:
        v=csv.writer(f,lineterminator='\n');v.writerow(header.split());v.writerows(z)
print('Record boards',len(hits),'cuts',len(cuts))
# Score the new LRRLL board pair separately. These lie beyond the common horizon.
extra=root/'lrrll'
b=grids(extra/'grid.csv')
v=integer(extra/'layers.csv')
out=[]
for R,g in b.items():
    h=[row['visits'] for row in v if row['R']==R]
    assert len(h)==R+1
    for d in range(R):
        A=sum(h[d+1:])
        D=sum(W[2]-W[(2+c)%5] for (x,y),c in g.items() if max(abs(x),abs(x+1),abs(y),abs(y+1))>d)
        assert 2*A<=98*h[d]+49*D+700
        out.append([R,d,A,D,A-49*D,int(49*D<=A)])
    good=[k[-1] for k in out if k[0]==R]
    print('Additional LRRLL record',R,'passes',sum(good),'initial passing cuts',next((i for i,r in enumerate(good) if not r),R))
with (root/'extension-cuts.csv').open('w') as f:
    writer=csv.writer(f,lineterminator='\n');writer.writerow('R d exterior netLoss slack passes'.split());writer.writerows(out)
