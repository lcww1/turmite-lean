"""Offline checks for the extended LLRRL record boards and five-phase panel."""
import csv,sys,struct
from pathlib import Path
from collections import Counter,defaultdict
base=Path(sys.argv[1])
def rows(f):
    with f.open() as h:
        return [{k:int(v) if v.lstrip('-').isdigit() else v for k,v in r.items()} for r in csv.DictReader(h)]
def readboards(f):
    boards=defaultdict(dict)
    for a in csv.DictReader(f.open()):
        R=int(a['R']);y=int(a['y'])
        assert len(a['colours'])==2*R+1 and -R<=y<=R
        for x,k in enumerate(a['colours'],-R):
            assert k in '01234' and ((x,y) not in boards[R])
            if max(abs(x),abs(y))==R:assert k=='0'
            boards[R][x,y]=int(k)
    for r,grid in boards.items(): assert len(grid)==(2*r+1)**2
    return boards
def shell(x,y):return max(abs(x),abs(x+1),abs(y),abs(y+1))
# Each site is one edge in the diagonal face graph. Direct adjacency of
# even-parity corners follows from Chebyshev distance one. Thus two sites
# are within two hops exactly if some incident corners are within one step.
def corners(z):
    x,y=z
    a,b=(x,y),(x+1,y+1)
    return [a,b] if (x+y)%2==0 else [(x+1,y),(x,y+1)]
def distance(z,w):
    if z==w:return 0
    return 1+min(max(abs(x-u),abs(y-v)) for x,y in corners(z) for u,v in corners(w))
def panel(folder):
    wt=[0,2,4,6,3]
    out=[]
    for p in range(5):
        records=rows(folder/f'cuts-{p}.csv')
        brd=readboards(folder/f'grid-{p}.csv')
        for R,g in brd.items():
            rec=[a for a in records if a['R']==R]
            assert len(rec)==R
            for a in rec:
                d=a['d']
                assert a['S']==5*a['C']-2*a['I']==a['positive']-a['negative']
                assert a['S']==sum(wt[p]-wt[(p+c)%5] for z,c in g.items() if shell(*z)>d)
                if d+1<R:assert a['V']==rec[d+1]['U']
                else:assert 0<=a['V']<=a['U']   # faces can reach R before the site does
                assert a['I']<=a['U'] and 20*a['V']<=49*a['C']+140
            # Exact-face counts are the difference of the two exterior tails.
            r=(R+3)//4
            v=rec[r-1]['V']-(rec[r]['V'] if r<R else 0)
            threshold=19600*wt[p]*r+350
            T=rec[0]['T']
            assert (v-threshold)*50**r<=49**r*T
            out.append([p,a['word'],R,T,r,v,threshold,v-threshold,int(T>2**32)])
    return out
if not __debug__: raise ValueError('assertions required')
early=panel(base/'panels');allpoints=panel(base/'prospective')
assert early==[r for r in allpoints if not r[-1]]
for p in range(5):
    a=[r for r in allpoints if r[0]==p]
    print(a[0][1],len(a),'last miss',max((r[2] for r in a if r[7]<=0),default=0),'new records',sum(r[-1] for r in a),'new passes',sum(r[7]>0 and r[-1] for r in a),'last',a[-1][4:8])
if len(sys.argv)>2:
    with Path(sys.argv[2]).open('w') as out:
        w=csv.writer(out,lineterminator='\n');w.writerow('p,word,R,T,layer,visits,threshold,margin,prospective'.split(','));w.writerows(allpoints)
e=base/'expansion'
assert (e/'visits.csv').exists()
B=readboards(e/'boards.csv')
for k,g in readboards(base/'prospective/grid-1.csv').items():assert B[k]==g
ex=rows(e/'site-records.csv')
vis={(a['R'],a['r']):a['faceVisits'] for a in rows(e/'visits.csv')}
for p,word,R,T,r,v,*rest in allpoints:
    if p==1:assert vis[R,r]==v
for a in rows(base/'prospective/cuts-1.csv'):
    assert a['U']-a['V']==vis[a['R'],a['d']]
m=base/'matching'
pay=rows(m/'payments.csv')
fail=rows(m/'hall.csv')
summary=rows(m/'matching.csv')
old=ncuts=positive=0
for R,g in B.items():
    panel=[s for s in ex if s['R']==R];T=panel[0]['T']
    assert old<T<=2**38 and sum(s['i'] for s in panel)==T
    assert sum(vis[R,j] for j in range(R+1))==T
    old=T;assert max(abs(panel[0]['x']),abs(panel[0]['y']))==R
    by=Counter()
    for z,k in g.items():by[shell(*z)]+=[0,-2,-4,-1,2][k]
    for s in panel:
        assert s['Z']==by[s['ring']]==5*s['c']-2*s['i']
        positive+=int(s['Z']>0)
        assert s['relaxed']==99*s['c']-40*s['i']<=0
    Q=(R+1)//2
    for d in range(Q):
        S=sum(b for r,b in by.items() if r>d)
        assert S==sum(a['Z'] for a in panel if a['ring']>d) and S<0
        ncuts+=1
    # Independent unit-slot check. The candidate matching program is not imported.
    if R==34:
        patch=[''.join(str(g[x,y]) for x in range(-1,4)) for y in range(5,0,-1)]
        assert patch==['20440','04400','44400','32120','13204']
        assert '['+','.join('['+','.join(line)+']' for line in patch)+']' in (Path(__file__).resolve().parent/'Patch.lean').read_text()
        candidates=[z for z in g if z!=(1,3) and shell(*z)>=4 and distance(z,(1,3))<=2]
        assert len(candidates)==14 and all(g[z] in [0,4] for z in candidates)
        assert g[1,3]==4 and g[-2,3]==1 and distance((1,3),(-2,3))==3
        print('R34 fails the two-hop prediction at (1,3). All 14 eligible neighbours are 0 or 4.')
    spent=set();paid=set()
    for a in pay:
        if a['R']!=R:continue
        x=a['x'],a['y'];y=a['sourceX'],a['sourceY']
        assert g[x]==4 and 0<=a['unit']<2 and (x,a['unit']) not in paid
        assert 0<=a['slot']<[0,2,4,1,0][g[y]] and (y,a['slot']) not in spent
        assert a['hops'] <= (2 if R<=33 else 3)
        assert distance(x,y)<=a['hops'] and shell(*y)>=min(shell(*x),Q)
        spent.add((y,a['slot']));paid.add((x,a['unit']))
    assert len(paid)==2*sum(k==4 for k in g.values())
    for a in summary:
        if a['R']!=R or a['unpaid']==0:continue
        X={(v['x'],v['y']) for v in fail if (v['mode'],v['R'],v['hops'])==(a['mode'],R,a['hops'])}
        assert len(X)==a['witnessSites'] and all(g[x]==4 for x in X)
        targets=set();h=a['hops']
        for x in X:
            for i in range(x[0]-h,x[0]+h+1):
                for j in range(x[1]-h,x[1]+h+1):
                    y=i,j
                    if g.get(y,0) not in [1,2,3] or distance(x,y)>h:continue
                    u,v=shell(*x),shell(*y)
                    if dict(free=True,cut=v>=min(u,Q),out=v>=u,same=v==u)[a['mode']]:targets.add(y)
        assert 2*len(X)-sum([0,2,4,1,0][g[z]] for z in targets)==a['unpaid']
    if R>32:
        r=(R+3)//4
        print('new record',R,T,panel[0]['x'],panel[0]['y'],'scores',sum(by.values()),sum(v for j,v in by.items() if j>=Q),'quarter',r,vis[R,r],39200*r+350)
print(len(B),'record boards',ncuts,'negative cuts',positive,'positive individual observations;',len(pay),'unit allocations verified')
last=[r for r in rows(e/'rings.csv') if r['T']==2**38]
tails=[r for r in rows(e/'tails.csv') if r['budget']==2**38]
assert sum(r['reads'] for r in last)==2**38
for r in last:
    assert r['Z']==5*r['crossings']-2*r['reads']
    assert r['Z']<=2*(8*r['ring']-4)
    if r['crossings']:assert r['Z']<=r['maxZ'] and 99*r['crossings']-40*r['reads']<=r['maxRelaxed']
events=rows(e/'events.csv')
for r,a in zip(last,events,strict=True):
    assert all(r[k]==a[k] for k in ['ring','crossings','reads'])
    assert (a['matureAt']>0)==(r['reads']>=99*(8*r['ring']-4))
print('strict and relaxed failures',*[sum(r[k]>0 for r in events) for k in ['firstPositive','firstRelaxedPositive']])
print('permanently passed',[r['ring'] for r in events if r['firstRelaxedPositive']==0 and r['matureAt']])
print('exterior peaks',max(r['incident'] for r in tails),max(r['expanded'] for r in tails),'largest crossed',max(r['d'] for r in tails))
print('terminal pose',struct.unpack('<iii',(e/'part-3.bin').read_bytes()[:12]))
