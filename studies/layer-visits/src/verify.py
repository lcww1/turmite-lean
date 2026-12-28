"""Standalone numerical audit. No network access, Python 3.10+ standard library."""
from pathlib import Path
from collections import defaultdict,Counter
from functools import lru_cache
import csv,re,sys,struct,subprocess
if not __debug__:raise ValueError("assertions required")
root=Path(sys.argv[1])
prior=Path(sys.argv[2]) if len(sys.argv)>2 else None
def rows(f):
    with f.open() as h:
        for row in csv.DictReader(h):
            yield {k:int(v) if v.lstrip('-').isdigit() else v for k,v in row.items()}
def grid(f):
    out=defaultdict(dict)
    for w in csv.DictReader(f.open()):
        R,y=int(w['R']),int(w['y'])
        assert -R<=y<=R and len(w['colours'])==2*R+1
        for x,c in enumerate(w['colours'],-R):
            assert (x,y) not in out[R] and c in '01234'
            if max(abs(x),abs(y))==R: assert c=='0'
            out[R][x,y]=int(c)
    return out
def layer(r,T,R,a,w):
    B=a['visits'];L=19600*w*r+350
    assert a['threshold']==L and a['T']==T and a['R']==R and r==a['r']
    f,h,l,g=[a[k] for k in ('firstVisit','firstHeavy','lastVisit','widestGap')]
    assert (B>L)==bool(h)
    if B:
        assert 1<=f<=l<=T and B<=l-f+1 and l-f<=(B-1)*g
        assert 0<=g<=l-f and (not h or f+L<=h<=l)
    else: assert (f,h,l,g)==(0,0,0,0)
    assert (B-L)*50**r<=49**r*T
    if r>0:
        assert T*3**(r+1)<=10*28**r*(50*B+98*w*(R+1)**2+350+8*(R+1))
    G=max(f,g,T+1-l)
    assert B>=T//G
    if (L+1)*G<=T:assert h
    return G
def heavy(a):
    return max((k for k,u in a.items() if u['firstHeavy']),default=-1)
def prefix(a):
    return next((k-1 for k in range(1,len(a)) if not a[k]['firstHeavy']),len(a)-1)
def chain(p,raw):
    T=cnt=0
    for m in re.finditer(r'p=(\d+) moves=(\d+) blocks=(\d+) maxRadius=(\d+) maxHeavy=(\d+) end=(-?\d+),(-?\d+),(\d+) matched',raw):
        k,t,b,R,h,x,y,d=map(int,m.groups())
        if k!=p:continue
        assert b==(t-T+262143)//262144 and t>T
        T=t;cnt+=b
        if t!=10**12:assert T%262144==0
        yield [T,R,x,y,d,h]
    assert cnt==(T+262143)//262144
def check(name,p,goal,start):
    D=root/name;w=p*2
    g=grid(D/'grid.csv')
    last=list(rows(D/'checkpoints.csv'))
    records=list(rows(D/'records.csv'))
    visits=defaultdict(dict)
    for a in rows(D/'layers.csv'):
        assert a['r'] not in visits[a['R']]
        visits[a['R']][a['r']]=a
    T=0;prev={};miss=[];badgap=[];fresh=[];local=[];bursts=[];best=[]
    assert list(g)==list(visits)==list(range(1,len(records)+1))
    for R,z in enumerate(records,1):
        t=z['T'];q=(R+3)//4
        assert T<t<=goal and z['R']==R==max(abs(z['x']),abs(z['y'])) and z['d'] in range(4)
        a=visits[R];assert len(a)==R+1 and sum(u['visits'] for u in a.values())==t
        assert len(g[R])==(2*R+1)**2 and sum(g[R].values())%5==t%5
        for r in range(R+1):
            G=layer(r,t,R,a[r],w)
            if r in prev:
                for k in ['visits','lastVisit','widestGap']:assert a[r][k]>=prev[r][k]
                for k in ['firstHeavy','firstVisit']:
                    if prev[r][k]:assert a[r][k]==prev[r][k]
                    else:assert not a[r][k] or a[r][k]>T
            if r==q:
                if t<(a[q]['threshold']+1)*G:badgap.append(R)
        assert heavy(a)==z['maxHeavy'] and q==z['quarter']
        assert all(z[k]==a[q][k] for k in ('threshold','visits'))
        if not a[q]['firstHeavy']:miss.append(R)
        if t>start:
            fresh.append(R)
            if a[q]['lastVisit']<=T:bursts.append(R)
            if a[q]['firstHeavy'] and a[q]['firstHeavy']<=start:local.append(R)
            best.append(max(range(q,R//2+1),key=lambda i:a[i]['visits']/a[i]['threshold'])==q)
        T=t;prev=a
    terminal={a['r']:a for a in rows(D/'terminal.csv')}
    R=len(records)
    assert sum(a['visits'] for a in terminal.values())==goal
    for i in range(R+2):
        layer(i,goal,R,terminal[i],w)
        if i in prev:
            assert terminal[i]['visits']>=prev[i]['visits']
            if prev[i]['firstHeavy']:assert prev[i]['firstHeavy']==terminal[i]['firstHeavy']
    x,y,d,pad,b=struct.unpack('<iiii9216s',(D/'end.bin').read_bytes())
    assert max(b)<5 and not pad and sum(b)%5==goal%5
    assert max(abs(x),abs(y))<=R and 0<=d<=3
    ck=[list(row.values()) for row in last]
    assert ck[-1]==[goal,R,x,y,d,heavy(terminal)]
    logs=list(chain(p,(root/'replay.txt').read_text()))
    assert logs[-1]==ck[-1] and all(row in ck for row in logs)
    assert all(k['R']==max(i['R'] for i in records if i['T']<=k['T']) for k in last)
    if prior:
        if p==1:
            low=grid(prior/'expansion/boards.csv')
            for a in rows(prior/'expansion/visits.csv'):
                v=visits[a['R']][a['r']]
                assert a['T']==v['T'] and a['faceVisits']==v['visits']
        else:
            low=grid(prior/'prospective/grid-2.csv')
            for a in rows(prior/'prospective/cuts-2.csv'):
                v=visits[a['R']];r=a['d']
                assert a['T']==v[r]['T'] and v[r]['visits']==a['U']-a['V']
                assert a['V']==sum(k['visits'] for j,k in v.items() if j>r)
        assert list(low)==[r['R'] for r in records if r['T']<=start]
        for n,board in low.items():assert board==g[n]
        print(name,'verified published boards and visit counts through radius',max(low))
    print(name,goal,(goal+262143)//262144,'blocks. Final',ck[-1], 'continuous heavy prefix',prefix(terminal))
    print('Last quarter miss',max(miss,default=0),'last gap-test miss',max(badgap,default=0))
    print('New radii',fresh,'already certain from old counts',local,'quarter best ratio',sum(best),'no intervening quarter visit',bursts)
    print('Final record',records[-1])
    return g
@lru_cache(None)
def corners(z):
    x,y=z
    return [(x,y),(x+1,y+1)] if (x+y)%2==0 else [(x+1,y),(x,y+1)]
@lru_cache(None)
def rad(x):
    return max(max(abs(a),abs(b)) for a,b in corners(x))
@lru_cache(None)
def dist(x,y):
    if x==y:return 0
    return 1+min(max(abs(i-u),abs(j-v)) for i,j in corners(x) for u,v in corners(y))
def matching(g):
    m=root/'matching'
    cap=[0,2,4,1,0]
    summary={(a['R'],a['mode'],a['hops']):a for a in rows(m/'matching.csv')}
    assert len(summary)==len(g)*12
    edges=defaultdict(list)
    hall=defaultdict(set)
    for a in rows(m/'payments.csv'):
        key=a['R'],a['mode'],a['hops']
        edges[key].append(((a['x'],a['y']),a['unit'],(a['sourceX'],a['sourceY']),a['slot']))
    for a in rows(m/'hall.csv'):
        key=a['R'],a['mode'],a['hops']
        z=a['x'],a['y']
        assert z not in hall[key]
        hall[key].add(z)
    assert set(hall)<=set(summary) and set(edges)<=set(summary)
    failures=defaultdict(list);cuts=0;worst=-10**9
    for R,b in g.items():
        q=(R+1)//2
        demand={z for z,c in b.items() if c==4}
        for d in range(q):
            value=sum([0,-2,-4,-1,2][c] for z,c in b.items() if rad(z)>d)
            worst=max(worst,value);cuts+=1
        for mode in ('cut','free','slack','out'):
            for h in [1,2,3]:
                key=R,mode,h;s=summary[key]
                assert s['demand']==len(demand)*2
                def ok(z,y):
                    if dist(z,y)>h:return False
                    if mode=='out':return rad(y)>=rad(z)
                    if mode=='free':return True
                    return rad(y)+int(mode=='slack')>=min(rad(z),q)
                demands=set();supplies=set()
                for z,u,y,j in edges[key]:
                    assert z in demand and 0<=u<2 and 0<=j<cap[b[y]] and ok(z,y)
                    assert (z,u) not in demands and (y,j) not in supplies
                    demands.add((z,u));supplies.add((y,j))
                unpaid=len(demand)*2-len(supplies)
                assert unpaid==s['unpaid']
                # Hall deficiency proves the stated matching is optimal even on failures.
                Z=hall[key];assert len(Z)==s['witnessSites'] and Z<=demand
                Y=set()
                for z in Z:
                    for i in range(z[0]-h,z[0]+h+1):
                        for j in range(z[1]-h,z[1]+h+1):
                            y=i,j
                            if cap[b.get(y,0)] and ok(z,y):Y.add(y)
                assert 2*len(Z)-sum(cap[b[y]] for y in Y)==unpaid
                if unpaid:failures[mode,h].append((R,unpaid))
    print(cuts,'LLRRL inner-half cuts. Largest signed score',worst)
    print(len(summary),'optimal assignments. Paid units',sum(map(len,edges.values())))
    for m in ('cut','slack','free','out'):
        print(m,'one hop misses',len(failures[m,1]),'two hops',failures[m,2],'three hops',failures[m,3])
if __name__=='__main__':
    matching(check('llrrl',1,10**12,2**38))
    check('lrrll',2,2**38,2**34)
    subprocess.run([sys.executable,'-B',str(root/'src/witness.py'),str(root/'lrrll')],check=True)
    subprocess.run([sys.executable,'-B',str(root/'src/excursions.py'),str(root)],check=True)
    subprocess.run([sys.executable,'-B',str(root/'src/forecast.py'),str(root)],check=True)
    print('Passed. Audits the supplied evidence. Full trajectory replay is separate.')
