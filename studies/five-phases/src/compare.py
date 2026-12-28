"""Compare exact occupation counts, without smoothing or aligning profiles."""
import csv,sys,struct,itertools,math,statistics
from pathlib import Path
from collections import Counter, defaultdict
if not __debug__:raise ValueError('run Python without -O')
E=Path(sys.argv[1])
P=range(5)
words=['LLLRR','LLRRL','LRRLL','RRLLL','RLLLR']
top=int(sys.argv[2]) if len(sys.argv)>2 else 38
def rows(file):
    with file.open() as f:
        for a in csv.DictReader(f):yield {k:int(v) for k,v in a.items()}
def write(n,header,body):
    with (E/n).open('w') as h:
        w=csv.writer(h,lineterminator='\n');w.writerow(header.split());w.writerows(body)
def layer(a):
    g=Counter()
    for (x,y),n in a.items():g[max(abs(x),abs(y))]+=n
    return g
def distance(a,b):
    return sum((a-b).values())
def max_tv(table):
    return max((distance(table[p],table[q]),p,q) for p,q in itertools.combinations(P,2))
T=2**top
G={};summaries={}
late=set([1<<j for j in range(28,top+1)]+list(range(1<<32,T+1,1<<32)))
for p in P:
    d=E/f'p{p}'
    data={k:Counter() for k in late}
    for a in rows(d/'faces.csv'):
        t,x,y,v=(a[k] for k in ['T','x','y','visits'])
        if t>T:continue
        assert v>0 and (x+y)%2==0 and (x,y) not in data[t]
        data[t][x,y]=v
    s={a['T']:a for a in rows(d/'summary.csv') if a['T']<=T}
    assert s.keys()==late
    prev=Counter()
    for t in sorted(late):
        u=data[t];a=s[t]
        assert not (prev-u) and sum(u.values())==t
        assert u[0,0]==a['home'] and max(layer(u))<=a['R']+1
        assert a['netLoss']==5*a['right']-2*t
        assert 2*t<=100*a['home']+49*a['netLoss']+700 and a['peak']<=140
        assert a['away']<a['returnMove']<=a['lastHome']<=t
        prev=u
    lines=(E/'control'/f'{p}.txt').read_text().splitlines()
    assert list(map(int,lines[0].split()))==[s[2**30][k] for k in 'x y d right peak away returnMove R'.split()]
    assert {(x,y):n for x,y,n in (map(int,r.split()) for r in lines[1:])}==data[2**30]
    G[p]=data;summaries[p]=s
    print(words[p],s[T])
pairs=[];detail=[];radii=[];lone=[];windows=[];predicted=[]
def compare(label,start,end,earlier=None):
    size=end-start
    u=[G[p][end]-G[p][start] if start else G[p][end] for p in P]
    m=list(map(layer,u))
    assert all(sum(g.values())==size for g in m)
    fr,i,j=max_tv(u);lr,k,l=max_tv(m)
    rmax=max(map(max,m))
    for r in range(rmax+1):
        v=[a[r] for a in m]
        detail.append([label,start,end,r,*v,(max(v)-min(v))/min(v) if min(v)>0 else ''])
    inn=max((max(z)-min(z))/min(z) for z in ([a[r] for a in m] for r in range(13)))
    diffs=[]
    for A in (u,m):
        if earlier is not None:
            old=earlier[int(A is m)]
            diffs.append(max(distance(old[p],A[p]) for p in P)/size)
        else:diffs.append('')
    radii.append([label,start,end,fr/size,i,j,lr/size,k,l,inn,*diffs])
    for p,q in itertools.combinations(P,2):
        by=[]
        for lo,hi in [(0,12),(13,20),(21,64)]:
            by.append(sum(abs(m[p][r]-m[q][r]) for r in range(lo,hi+1))/(2*size))
        val=distance(m[p],m[q])/size;assert math.isclose(sum(by),val,abs_tol=1e-14)
        pairs.append([label,start,end,p,q,distance(u[p],u[q])/size,val,*by])
    if label=='power' and end in [2**28,2**32,2**34,2**36,T] or (label=='half' and end==T):
        print(label,end,'TV face/layer %',round(fr/size*100,8),round(lr/size*100,8),'r<=12 spread %',round(inn*100,5),'within',diffs)
    return u,m
for j in range(28,top+1):
    t=1<<j
    compare('power',0,t)
    if j>28:
        prev=[G[p][t//2] for p in P]
        compare('half',t//2,t,(prev,list(map(layer,prev))))
last=None
for t in range(1<<32,T+1,1<<32):
    last=compare('fixed',t-2**32,t,last)
    windows.append(radii[-1])
for i in [3,6,9,10,11]:
    v=[z[i] for z in windows if z[i]!='']
    print('4G window',i,'median',statistics.median(v),'max',max(v))
# Additional comparison. Train on the unshifted phase alone in the first quarter.
profile=G[0][T//4]
for p in P:
    u=G[p][T]-G[p][T//2]
    v=Counter({z:2*n for z,n in profile.items()})
    l0=layer(v);l1=layer(u)
    err=max(abs(l1[i]-l0[i])/l0[i] for i in range(13))
    predicted.append([p,distance(v,u)/(T//2),distance(l0,l1)/(T//2),err])
print('Template rows',predicted)
write('comparison.csv','mode start end faceTV fp fq layerTV lp lq spread12 faceWithin layerWithin',radii)
write('layer_counts.csv','mode start end layer '+' '.join(words)+' spread',detail)
write('pairwise.csv','mode start end p q faceTV layerTV inner middle far',pairs)
write('template.csv','p faceTV layerTV spread12',predicted)
