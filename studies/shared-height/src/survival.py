"""Test hypotheses of West.transfer, using full boundary logs."""
from pathlib import Path
from collections import defaultdict,Counter
import csv,struct,sys,io
if not __debug__:raise RuntimeError("Enable assertions")
E=Path(__file__).resolve().parents[1]/'evidence'
hist=Path(sys.argv[1])/'studies/west-returns/evidence'
w=hist/'west';prior=hist/'lrrll';l=E/'lrrll'
base=Path(sys.argv[1])/'studies'
three=base/'return-costs/evidence/lrrll'
twelve=base/'home-trips/evidence/lrrll'
six=base/'completed-trips/evidence/lrrll'
def rows(p):
 with p.open() as f:return list(csv.DictReader(f))
def ints(p):return [tuple(map(int,r.values())) for r in rows(p)]
for tag in ['records','grid','layers']:
 saved=rows(w/(tag+'.csv'))
 for d in [base/'layer-visits/lrrll',base/'five-phases/evidence/lrrll']:
    ref=rows(d/(tag+'.csv'))
    if ref:assert all(r in saved for r in ref),(d,tag)
def record(p):return {r[0]:r[1:5] for r in ints(p/'records.csv')}
recs={**record(w),**record(prior),**record(three),**record(six),**record(twelve),**record(l)}
g=defaultdict(dict);allrows=[]
for p in (w,prior,three,six,twelve,l):
 a=ints(p/'edge.csv')
 j=0
 for t,m,h,b,c in ints(p/'rare.csv'):
    assert c>=b and (h or c>b)
    assert all(t<i<=t+m for i,*_ in a[j:j+h])
    j+=h
 assert j==len(a)
 allrows+=a
 for row in rows(p/'grid.csv'):
    r=int(row['R'])
    for x,c in enumerate(row['colours'],-r):g[r][x,int(row['y'])]=int(c)
assert all(x[0]<y[0] for x,y in zip(allrows,allrows[1:]))
def blank(r):
 return all(g[r][-r,v]==0 for v in range(-r,r+1))
rmax=max(recs)
histo=Counter()
out=io.StringIO();f=csv.writer(out,lineterminator='\n')
f.writerow('R landing prepared nextLanding firstExtra lastExtra extraCells topMove upperMove untouchedMoves'.split())
for r in range(32,rmax+1):
 t,x,y,d=recs[r];n=r-26;s=t+4*n+2
 assert (x,y,d)==(-r,r-21,3) and blank(r)
 assert all(g[r][x+1,y-i] in (1,2) for i in range(1,2*n+1))
 assert g[r][x+1,y-2*n-1]==0
 seq=[a[:5] for a in allrows if a[1]==x and t<a[0]<=s]
 assert seq==[(t+4*(i//2)+i%2+1,x,y-i,3-i%2,0) for i in range(2*n+2)],(r,seq)
 a=y-2*n-2
 if r==53:
    # The second pass invalidates the one-extra-pass assumption for the
    # still open transition. Check each read and the actual column instead.
    hits=[z[:5] for z in allrows if z[1]==x and z[0]>s]
    assert hits[:100]==[(start+4*(i//2)+i%2,x,-22+i,3-3*(i%2),ink)
        for start,ink in [(8016328927034,1),(13477354072662,2)] for i in range(50)]
    before={i:int(-23<=i<=32)+int(-22<=i<=27) for i in range(-64,64)}
    def check(path,col):
        b=path.read_bytes()[16:]
        assert [b[(v+64)*128+x+64] for v in range(-64,64)]==[col[v] for v in range(-64,64)]
    check(twelve/'end.bin',before)
    check(l/'block-13477353406464.bin',before)
    phase={i:before[i]+int(-22<=i<=27) for i in before}
    check(l/'block-13477353406464-end.bin',phase)
    for move,xx,v,direction,old in hits[100:]:
        assert phase[v]==old
        phase[v]=(old+1)%5
    if (l/'end.bin').exists():check(l/'end.bin',phase)
    print('Second pass',hits[50][0],hits[99][0],'later column reads',len(hits)-100)
    print('Protected cells still turning left',sum(phase[i] not in (1,2) for i in range(-22,28)))
    break
 u=recs[r+1][0]
 h=[z[:5] for z in allrows if s<z[0]<=u and z[1]==x]
 assert h[-2:]==[(u-1,x,y,3,1),(u,x,y+1,0,0)]
 e=h[:-2];col=Counter(z[2] for z in e)
 assert all(a<v<y and count==1 for v,count in col.items()) and all(z[4]==1 for z in e)
 assert g[r+1][x,y+1]==1 and g[r+1][x,y]==2 and g[r+1][x,a]==0
 assert all(g[r+1][x,v]==1+col[v] for v in range(a+1,y))
 if e:
    assert e==[(e[0][0]+4*(i//2)+i%2,x,31-r+i,3-3*(i%2),1) for i in range(2*(r-28))],(r,e)
    print(r,'ascending',min(col),max(col),'starts',e[0][0]-u)
 histo[bool(e)]+=1
 f.writerow([r,t,s,u,e[0][0] if e else '',e[-1][0] if e else '',len(e),u-1,u,h[0][0]-s-1])
print('Transitions',sum(histo.values()),'clean',histo[False],'one extra pass',histo[True])
dest=E/'survival.csv'
if '--write' in sys.argv:dest.write_text(out.getvalue())
else:assert dest.read_text()==out.getvalue()
