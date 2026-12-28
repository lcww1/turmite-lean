"""LLRRL record-level counting in literal, unrotated coordinates."""
from collections import Counter,defaultdict
import csv,sys,struct,gzip,io
from pathlib import Path
if not __debug__:raise RuntimeError('assertions required')
ev=Path(__file__).resolve().parents[1]/'evidence'
def norm(f):return max(map(abs,f))
def ends(z):
 x,y=z
 a,b=(((x,y),(x+1,y+1)) if (x+y)%2==0 else ((x+1,y),(x,y+1)))
 if norm(a)<norm(b):a,b=b,a
 assert norm(a)==norm(b)+1
 return a,b
def ports(f):
 x,y=f
 k=(3 if x<=0 else 1) if abs(x)>=abs(y) else (0 if y<=0 else 2)
 v=[(x,y),(x-1,y),(x-1,y-1),(x,y-1)]
 return v[k:]+v[:k]
def right(n):return n//5*2+max(0,min(n%5-2,2))
charge=[0,-2,-4,-1,2]
def summarize(board,f):
 a,b,c,d=[board[z] for z in ports(f)]
 i,j,k,l=[charge[n%5] for n in [a,b,c,d]]
 due=max(i,0)+max(j,0)+min(k,0)+min(l,0)
 shape=4 in (a%5,b%5) and any(n%5 not in (1,2) for n in (c,d))
 opened=max(c,d)>=3
 assert due<=0 or shape
 return due,shape,opened
def data(p):
 with p.open() as f:return [tuple(map(int,r)) for r in list(csv.reader(f))[1:]]
def save(p,rows):
 o=io.StringIO()
 csv.writer(o,lineterminator='\n').writerows(rows)
 if '--write' in sys.argv:p.write_text(o.getvalue())
 assert p.read_text()==o.getvalue(),p
def measure():
 root=Path(sys.argv[1])/'studies'
 base=root/'layer-visits/llrrl'
 rec={t:(r,x,y,d) for r,t,x,y,d,*_ in data(base/'records.csv')}
 ref=defaultdict(Counter)
 for r,x,y,n in data(root/'llrrl-crossings/data/reads.csv'):ref[r][x,y]=n
 grid=defaultdict(dict)
 for a in csv.DictReader((base/'grid.csv').open()):
    r=int(a['R'])
    for x,c in enumerate(a['colours'],-r):grid[r][x,int(a['y'])]=int(c)
 T=10**12
 x,y,d,p,b=struct.unpack('<iiii9216s',(base/'end.bin').read_bytes())
 assert not p
 rec[T]=(36,x,y,d)
 sites=defaultdict(Counter)
 with gzip.open(ev/'sites.csv.gz','rt') as h:
    for line in list(csv.reader(h))[1:]:
        t,x,y,n=map(int,line)
        assert n>0 and not sites[t][x,y]
        sites[t][x,y]=n
 if '--partial' not in sys.argv:assert list(sites)==list(rec)
 out=[['T','R','d','rightAtNext','exteriorLoss','localSum','positive','visible','opened','closed','activeClosed','pass']]
 measures=[['T','R','passing','firstFail','largestVisible','largestClosed','positiveLossCuts','maxLoss','peakMargin']]
 prior=Counter()
 for t,g in sites.items():
    r,x,y,d=rec[t]
    assert sum(g.values())==t and all(g[z]>=n for z,n in prior.items());prior=g
    if t!=T:
       assert len(grid[r])==(2*r+1)**2 and all(g[z]%5==c for z,c in grid[r].items()) and set(g)<=set(grid[r])
       if r<=34:assert g==ref[r]
    else:
       assert all(g[j%96-48,j//96-48]%5==c for j,c in enumerate(b))
    current=(x+(d in (2,3)),y+(d in (1,2)))
    loss=Counter();switch=Counter();owners=set()
    for z,n in g.items():
       f,w=ends(z);j=norm(f)
       assert z in ports(f)[:2] and charge[n%5]==5*right(n)-2*n
       owners.add(f);loss[j]+=charge[n%5];switch[j]+=right(n)
    bills={f:summarize(g,f) for f in owners}
    for f,(_,shape,opened) in bills.items():
       if shape and not opened and f!=current:
          a,u,c,h=ports(f)
          assert min(g[a],g[u])>=4 and min(g[c],g[h])==0
    rows=[]
    for k in range(r):
       L=sum(v for j,v in loss.items() if j>k+1)
       F={f:v for f,v in bills.items() if norm(f)>k+1}
       S={f for f,v in F.items() if v[1]};strict={f for f in S if not F[f][2]}
       signed=sum(v[0] for v in F.values());need=sum(v[0]>0 for v in F.values())
       assert L<=signed<=4*need<=4*len(S)
       Y=switch[k+1]
       rows.append((t,r,k,Y,L,signed,need,len(S),len(S)-len(strict),len(strict),int(current in strict),int(len(S)<=Y)))
    out+=rows
    measures.append([t,r,sum(row[-1] for row in rows),next((row[2] for row in rows if not row[-1]),r),max(row[7] for row in rows),max(row[9] for row in rows),sum(row[4]>0 for row in rows),max(row[4] for row in rows),max(row[7]-row[3] for row in rows)])
 print('LLRRL matched prior cumulative counts',sum(map(len,ref.values())),'sites at',len(ref),'first records.')
 print('Record and terminal tests',len(out)-1,'passing',sum(row[-1] for row in out[1:]))
 for v in measures[:1]+measures[-5:]:print(*v)
 if '--partial' not in sys.argv:
    save(ev/'cuts.csv',out);save(ev/'records.csv',measures)
if __name__=='__main__':measure()
