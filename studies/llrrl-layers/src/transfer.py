"""Compare measured first site records to the three specified criteria."""
from pathlib import Path
from csv import DictReader,writer
import sys
root=Path(sys.argv[1])
def load(path):
 with path.open() as f:
  return [{k:(int(v) if v.lstrip('-').isdigit() else v) for k,v in r.items()} for r in DictReader(f)]
with (root/'transfer.csv').open('w') as out:
 w=writer(out,lineterminator='\n');w.writerow('p,word,R,T,k,Hk,D,positive,margin,positiveMargin,boardFails,cuts,contractFails'.split(','))
 for p,name in enumerate(['RRRLL','RRLLR','RLLRR','LLRRR','LRRRL']):
  data=load(root/f'cuts-{p}.csv')
  faces=load(root/f'faces-{p}.csv')
  if len(sys.argv)>2:
   old=[r for r in load(Path(sys.argv[2])/'records.csv') if r['rule']==name]
   direct=[r for r in faces if r['t']<=2**28]
   assert len(old)==len(direct)
   assert all(all(t[k]==r[k] for k in r) for r,t in zip(direct,old)),p
   print(name,len(old),'Tim rows checked')
  n=b=mx=neg=0;maxR=max(a['R'] for a in data); bad=[];unmatched=[];cf=0
  for R in range(1,maxR+1):
   k=(R+1)//2
   panel=[a for a in data if a['R']==R and a['d']<k]
   assert len(panel)==k
   t=panel[0]['T'];D=max(0,max(a['S'] for a in panel));A=panel[0]['positive'];h=panel[-1]['V']
   assert 2*h*50**k <= 2*49**k*t + (49*D+700)*(50**k-49**k)
   m=2*h-49*D-700
   u=2*h-49*A-700
   f=sum(99*a['S']>R for a in panel)
   g=sum(99*a['C']>40*a['U'] for a in panel)
   cf+=g
   if m<=0:bad.append(R)
   if u<=0:unmatched.append(R)
   mx=max(mx,max(a['S'] for a in panel))
   n+=k;b+=f
   w.writerow([p,panel[0]['word'],R,t,k,h,D,A,m,u,f,k,g])
  print(panel[0]['word'],maxR,'fails',b,'of',n,'max score',mx,'last fails',max(bad,default=0),max(unmatched,default=0),'contractFails',cf,'H,D,A',h,D,A,'margin',m,u)
