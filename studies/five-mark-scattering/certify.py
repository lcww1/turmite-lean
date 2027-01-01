"""A literal two-colour ant. All coordinates and times are integers."""
from plans import *
import csv
def ray(A,B,d):
 # Return True if (A + N*d) misses B. Both coordinates of d have size two.
 if not A or not B:return True
 a,b=d
 start=min(x*a for x,y in A)
 if start>max(x*a for x,y in B):return True
 # A point is identified by x and the transverse coordinate.
 top={}
 for x,y in B:
  k=(x%2,a*y-b*x)
  top[k]=max(a*x,top.get(k,a*x))
 return all(top.get((x%2,a*y-b*x),a*x-1)<a*x for x,y in A)
def cone(A,B,d,e):
 # Does A + N*d + N*e miss B?
 if d==e:return ray(A,B,d)
 if d==plus((0,0),e,-1):return ray(A,B,d) and ray(A,B,e)
 # Independent vectors. Cramer's rule for nonnegative integer coefficients.
 det=d[0]*e[1]-d[1]*e[0]
 assert det!=0
 for x,y in A:
  for u,v in B:
   s=(u-x)*e[1]-(v-y)*e[0]; t=d[0]*(v-y)-d[1]*(u-x)
   if s%det==0 and t%det==0 and s//det>=0 and t//det>=0:return False
 return True
def certify(row,j,n=64):
 i,t,dy,seed=row
 u,d,b,m,h=start(row,j,n)
 # No future marker is in the prelude, incoming lap, or initial seed.
 z=seed.copy();a,q,g=run(z,(0,0),0,u)
 assert (q,g,z)==(m,h,b) and min(x for x,y in a if (x,y)!=(0,0))>0
 assert ray({m},a|seed,d)
 f=b.copy();A,q,g=run(f,m,h,104)
 assert (q,g)==(plus(m,d),h) and min(x for x,y in A)>0
 delta=shift(f,d,-1)^b
 assert ray(A,delta,d) and ray({plus(m,d)},A,d)
 b.add(m);p=m;S=set()
 for k in range(150000):
  if p[0]==0 or p[0]>=500:break
  S.add(p);p,h=move(b,p,h)
 else:raise AssertionError('no handoff')
 assert min(x for x,y in S)>0 and ray(S,delta,d)
 f=b.copy();T,q,g=run(f,p,h,104)
 e=plus(q,p,-1)
 assert abs(e[0])==abs(e[1])==2 and g==h
 assert ray(T,shift(f,e,-1)^b,e)
 assert cone(T,delta,d,e)
 if p[0]==0:
  assert e[0]==-2 and min(x for x,y in T)>-2
  return [i,j,u,*m,'return',u+k,*p,*e]
 assert e[0]==2 and min(x for x,y in T)>0
 return [i,j,u,*m,'east',u+k,*p,*e]
if __name__=='__main__':
 from collections import Counter
 assert len(fresh)==22
 counts=Counter()
 with open('certified.csv','w') as f:
  out=csv.writer(f,lineterminator='\n')
  out.writerow('row phase read mx my outcome handoff x y dx dy'.split())
  for row in samples():
   for j in fresh:
    try:z=certify(row,j)
    except AssertionError:
     print('failed',row[0],j,flush=True);raise
    counts[z[5]]+=1
    out.writerow(z)
   if row[0]%5==0:print(row[0],counts,flush=True)
 assert counts==Counter(east=1052, **{"return":444})
 print(counts)
