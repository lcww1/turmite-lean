from probe import *
def plus(p,d,n=1):return p[0]+n*d[0],p[1]+n*d[1]
def shift(s,d,n=1):return {plus(p,d,n) for p in s}
def run(b,p,h,t):
 s=set()
 for _ in range(t):
  s.add(p);p,h=move(b,p,h)
 return s,p,h
def start(row,j,n=64):
 i,t,dy,b=row
 b=b.copy();k=alignment(t,dy,b.copy())
 u=t+(j-k)%104+104*n
 a,p,h=run(b,(0,0),0,u)
 assert p not in a and p not in b
 return u,(2,dy),b,p,h
assert max(x for (x,y),h,c in W)-min(x for (x,y),h,c in W)<20
fresh=[j for j,(p,h,c) in enumerate(W) if not any(q==plus(p,(2,2),a) and (a>0 or i<j) for i,(q,_,_) in enumerate(W) for a in range(10))]
