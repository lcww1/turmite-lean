from replay import replay,VECTORS
from collections import Counter
par=[('LLLLLRLL',12,2),('LLLLRLLL',14,2),('LRRRLLLR',70,1),('LLRRLRLL',156,2)]
def trace(w,h,r):
 f={h:None}
 _,e=replay(w,h+r,f)
 t,A,x,y,d,l,k,b,u,*_=next(a for a in e if a[3]==h and a[4]==0)
 a=f[h].copy()
 z=[]
 for _ in range(e[-1][0]-t):
  n=a.get((x,y),0)
  z.append((x,y,d,n))
  a[x,y]=n+1
  d=(d+(1 if w[n%8]=="R" else -1))%4
  x+=VECTORS[d][0];y+=VECTORS[d][1]
 return t,(l,k,b,u),z+[(x,y,d,0)],f[h],a,[i[:5] for i in e if i[0]>t]
