"""From the original seed including the fifth mark, without jumping to the encounter."""
from csv import DictReader
from probe import samples,check
def walk(seed,m,time):
 x=y=0;u,v=0,1
 ink=set(seed);assert m not in ink
 ink.add(m);hit=None
 for t in range(time):
  if t:assert x>0
  p=x,y
  if hit is None and p==m:hit=t
  if p in ink:
   ink.remove(p);u,v=-v,u
  else:
   ink.add(p);u,v=v,-u
  x+=u;y+=v
 return hit,x,y
if __name__=='__main__':
 check()
 allrows=list(DictReader(open('certified.csv')))
 assert len(allrows)==1496
 data=list(samples())
 seen=set()
 for row in allrows:
  i,j,t,x,y,end,xx,yy,dx,dy=[int(row[a]) for a in 'row phase read mx my handoff x y dx dy'.split()]
  assert (i,j) not in seen
  seen.add((i,j))
  _,_,h,b=data[i-1]
  west=row['outcome']=='return'
  assert west==(dx<0)
  result=walk(b,(x+2,y+h),end+(208 if west else 104))
  assert result==(t+104,xx+2+(dx if west else 0),yy+h+(dy if west else 0)),(i,j,result)
 print('Literal next-lap handoffs verified:',len(seen))
