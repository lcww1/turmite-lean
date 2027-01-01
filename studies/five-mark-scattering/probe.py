from csv import reader
D=[(0,1),(1,0),(0,-1),(-1,0)]
K={(0,6),(1,5),(0,5),(2,4),(0,4),(2,3),(-1,3),(1,2),(-1,2),(1,1),(2,0),(1,0),(0,0)}
def move(b,p,h):
 h=(h+(-1 if p in b else 1))%4
 if p in b:b.remove(p)
 else:b.add(p)
 dx,dy=D[h];return (p[0]+dx,p[1]+dy),h
def samples():
 for i,row in enumerate(list(reader(open('east.csv')))[1:],1):
  t,_,dy,_,*a=map(int,row)
  yield i,t,dy,set(zip(a[::2],a[1::2]))
def template():
 b=K.copy();p=(0,0);h=1;poses=[]
 for _ in range(104):
  poses.append((p,h,p in b));p,h=move(b,p,h)
 assert (p,h)==((2,2),1)
 return poses
W=template()
def alignment(t,dy,b):
 p=(0,0);h=0;rot=int(dy<0);bits=[]
 for i in range(t+104):
  if i:assert p[0]>0
  if i>=t:bits.append(((h-rot)%4,p in b))
  p,h=move(b,p,h)
 return next(k for k in range(104) if bits==[(h,c) for _,h,c in W[k:]+W[:k]])
def check():
 for i,t,dy,b in samples():
  k=alignment(t,dy,b.copy())
  if i==3:
   for m in [(128,129),(130,131)]:
    p=(0,0);h=0;s=b|{m};seen=set();hit=None
    for j in range(100000):
     if j and p[0]==0:break
     if p==m and hit is None:hit=j
     p,h=move(s,p,h)
    print(m,hit,'phase',(k+hit-t)%104,'return',j,p)
    assert (hit,j,p)==(6495+(m[0]-128)*52,62027+(m[0]-128)*104,(0,71))
if __name__=='__main__':check()
