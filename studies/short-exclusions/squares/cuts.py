from survey import trace,par
from itertools import product,groupby
def find(w,h,r):
 t,(l,k,b,u),z,f,a,_=trace(w,h,r)
 L,R,B,T=box=(l-r,k+r,b-r,u+r)
 # minimal square margin
 m=max(min(x-L,R-x,y-B,T-y) for x,y,*_ in z)+1
 jl,jr,jb,jt=J=(L+m,R-m,B+m,T-m)
 cells={p[:2] for p in z}
 cand=[]
 for side in range(4):
  d=side//2
  lo,hi=(jl,jr) if not d else (jb,jt)
  subset=[(i,p) for i,p in enumerate(z) if (p[1]>jt,p[1]<jb,p[0]>jr,p[0]<jl)[side]]
  hits=[]
  for c in sorted(range(lo,hi+2-2*r),key=lambda n:abs(n+r)):
   runs=[]
   for i,p in subset:
    if c<=p[d]<c+2*r:
     if not runs or runs[-1][1]!=i:runs.append([i,i+1])
     else:runs[-1][1]+=1
   if not runs or any(i==0 or j>=len(z) or z[i][2]!=z[j][2] or abs(z[i][d]-z[j][d])!=2*r or z[i][1-d]!=z[j][1-d] for i,j in runs):continue
   hits.append(c)
  cand.append(hits)
 print(w,t,h,'margin',m,box,J,list(map(len,cand)),flush=True)
 for cuts in product(*cand):
  def coords(x,y):return cuts[0 if y>jt else 1],cuts[2 if x>jr else 3]
  def role(p):
   x,y=p[:2];cx,cy=coords(x,y)
   if cx<=x<cx+2*r:return 'h',y>=cy+2*r,p[2]==1
   if cy<=y<cy+2*r:return 'v',x>=cx+2*r,p[2]==0
   return 'f',x>=cx+2*r,y>=cy+2*r
  P=set(cells);queue=sorted(P)
  for x,y in queue:
   cx,cy=coords(x,y)
   fail=False
   for X,Y in product([x+s for s in (-r,r) if (x<cx+2*r if s<0 else x>=cx)],[y+s for s in (-r,r) if (y<cy+2*r if s<0 else y>=cy)]):
    if a.get((X,Y),0)!=f.get((x,y),0): fail=True;break
    if L<=X<=R and B<=Y<=T and (X,Y) not in P:
     P.add((X,Y));queue.append((X,Y))
   if fail:break
  else:
   parts=[];i=0
   while i<len(z)-1:
    s=role(z[i])
    j=i+1
    while j<len(z)-1 and (role(z[j])==s if s[0]=='f' else role(z[j])[:2]==s[:2]):j+=1
    parts.append((i,j,s))
    i=j
   print('found',cuts,len(P),len(parts),[j-i for i,j,_ in parts],flush=True)
   return (w,t,z,f,box,J,cuts,m,r,P,parts)
