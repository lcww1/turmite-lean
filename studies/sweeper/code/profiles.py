"""Exact finite profiles from consecutive visits in Tim's prepared walk.
Each row is one cut, before the read. No initial plant counts as a write.
"""
import sys,gzip,csv
from heapq import heappush,heappop
from join import init,step,save,d,E,I
def length(n):
    return 24*n+(958,1082,922)[n%3]
def top(n):
    return (387,383,383)[n%3]
def cuts(N):
    a,z=init()
    last={};pos=[];end=[]
    for n in range(N+17):
        for _ in range(length(n)):
            p=z[:2];c=a.get(p,0);t=len(pos)
            if p in last and c:end[last[p]]=t
            pos.append(p)
            end.append(0)
            last[p]=t
            z=step(a,z)
    byEnd=set(end)-{0}
    hs=[[] for _ in range(6)]
    L=t=0
    for n in range(N+1):
        m=2+2*n
        for j in range(length(n)):
            x,y=pos[t]
            z=y-29+n
            v=[x+y,x-y,-x+y,-x-y,0,0]
            r=[]
            for q,w in zip(hs,v):
                while q and q[0][1]<t:heappop(q)
                r.append(-q[0][0]-w if q else 0)
            R=max(r[:4])
            G=r[4]
            if j<top(n):stage='start'
            elif j<top(n)+20*n:stage='down'
            elif j<top(n)+20*n+216:stage='bottom'
            elif j<top(n)+24*n+216:stage='up'
            else:stage='finish'
            yield dict(n=n,phase=n%3,t=t,offset=j,stage=stage,x=x+3*n,z=z,L=L,R=R,G=G,delay=r[5]-t if L else 0,Loffset=L-2*m-2*z,Roffset=R-max(z,m-1-z),Goff=G-72*n)
            if readTime := end[t]:
                v[4:]=[readTime-t,readTime]
                for q,w in zip(hs,v):
                    heappush(q,(-w,readTime))
                L+=1
            if t in byEnd:L-=1
            t+=1
def run(N):
    stats=[]
    rows=[]
    for s in cuts(N):
        n=s['n'];j=s['offset']
        if j==0:
            info={k:s[k] for k in ('n','phase','t')}
            stats.append(info)
        for k in ['L','R','G','delay','Loffset','Roffset','Goff']:
            for label,sign in [('lo',1),('hi',-1)]:
                key=k+'_'+label
                if j==0 or sign*s[k]<sign*info[key]:
                    info[key]=s[k]
                    info[key+'_at']=j
        if (105<=n<=113 or 45<=n<=50 or n<=2):rows.append(s)
    save('cycle-extrema.csv',stats)
    with gzip.open(d/'cut-profiles.csv.gz','wt') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader();w.writerows(rows)
if __name__=='__main__':run(int(sys.argv[1]))
