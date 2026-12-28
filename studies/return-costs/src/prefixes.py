"""All-prefix colour test for LLRRL, using monotone retirement of inner rings."""
from accounts import *
from functools import lru_cache
def audit(path,out):
 Y=[0]*49;V=[0]*49;L=[0]*49;H=[0]*49
 g=Counter();seen=set();score={}
 worst=[None]*49;bad=[0]*49;positive=[0]*49;changes=[0]*49
 first=[0]*49;failure=[0]*49;worstL=[0]*49
 start=1;stop=0;num=0;held=[0]*49
 details={};pairs={};twins={};new=[];prior=None
 def observe(k,t):
    s=V[k];u=Y[k];gap=s-u
    changes[k]+=1
    assert 17*s<=2*u,(k,t,s,u)
    if gap>0:
        if not failure[k]:failure[k]=t
        bad[k]+=1
    if L[k]>0:positive[k]+=1
    if s and (worst[k] is None or s*worst[k][1]>u*worst[k][0]):
        worst[k]=(s,u,t)
    if H[k]>held[k]:held[k]=H[k]
    if L[k]>worstL[k]:worstL[k]=L[k]
 @lru_cache(None)
 def local(z):
    a,b=ends(z);return a,b,norm(a)
 @lru_cache(None)
 def frame(f):return ports(f)
 with gzip.open(path,'rt') as h:
    next(h)
    for line in h:
        t,x,y,d,c,r,w=map(int,line.split(','))
        z=x,y
        far,near,rad=local(z)
        assert r==rad and t>stop and g[z]%5==c and r>=start
        stop=t;num+=1
        f=(x+(d in (2,3)),y+(d in (1,2)))
        assert f in (far,near) and w==norm(f)
        other=near if f==far else far
        jump=c in (2,3)
        after=other if jump else f
        if jump and g[z] in (2,3):
            if prior is not None:
                a,b,i,v,fg,p=prior
                if a+1==t and i==g[z] and fg==f and v!=f and f!=(0,0) and [b,z]==frame(f)[:2]:
                    if i==2:pairs[f]=a
                    elif f in pairs:twins[f]=(pairs[f],a)
            prior=t,z,g[z],f,after,r
        if jump:Y[r]+=1
        g[z]+=1;seen.add(far)
        Ldelta=3 if jump else -2
        # Any terminal face whose classification changed is incident to z.
        for i,u in ((r,far),(r-1,near)):
            if i<start or u not in seen:continue
            a,b,e,h=frame(u)
            va,vb,ve,vh=g[a],g[b],g[e],g[h]
            s=(va%5==4 or vb%5==4) and (ve%5 not in (1,2) or vh%5 not in (1,2))
            closed=s and ve<3 and vh<3
            old,was=score.get(u,(False,False));score[u]=s,closed
            if closed and after!=u:
                assert u in twins and min(va,vb)>=4 and min(ve,vh)==0,(t,u,va,vb,ve,vh)
                if u not in details:
                    details[u]=(t,*twins[u],i,*u,va,vb,ve,vh)
            if old!=s or was!=closed:
                for k in range(start,i):
                    V[k]+=s-old;H[k]+=closed-was
        for k in range(start,r):
            L[k]+=Ldelta
            observe(k,t)
        if jump:observe(r,t)
        while start<22 and Y[start]>=20000:
            first[start]=t;start+=1
 with gzip.open(ev/'sites.csv.gz','rt') as q:
    full=Counter()
    for row in csv.DictReader(q):
        if int(row['T'])==10**12:full[int(row['x']),int(row['y'])]=int(row['visits'])
 assert start==22 and 17*len({ends(z)[0] for z in full})<2*20000
 assert {z:n for z,n in g.items() if norm(ends(z)[0])>=22}=={z:n for z,n in full.items() if norm(ends(z)[0])>=22}
 assert max(norm(ends(z)[0]) for z in full)<=37
 for k in range(start,38):
    assert sum(charge[n%5] for z,n in full.items() if norm(ends(z)[0])>k)==L[k]
    assert sum(right(n) for z,n in full.items() if norm(ends(z)[0])==k)==Y[k]
    assert V[k]==sum(summarize(full,f)[1] for f in {ends(z)[0] for z in full} if norm(f)>k)
 rows=[['d','retiredAt','events','visibleAtPeakRatio','atY','time','failedUpdates','firstFail','positiveLossUpdates','maxLoss','peakClosed']]
 for k in range(1,38):
    rows.append([k-1,first[k],changes[k],*(worst[k] or (0,0,0)),bad[k],failure[k],positive[k],worstL[k],held[k]])
 print('Events',num,'last event',stop,'owners at 1T',len({ends(z)[0] for z in full}),'first 21 saturated by',max(first))
 print('Updates',sum(changes),'failures',sum(bad),'positive loss',sum(positive),'peak closed',max(held))
 assert worst[1]==(6,51,324)
 print('Peak ratios',sorted((row[3]/max(1,row[4]),row[0],row[3],row[4],row[5]) for row in rows[1:])[-4:])
 print('Unopened completed shapes',len(details),'first',sorted(details.values())[:3])
 save(out/'chronology.csv',rows)
 save(out/'twins.csv',[['T','firstA','secondA','r','fx','fy','readsA','readsB','readsC','readsD']]+sorted(details.values()))
if __name__=='__main__':audit(Path(sys.argv[1]),ev)
