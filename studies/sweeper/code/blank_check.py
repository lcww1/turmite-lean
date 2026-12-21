"""Cross-check with a complete physical suffix and exact previous departures."""
import gzip,csv,sys
from heapq import heappush,heappop
from join import init,E,I,step,toAtlas,d,save
from profiles import length,cuts
from envelope import target
from shape import cert,stages,region

D=E-I
def compare(fn):
    a,z=init()
    last={}
    opens={};closes=set();plants=[]
    snapshots=[]
    with (gzip.open(fn,'rt') if str(fn).endswith('.gz') else open(fn)) as f:
        for t,r in enumerate(csv.DictReader(f)):
            i,x,y,h,c,old=map(int,r.values())
            assert t==i and (x,y,h,c)==(*toAtlas(z),a.get(z[:2],0))
            prev=last.get((x,y))
            if prev is not None:assert old==D+prev
            else:assert old<D
            if c:
                assert 0<=old<D+t
                if prev is None:plants.append(dict(t=t,x=x,y=y,colour=c,blank_departure=old,blank_gap=D+t-old))
                opens.setdefault(max(0,old-D+1),[]).append((t,x,y,D+t-old))
                closes.add(t)
            snapshots.append((x,y,h,c))
            last[x,y]=t
            z=step(a,z)
    assert len(snapshots)==sum(length(n) for n in range(167))==497614
    assert len(plants)==167 and plants[-1]['t']==1863
    save('planted-reads.csv',plants)
    print('Blank and prepared events',len(snapshots),'first nonzero plants',len(plants),'last',plants[-1])
    # At every cut, include all first-time reads with nonzero colours. Their
    # actual writers predate the shift. No planted writer enters the ideal count.
    queues=[[] for i in range(5)]
    live=0
    lastdiff={}
    samples=[]
    checked=0
    slots=[cert(q+60) for q in range(3)]
    for v in cuts(150):
        t=v['t'];n=v['n'];q=n%3
        x,y,h,c=snapshots[t]
        for b,X,Y,g in opens.get(t,[]):
            for heap,w in zip(queues,[X+Y,X-Y,-X+Y,-X-Y,g]):
                heappush(heap,(-w,b))
            live+=1
        if t-1 in closes:live-=1
        maxima=[]
        for heap,w in zip(queues,[x+y,x-y,-x+y,-x-y,0]):
            while heap and heap[0][1]<t:heappop(heap)
            maxima.append(-heap[0][0]-w)
        L=live;R=max(maxima[:4]);G=maxima[-1]
        assert live==v['L']+(sum(1 for u in plants if u['t']>=t) if t<=1863 else 0)
        for key,value in zip(['L','R','G'],[L,R,G]):
            if value!=v[key]:lastdiff[key]=(t,value,v[key])
        if t<=1865 or v['offset']==0:
            samples.append(dict(t=t,clock=D+t,n=n,offset=v['offset'],live=L,ideal_live=v['L'],radius=R,ideal_radius=v['R'],gap=G,ideal_gap=v['G']))
        if n>=60:
            if v['offset']==0:word=iter(stages(n))
            st,j,r,U,V,H,C=next(word)
            assert toAtlas((U-3*n,29-n+V,H))==(x,y,h) and C==c
            band=region(n,j,st)
            j0={'T':0,'B':n,'M':j}[band]
            ell,aa,bb,X,Z,C,delta,H=slots[q][band,st,j-j0,r]
            assert L==4*n+4*j0+ell and R==max(2*j0+aa,2*n-2*j0+bb)
            assert G==next(g.at(n) for l,u,g in target(q) if l.at(n)<=v['offset']<u.at(n))
            checked+=1
    assert max(k[0] for k in lastdiff.values())==1863 and checked==319138
    print('Last differing cut, physical and prepared values',lastdiff)
    print('All three physical predictions verified on',checked,'cuts')
    save('onset.csv',samples)
if __name__=='__main__':compare(sys.argv[1])
