"""Extract every physical move in the observed unopened two-pass examples."""
from accounts import *
from compact import read
def main():
 spans=data(ev/'twins.csv')
 starts={i:j+1 for t,i,j,r,a,b,*_ in spans}
 obs=defaultdict(list);cur=None;last=0
 g=Counter()
 for t,x,y,d in read(ev/'prefix.xz'):
    if t in starts:cur=t
    if cur:
        obs[cur].append((t,x,y,d,g[x,y]%5,norm(ends((x,y))[0])))
        if t==starts[cur]:
            cur=None
            if len(obs)==len(starts):break
    g[x,y]+=1
 info=[['r','x','y','first','second','lag','pay1','pay2','switchCountInside','leastRing']]
 moves=[['first','move','x','y','heading','colour','siteRing']]
 paid=set()
 for t,i,j,r,a,b,*_ in spans:
    f=(a,b);z=obs[i];u,v,w,q=ports(f)
    assert len(z)==j-i+2
    for n,(s,x,y,d,c,k) in enumerate(z):
        assert s==i+n
        if n:
            _,p,h,o,l,_=z[n-1]
            assert d==(o+(1 if l in (2,3) else -1))%4 and (x,y)==(p+[0,1,0,-1][d],h+[1,0,-1,0][d])
        if n in (0,1,len(z)-2,len(z)-1):
            assert (x,y)==(u if n in (0,len(z)-2) else v) and c==2+(n>1) and k==r
            assert ((x+(d in (2,3)),y+(d in (1,2)))==f)==(n in (1,len(z)-1))
        else:assert (x,y) not in (u,v)
        moves.append((i,*z[n]))
    h=[m for m in z[2:-2] if m[4] in (2,3)]
    assert all(m[-1]<r for m in h) and len(h)>=2 and h[0][-1]==h[-1][-1]==r-1
    p,q=h[0][0],h[-1][0]
    assert p<q and not {p,q}&paid;paid.update((p,q))
    info.append((r,a,b,i,j,j-i,p,q,len(h),min(m[-1] for m in h)))
 save(ev/'payments.csv',info);save(ev/'passages.csv',moves)
 print('Clear gaps',len(spans),'separate paying switches',len(paid),'lags',[x[5] for x in info[1:]])
if __name__=='__main__':main()
