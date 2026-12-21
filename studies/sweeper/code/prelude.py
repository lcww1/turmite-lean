"""Find the last unequal comparison on the fixed clock shift, before the theorem."""
import csv,sys,gzip,itertools
from join import d,I,E,init,toAtlas,step,save
D=E-I
def run(src):
    a,z=init()
    last={}
    ends={}
    tail=[]
    def expect(key,same,row):
        if not same: ends[key]=row
    with (gzip.open(src,'rt') if str(src).endswith('.gz') else open(src)) as f:
        for t,row in enumerate(itertools.islice(csv.DictReader(f),I)):
            n,x,y,h,c,r=map(int,row.values())
            assert n==t
            X,Y,H=toAtlas(z)
            C=a.get(z[:2],0)
            R=last.get(z[:2],-1)
            view=dict(i=t,blank_clock=t+D,x=x,y=y,h=h,read=c,previous=r,ideal_x=X,ideal_y=Y,ideal_h=H,ideal_read=C,ideal_previous=R)
            tail.append(view)
            expect('position',(x,y)==(X,Y),view)
            expect('heading',h==H,view)
            expect('colour',c==C,view)
            expect('turn',(c in (0,2))==(C in (0,2)),view)
            expect('live_previous',(not C and not c) or (C==c and ((R<0 and r<0) or (R>=0 and r==R+D))),view)
            last[z[:2]]=t
            z=step(a,z)
    assert t==I-1 and toAtlas(z)==(1870,1057,1)
    assert set(ends)=={'live_previous'} and ends['live_previous']['i']==1863
    save('last-failures.csv',[dict(field=k,**v) for k,v in ends.items()])
    for k,v in ends.items():print(k, v['i'], v['blank_clock'])
    a0=max([v['i'] for k,v in ends.items() if k!='live_previous'],default=-1)+1
    b0=max(a0,ends.get('live_previous',{'i':-1})['i']+1)
    save('join-examples.csv',[tail[i] for i in sorted({i+j for i in [a0,b0] for j in range(-2,3) if 0<=i+j<I})])
    print('All events from',a0,D+a0,'Latest nonzero-write history synchronised from',b0,D+b0)
if __name__=='__main__':run(sys.argv[1])
