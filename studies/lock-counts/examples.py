"""Finite tests of the constructive square proof. No random sampling."""
from check import literal, step, D
def square(n):
    return {(i,j):'R' for i in [2*n+1,2*n+2] for j in [0,1]}
def route(field):
    x=y=d=0
    w=''
    while y>=0:
        c=field.get((x,y),'R')
        w+=c
        assert len(w)<10000
        d=(d+(1 if c=='R' else -1))%4
        a,b=D[d];x+=a;y+=b
    return w
def apply(s,ws):
    for w in ws:
        t,_=step(s,w)
        assert (sum(x+y for x,y in s)-sum(x+y for x,y in t))%2==1
        assert (len(w)==2)==(set(s)^set(t) in ({(0,0),(1,0)},{(0,0),(-1,0)}) and
                              all((s|t)[u]==w[0] for u in set(s)^set(t)))
        s=t
    return s
def switch(s,n):
    gate=(2*n+1,0)
    sq=square(n)
    assert all(s.get(t,'R')=='R' for t in sq)
    plan={(i,0):'L' for i in range(1,2*n+1)}
    wrong=lambda z:sum(c!=plan.get(t,'R') for t,c in z.items())
    field=plan|s
    w=route(field)
    t=step(s,w)[0]
    if wrong(t)<wrong(s):
        ws=[w]+switch(t,n)+[w]
    else:
        assert w==route(plan)
        long=route(field|{gate:'L'})
        assert long==w[:-1]+'LRRRL'
        ws=[w,long] if gate in s else [long,w]
    assert apply(s,ws)=={u:(s|sq)[u] for u in set(s)^set(sq)}
    return ws
def run():
    if not __debug__:raise ValueError('Assertions required')
    wheels=('RRLL','RRLLLL','RRRRLL')
    pair=switch({},2)
    assert list(map(len,pair))==[14,10]
    for wheel in wheels:
        s,tracks=literal(pair,wheel)
        assert s==square(2)
        for tr,suffix in zip(tracks,['NESWS','S']):
            assert ''.join('NESW'[k[2]] for k in tr[1:len(tr)//2+1])=='ENESENESE'+suffix
    print('Figure 1 matches 28 and 20 moves, in order, on three doubled wheels.')
    count=0;longest=0;recursive=0
    for subset in range(128):
        s={};history=[]
        for j in range(7):
            if subset>>j&1:
                part=switch(s,j);history+=part;s=apply(s,part)
        for n in range(7):
            part=switch(s,n);expected=apply(s,part)
            longest=max(longest,len(part));recursive+=len(part)>2
            for wheel in wheels:
                assert literal(history+part,wheel)[0]==expected
            count+=1
    print(count,'square toggles from 128 backgrounds, each on three wheels.')
    print(recursive,'recursive cases, maximum number of laps',longest)
if __name__=='__main__':run()
