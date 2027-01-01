"""Exact finite checks of the tree edges. Python 3.9+ with assertions.
check.py is the unchanged coming-home checker at commit 4715828.
"""
from check import upper, step, literal
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError('Run without -O')
def turnword(moves):
    D='NESW'
    return ''.join({1:'R',3:'L'}[(D.index(y)-D.index(x))%4] for x,y in zip('N'+moves,moves))
def make(n,t):
    start='ENES'*(2*n)+'EN'*(2*t)+'E'
    end='S'+'ES'*(2*t)
    return turnword(start+'NESW'+end),turnword(start+end)
def square(i,t):
    return {(4*i+2*t+1+dx,2*t+dy):'R' for dx in (0,1) for dy in (0,1)}
def add(s,i,t):
    a,b=make(i,t)
    assert (len(a),len(b))==(8*i+8*t+6,8*i+8*t+2)
    m,x,c=upper(s,a)
    u,y,d=upper(m,b)
    assert c[0]+c[1]==len(a)-1 and d==(1,0)
    assert sum(c)+sum(d)==8*i+8*t+6
    assert x==y==4*i+4*t+1
    assert not set(square(i,t)).intersection(s)
    assert u=={**s,**square(i,t)}
    assert step(s,a)==(m,x) and step(m,b)==(u,y)
    # joint forward/reverse mass with the initial weight included
    _,_,h=upper(u,b)
    _,_,j=upper(m,a)
    assert (c[0]+d[0],c[1]+d[1])==(4+h[0]+j[0],h[1]+j[1])
    return u,[a,b]
def tree(B,H,depth):
    states={};per=Counter();num=0
    def rec(s,path,letters):
        nonlocal num
        assert tuple(sorted(s)) not in states
        states[tuple(sorted(s))]=letters
        k=len(letters)
        per[k]+=1
        assert len(s)==4*k
        if k==depth:
            for wheel in ('RRLL','RRLLLL','RRRRLL'):
                z,_=literal(path,wheel)
                assert z==s
                z,_=literal(path+path[::-1],wheel)
                assert z=={}
                num+=2
            return
        i,r=divmod(k,H)
        for j in range(1,B+1):
            t=(H-1-r)*B+j
            u,w=add(s,i,t)
            rec(u,path+w,letters+(j,))
    rec({},[],())
    assert all(per[k]==B**k for k in range(depth+1))
    print('B H depth',B,H,depth,'distinct states',len(states),'edges',len(states)-1,'literal histories',num)
def simple():
    for i in range(5):
        for b in (2,4,6,12,20):
            for k in range(2):
                # old squares may be anywhere above the access road in earlier strips
                s={z:r for j in range(i) for z,r in square(j,1+(k+3*j)%8).items()}
                # same-strip prior selections lie strictly higher
                for t in (b//2+1,b//2+4):s.update(square(i,t))
                add(s,i,b//2)
    for t in (1,4096,16384):
        add({},0,t)
    print("50 extra obstacles and three root choices including t=16384 passed")
def main():
    simple()
    tree(3,1,5)
    for n,t in product([0,1,2,5,12,40,100],[1,2,4,9,40,81,250,416]):
        s={k:v for j in range(n) for k,v in square(j,1+j%3).items()}
        add(s,n,t)
    print('56 longer prescriptions passed')
if __name__=='__main__':main()
