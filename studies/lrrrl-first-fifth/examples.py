"""Independent complete-run check of the infinite families and boundary cases."""
from collections import deque
from functools import cache

@cache
def move(t, j):
    a, e, u = list(t), [0]*4, [0]*4
    first = fifth = 0
    inside = False
    while True:
        v = a[j]
        a[j] += 1
        left = "LRRRL"[v%5] == "L"
        if inside:
            first |= int(v==0) << j
            fifth |= int(v==4) << j
        elif not left:
            u[j] += 1
        inside ^= left
        if not inside:
            return tuple(a), tuple(e), tuple(u), first, fifth
        e[j] += 1
        j = (j+1)%4
        assert sum(e) <= 4

zero = (0,)*4
def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))

def run(w,t=zero):
    e=u=zero
    a=b=0
    for ch in w:
        t,x,y,p,q=move(t,int(ch))
        e,u,a,b=plus(e,x),plus(u,y),a|p,b|q
    return t,e,u,a,b

caps={"A":(5,1,1,1), "B":(5,1,1,1), "D":(2,)*4}
def families():
    for f,head,loop,tail in [('A','000000001','1023','122323'),
                             ('B','0001302','1230','00011323'),
                             ('D','000132','0123','10123322')]:
        a=run(head)[0]
        b,x,y,_,_=run(loop,a)
        assert b==plus(a,(5,)*4) and x==(4,)*4 and y==zero
        print(f,head,loop,tail,'at',a)
        for k in (1,2,3,20):
            t,e,u,_,_=run(head+loop*(k-1)+tail)
            n=5*k+1
            assert t==(n+5*(f!='D'),n,n,n)
            v=4*k
            assert e==dict(A=(v,v-1),B=(v-1,v),D=(v-1,v-2))[f]*2
            assert u==caps[f]

def score(f,a,b):
    if f=='A':return b>>2&1
    return (a&10).bit_count()+(b&1 if f=='B' else 0)

def explore(f,cap,change):
    root=zero,zero,0,0
    q=deque([root])
    words={root:''}
    finals=set()
    i=2 if f=='A' else 0
    while q:
        t,u,d,z=state=q.popleft()
        if (all(v in (6,11) for v in t)
            and (f!='A' or t[2]==11 or change=='count')
            and (f=='D' or d==dict(A=1,B=3)[f] or change=='delta')):
            finals.add(z)
            if z!=int(f!='A'):
                w=words[state]
                n,e,U,a,b=run(w)
                assert t==tuple(k if k<10 else 10+k%5 for k in n) and all(k>=6 and k%5==1 for k in n)
                assert U==u and d==(e[i]-e[i-1])%4 and score(f,a,b)==z
                print(f,change,'counterexample',w,n,e,u,'score',z)
                return u
        for j in range(4):
            v,x,y,a,b=move(t,j)
            r=plus(u,y)
            if any(l>h for l,h in zip(r,cap)):continue
            v=tuple(k if k<15 else k-5 for k in v)
            h=v,r,(d+x[i]-x[i-1])%4,z+score(f,a,b)
            if h not in words:
                words[h]=words[state]+str(j)
                q.append(h)
    print(f,change,'closure',len(words),sorted(finals))
    assert finals=={int(f!='A')}

if __name__=='__main__':
    families()
    for f,c in caps.items():
        explore(f,c,'original')
        if f=='A': explore(f,c,'count')
        if f!='D': explore(f,c,'delta')
        for i in range(4):
            explore(f,tuple(k+(j==i) for j,k in enumerate(c)),'raise'+str(i))
    # The nine rectangles cover all pairs with sum at most eight.
    for j in range(9):
        assert explore('A',(j,1,8-j,1),'pool8-'+str(j)) is None
    for j in range(10):
        v=explore('A',(j,1,9-j,1),'pool9-'+str(j))
        assert v[0]==j and v[2]==9-j
