from collections import deque,defaultdict
from functools import cache
@cache
def visit(t,j):
    q=list(t)
    e=[0]*4
    a=0
    mode=False
    while True:
        v=q[j]
        if mode and v==5:a|=1<<j
        q[j]=v+1 if v<11 else 7
        mode^=v%5 in (0,4)
        if not mode:break
        e[j]+=1
        j=(j+1)%4
    return tuple(q),tuple(e),a&5

def run(caps):
    Q=[((0,)*4,(0,)*4,0,0,0)]
    reached=set(Q)
    targets=defaultdict(set)
    for t,u,d,r,s in Q:
        if all(k in (6,11) for k in t):
            targets[t,d,r].add(s)
        for j in range(4):
            v,e,m=visit(t,j)
            w=u
            if not any(e):
                if u[j]>=caps[j]:continue
                w=tuple(l+(k==j) for k,l in enumerate(u))
            z=v,w,(d+e[0]-e[3])%4,(r+e[2]-e[1])%4,s|m
            if z not in reached:
                reached.add(z)
                Q.append(z)
    print('caps',caps,len(Q))
    for k,v in sorted(targets.items()):
        t,d,r=k
        if (d,r)==((3,3) if caps[1] else (1,1)):print(t,d,r,sorted(v))
    return targets
from functools import cache
from itertools import permutations
def replay(w,t=(0,)*4):
    a=list(t);e=[0]*4
    for h in w:
        j=int(h)
        inside=False
        while True:
            inside^=(a[j]%5 in(0,4))
            a[j]+=1
            if not inside:break
            e[j]+=1
            j=(j+1)%4
    return tuple(a),tuple(e)

if __name__=="__main__":
    outer=run((2,2,2,2))
    mid=run((4,0,4,0))
    assert outer and mid
    assert all(z=={5} for (t,d,r),z in outer.items() if t[0]==11 and d==3)
    assert all(0 not in z for z in mid.values())
    for head,loop,tail,n,e in [
        ('00013012','2301','1223113323',(11,)*4,(6,7,6,7)),
        ('000000022','2103','2122223',(11,6,11,6),(5,4,5,4))]:
        assert replay(head+tail)==(n,e)
        a,_=replay(head)
        assert replay(loop,a)==(tuple(x+5 for x in a),(4,)*4)
        print(head,loop,tail,n,e)
