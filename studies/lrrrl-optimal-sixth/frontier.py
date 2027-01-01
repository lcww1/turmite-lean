"""Optional exploration for the interactive note, independent of the Lean proofs."""
from collections import deque
from generate import moves

def points(role,t,start):
    a=list(t)
    mask=0
    for r in range(5):
        i=(start+r)%4
        v=a[i]
        a[i]+=1
        if (role,i) in ((0,2),(1,0)):
            if r and v in (1,2,3): mask|=1<<(v-1)
            if not r and v in (5,10): mask|=1<<(3+int(v==10))
        if role and i in (1,3) and not r and v in (5,10):
            mask|=1<<(5+2*int((role==1)==(i==3))+int(v==10))
        if ("LRRRL"[v%5]=="L")==bool(r):return mask
    raise AssertionError

def solve(f):
    root=((0,)*4,)*3
    options={root:1}
    todo=deque([root])
    terminal=0
    no_repeat={m:sum(1<<k for k in range(512) if k&m) for m in range(512)}
    while todo:
        s=todo.popleft()
        z=options[s]
        if s[0]==(11,)*4:terminal|=z
        for i,v,b in moves(f,s):
            mask=points(f,s[0],i)
            assert mask.bit_count()==b and not (no_repeat[mask]&z)
            old=options.get(v,0)
            new=old | (z<<mask)
            if new!=old:
                options[v]=new
                todo.append(v)
    allm=[k for k in range(512) if terminal>>k&1]
    front=[m for m in allm if not any(m!=n and m&n==m for n in allm)]
    print('FGH'[f],len(options),len(allm),len(front),front)
    return front

if __name__=='__main__':
    A,B,C=map(solve,range(3))
    assert A==[0]
    for bonus,target in ((0,9),(31,13),(8,9)):
        def val(z):return z.bit_count()+(z&bonus).bit_count()
        assert max(map(val,B))+max(map(val,C))==target
