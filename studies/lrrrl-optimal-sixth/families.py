"""Direct uncompressed examples. Digits specify exterior entries only."""
from generate import CAP, LIMIT

def replay(role,word):
    n,e,u,d=([0]*4 for _ in range(4))
    q=0
    for j in map(int,word):
        i,r=j,0
        while True:
            t=n[i]
            left="LRRRL"[t%5]=="L"
            central=(role,i) in ((0,2),(1,0))
            side=role and i in (1,3)
            q+=int((central or side) and t in (5,10) and r==0)
            q+=int(central and 1<=t<=3 and r>0)
            n[i]+=1
            u[i]+=int(r==0 and not left)
            if (r>0)==left:
                if r:
                    for k in range(r,4):d[(j+k)%4]+=1
                break
            e[i]+=1
            i=(i+1)%4
            r+=1
            assert r<=4
    return tuple(n),tuple(e),tuple(u),tuple(d),q

profiles=[
 ((11,11,16,11),(8,7,6,9),0),
 ((16,16,11,16),(10,7,8,9),5),
 ((11,16,16,16),(8,7,6,9),3)]
# Each row contains the exact base case, prefix, repeatable loop and suffix.
words=[
 ('0132222102331222323','01322221023310223','1023','1022312323'),
 ('0111212333200010001323333','0111212333200010003103','3210','1322333'),
 ('01111111222122202232333333333','01111111222222333130333120','3120','2322333')]

def add(v,c):return tuple(x+c for x in v)
for i,(base,prefix,loop,suffix) in enumerate(words):
    n,e,q=profiles[i]
    a,b,u,d,r=replay(i,prefix)
    assert min(a)>=11
    assert replay(i,prefix+loop)==(add(a,5),add(b,4),u,d,r)
    for p in (0,1,2,3,100):
        w=base if p==0 else prefix+loop*(p-1-int(i==0))+suffix
        if i==0 and p==1:w='01322221023310222312323'
        assert replay(i,w)==(add(n,5*p),add(e,4*p),CAP[i],LIMIT[i],q)
    print('FGH'[i],prefix,loop,suffix,'prefix counts',a,'base score',q)
