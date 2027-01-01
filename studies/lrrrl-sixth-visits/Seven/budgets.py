from direct import *
from itertools import product
for t,((n,e),caps) in enumerate(zip(profiles,[(1,1,5,1),(4,4,0,4),(1,5,5,5)])):
    f='BCD'[t]
    candidates=[]
    for x in product(*(range(0,min(n[j],n[(j+1)%4])+1) for j in range(4))):
        U=[]
        for j in range(4):
            l=2*(n[j]//5)+1
            if (x[j]+x[j-1])%2==0 or abs(x[j]-x[j-1])>l or x[j]+x[j-1]<l:break
            u=n[j]-(l+x[j]+x[j-1])//2
            if not 0<=u<=caps[j]:break
            U.append(u)
        if len(U)==4:candidates.append((sum(abs(a-b) for a,b in zip(x,e)),x,U))
    print(f,'candidate crossing vectors',len(candidates))
    for distance,x,u in sorted(candidates):
        R=histories(n,x,f)
        if not R:continue
        M=max((z if f=='B' else z+2*(4-s) if f=='C' else 4-s) for z,s in R)
        print(f,x,u,M, 'fails' if M>[1,8,3][t] else 'ok')
