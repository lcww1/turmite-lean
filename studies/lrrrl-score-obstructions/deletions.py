"""Reconstruct complete witnesses for removal of each of nine individual tests."""
from functools import cache
from small import profiles
def records(n,edges,selection):
    @cache
    def visit(t,d):
        if t==n:return {0:()} if d==edges else {}
        for j in range(4):
            a,b=edges[j-1]-d[j-1],edges[j]-d[j]
            k=n[j]-t[j]
            l=sum("LRRRL"[s%5]=="L" for s in range(t[j],n[j]))
            if not abs(a-b)<=l<=min(a+b,2*k-a-b):return {}
        result={}
        for j in range(4):
            a,b=list(t),list(d)
            inside=False
            trace=[];bits=0
            while a[j]<n[j]:
                trace.append(j)
                k=a[j];a[j]+=1
                if inside:bits|=selection.get((j,k),0)
                inside ^= "LRRRL"[k%5]=="L"
                if not inside:
                    for z,w in visit(tuple(a),tuple(b)).items():
                        if z|bits not in result:result[z|bits]=tuple(trace)+w
                    break
                b[j]+=1
                if b[j]>edges[j]:break
                j=(j+1)%4
        return result
    ans=visit((0,)*4,(0,)*4)
    visit.cache_clear()
    return ans
tests=[(0,2,1,0,t) for t in [1,2,3,5,10]]+[(1,j,2,4-j,t) for j in [1,3] for t in [5,10]]
if __name__=='__main__':
 maps=[{}, {}, {}]
 for k,(i,a,j,b,t) in enumerate(tests):
    maps[i][a,t]=maps[j][b,t]=1<<k
 A,B,C=[records(*p,m) for p,m in zip(profiles,maps)]
 print('projection sizes',len(A),len(B),len(C))
 assert 511 not in {a^b^c for a in A for b in B for c in C}
 with open('DeletionWords.lean','w') as o:
    print('import Small\nnamespace Five',file=o)
    for k in range(9):
        a,b,c=next((a,b,c) for a in A for b in B for c in C if (a^b^c)==511^(1<<k))
        print(k,a,b,c)
        for name,w in zip('abc',[A[a],B[b],C[c]]):
            print(f'def del{name}{k} : List Nat := {list(w)}',file=o)
    print('end Five',file=o)
