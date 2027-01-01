"""Independent recursion on actual counts of visits and edges. No packed quotas."""
from generate import profiles, W
from functools import cache

def optimum(n,edges,weights):
    @cache
    def visit(t,d):
        if t==n:return (0,()) if d==edges else None
        for j in range(4):
            a,b=edges[j-1]-d[j-1],edges[j]-d[j]
            k=n[j]-t[j]
            l=sum("LRRRL"[s%5]=="L" for s in range(t[j],n[j]))
            if not abs(a-b)<=l<=min(a+b,2*k-a-b):return None
        result=None
        for j in range(4):
            a,b=list(t),list(d)
            inside=False
            add=0
            trace=[]
            while a[j]<n[j]:
                trace.append(j)
                k=a[j]
                a[j]+=1
                if inside and weights[j]:add+=weights[j][k]
                inside ^= "LRRRL"[k%5]=="L"
                if not inside:
                    rest=visit(tuple(a),tuple(b))
                    if rest is not None and (result is None or add+rest[0]>result[0]):
                        result=add+rest[0],tuple(trace)+rest[1]
                    break
                b[j]+=1
                if b[j]>edges[j]:break
                j=(j+1)%4
        return result
    ans=visit((0,)*4,(0,)*4)
    visit.cache_clear()
    return ans
if __name__=="__main__":
    with open("Words.lean","w") as o:
        print('import Core\nnamespace Five',file=o)
        for f,p,w,c in zip('abcde',profiles,W,[-100,931,320,-136,71],strict=True):
            score,word=optimum(*p,w)
            assert score==c
            print(f,score,len(word),''.join(map(str,word)))
            print(f'def word{f} : List Nat := {list(word)}',file=o)
        print('end Five',file=o)
