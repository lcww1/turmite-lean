"""Exhaustive linked-box test. Specify dimensions as (width, height).
Only south boundary edges are ports. Bits label directed entries, including ports."""
from itertools import product,permutations
from collections import Counter,defaultdict

D=((0,1),(1,0),(0,-1),(-1,0))
def test(w,h):
    cells=list(product(range(w),range(h)))
    entries=[(x,y,d) for x,y in cells for d in range((x+y)%2,4,2)]
    ports=[(i,0,0) for i in range(0,w,2)]
    incoming=[];outgoing=[]
    for x,y,d in entries:
        a,b=D[d]
        if (x-a,y-b) not in cells and (x,y,d) not in ports: incoming.append((x,y,d))
        d=(d+1)%4;a,b=D[d]
        if (x+a,y+b) not in cells and y+b>=0:outgoing.append((x,y,d))
    assert len(incoming)==len(outgoing)
    result=Counter(); tested=0; biggest=0
    for order in permutations(incoming):
        links=dict(zip(outgoing,order))
        graph=defaultdict(set);weights=Counter()
        for turns in product([1,-1],repeat=w*h):
            local=dict(zip(cells,turns));nxt={}
            for x,y,d in entries:
                e=(d+local[x,y])%4;a,b=D[e]
                nxt[x,y,d]=links.get((x,y,e),(x+a,y+b,e))
            unused=set(entries)
            def follow(t):
                mask=0
                while t in unused:
                    unused.remove(t)
                    mask |= 1<<entries.index(t)
                    t=nxt[t]
                return mask
            home,*_=map(follow,ports)
            subsets=[0]
            while unused:
                cycle=follow(min(unused))
                subsets += [s|cycle for s in subsets]
            for s in subsets:
                for x,y in ((s,s|home),(s|home,s)):
                    graph[x].add(y);weights[x,y]+=1
        for x,edges in graph.items():
            assert all(weights[x,y]==weights[y,x] for y in edges)
            free=sum(((x>>(2*i))&3) in (0,3) for i in range(len(cells)))
            assert sum(weights[x,y] for y in edges)==2**free
        for s in graph:
            if s and not s&1:  # home is bit 0
                assert any(t!=s and t&s==t for mid in graph[s] for t in graph[mid])
                tested+=1
        biggest=max(biggest,len(graph))
        seen=set();sizes=[]
        for start in [0]+sorted(graph):
            if start in seen:continue
            todo=[start];n=0
            while todo:
                x=todo.pop()
                if x in seen:continue
                n+=1;seen.add(x)
                todo+=list(graph[x]-seen)
            sizes.append(n)
        result[len(sizes)]+=1
        if len(sizes)>1 and sum(result.values())==result[1]+1:
            print('First split',w,h,links,sizes)
    print('Width',w,'height',h,'wirings by component count',dict(sorted(result.items())),'largest sector union',biggest,'two-lap reductions tested',tested,flush=True)
if __name__=='__main__':
    if not __debug__: raise RuntimeError()
    for dims in [(2,1),(2,2),(2,3),(4,1),(4,2),(4,3),(6,2)]:test(*dims)
