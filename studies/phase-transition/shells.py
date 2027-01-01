"""Exact shell exploration, square of corner radius two. The centre is even."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

def radius(v):
    return max(map(abs,v))

def check():
    V = {(i,j) for i,j in product(range(-2,3), repeat=2) if (i+j)%2 == 0}
    E = sorted((u,v) for u in V for v in V if u<v and all(abs(a-b)==1 for a,b in zip(u,v)))
    k = len(E)
    assert k == 16
    outer = {v for v in V if radius(v)==2}
    root = (0,0)
    hits, counts = [], Counter()
    asks = Counter()
    for bits in range(2**k):
        adj = {v:set() for v in V}
        for j,(u,v) in enumerate(E):
            if bits >> j & 1:
                adj[u].add(v)
                adj[v].add(u)
        def cluster(x):
            stack, seen = [x], {x}
            while stack:
                y = stack.pop()
                stack.extend(adj[y]-seen)
                seen.update(adj[y])
            return seen
        seen = cluster(root)
        hit = not seen.isdisjoint(outer)
        hits.append(hit)
        if hit: counts[bin(bits).count('1')] += 1
        # Flood from every component touching the chosen shell.
        for r in (0,1,2):
            active = set()
            witness = False
            for v in V:
                if radius(v) == r and v not in active:
                    part = cluster(v)
                    active.update(part)
                    if root in part and not part.isdisjoint(outer): witness = True
            assert witness == hit
            for j,(u,v) in enumerate(E):
                if u in active or v in active: asks[j] += 1
    m = 2**k
    q = F(max(asks.values()),3*m)
    swing = sum((not hits[i]) and hits[i | (1<<j)] for i in range(m) for j in range(k))
    prob = F(sum(hits),m)
    slope = F(2*swing,m)
    assert slope == sum(F(2*(2*j-k)*n,m) for j,n in counts.items())
    assert prob == 1-(1-F(1,2)*(1-F(1,2)**3))**4
    assert prob*(1-prob) <= q*slope/4
    print('Configurations',m,'crossing',prob,'derivative',slope,'max average query',q)
    print('Variance',prob*(1-prob),'bound',q*slope/4)

if __name__ == '__main__':
    check()
