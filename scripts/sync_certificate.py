"""Rebuild the exceptional gap from its compact turn tape and select witnesses.

During the selection of 3-step legs the solver sees crossing ranks, geometry
and trip endpoints. It cannot read the actual turns at the two sites.
"""
from bisect import bisect_right
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

from summarize_records import read, require, save

M = 3830724
DIR = [(0, 1), (1, 0), (0, -1), (-1, 0)]
PHASES = [(i, j) for i in range(4) for j in range(4)]


def step(p, d):
    dx, dy = DIR[d % 4]
    return (p[0]+dx, p[1]+dy)


def load(folder):
    params, = read(folder/"sync_pose.csv")
    bits = (folder/"sync_turns.bin").read_bytes()
    a = params["start"]
    n = params["stop"]-a
    require((params["area"], a, n) == (M, 50136320123, 695503), "window")
    require(len(bits) == (n+7)//8 and bits[-1] >> (n % 8) == 0, "tape length")
    p = params["x"], params["y"]
    h = params["heading"]
    path, returns = [], []
    for j in range(n):
        if p == (0,0) and h == 0:
            returns.append(a+j)
        path.append(p)
        h = (h+(1 if bits[j//8] & (1 << (j % 8)) else -1)) % 4
        p = step(p, h)
    require((*p, h) == (params["end_x"], params["end_y"], params["end_heading"]), "pose")
    freq = Counter(path)
    core, stack = {(0, 0)}, [(0, 0)]
    while stack:
        x = stack.pop()
        for d in range(4):
            y = step(x, d)
            if freq[y] > 32 and y not in core:
                core.add(y)
                stack.append(y)

    def outer(xs):
        return {step(x, d) for x in xs for d in range(4) if 1 <= freq[step(x, d)] <= 32}
    first = outer(core)
    second = outer(first)-first
    require((len(core),len(first),len(second)) == (449,113,96), "rings")
    # Consecutive core clocks give disjoint trip interiors.
    direct = defaultdict(dict)
    edges = defaultdict(list)
    seen = Counter()
    t = None
    for v, x in enumerate(path):
        if x in core:
            if t is not None and v > t+1:
                require(path[t+1] in first and path[v-1] in first, "trip")
                for u in (t+2, v-2):
                    if path[u] in second:
                        direct[path[u]][a+t] = (a+v, u == t+2)
                for j in range(t+1, v):
                    p, q = path[j:j+2]
                    if p in first and q in first:
                        d = DIR.index((q[0]-p[0], q[1]-p[1]))
                        edges[(*p,d)].append((a+t,a+v,a+j-1,seen[p],seen[q]))
                    seen[p] += 1
            t = v
        elif t is None:
            seen[x] += 1
    # Include unvisited neighbours as tentative ports. Membership in
    # ring two will be checked only after the schedules select their sites.
    eligible = {step(x, d) for x in first for d in range(4)
                if freq[step(x, d)] <= 32} - first
    return direct, edges, core, eligible, freq, (a,path,returns)


def arms(key, core, eligible):
    """Word 0 = LR, 1 = RL. The outer ports determine the direction."""
    x = key[:2]
    d = key[2]
    y = step(x, d)
    for word, side in enumerate((-1,1)):
        u, v = step(x,d+side), step(y,d-side)
        if u in core and v in eligible:
            yield word, v, True
        if v in core and u in eligible:
            yield word, u, False


def slot(row):
    # The same physical trip is a shared resource at its ends.
    # A strictly internal sample can never consume a trip.
    s, v, t, _, _ = row
    return t+1 if s < t and t+3 < v else s


def windows(rows):
    return {frozenset(slot(q) for q in rows if (q[3]+x)%4 < 2 and (q[4]+y)%4 < 2)
            for x, y in PHASES}


def solve(clauses, owner):
    """Reserve a slot for each demand. A group can reuse its own slots."""
    while True:
        rest = []
        uses = defaultdict(set)
        for group, ids in clauses:
            if any(owner.get(i)==group for i in ids):
                continue
            free = ids-owner.keys()
            if not free:
                return None
            for i in free:
                uses[i].add(group)
            rest.append((group,free))
        if not rest:
            return owner
        rest.sort(key=lambda pair: len(pair[1]))
        group, ids = rest[0]
        if len(ids) == 1:
            owner[next(iter(ids))] = group
        else:
            for label, options in rest:
                solo = next((i for i in sorted(options) if len(uses[i])==1), None)
                if solo is not None:
                    owner[solo] = label
                    break
            else:
                for i in sorted(ids):
                    possible = solve(rest, {**owner, i: group})
                    if possible:
                        return possible
                return None
        clauses = rest


def candidates(edges, core, eligible, direct):
    support = defaultdict(set)
    for key, rows in edges.items():
        if frozenset() not in windows(rows):
            for _, site, _ in arms(key, core, eligible):
                if site not in direct:
                    support[site].add(key)
    must = set.union(*(v for v in support.values() if len(v)==1))
    more = sorted(set.union(*support.values())-must)
    for size in range(len(more)+1):
        for extra in combinations(more, size):
            keys = must | set(extra)
            if all(keys & v for v in support.values()):
                yield sorted(keys)


def mates(claims, tape, eligible, freq, core):
    """Check the complete-lap and geometry inputs for three singleton starts."""
    a,path,returns = tape
    visited = {(r["x"],r["y"]) for r in claims}
    extra = []
    for c in claims:
        x, y = c["x"], c["y"]
        z = (x,-1-y)
        if z not in eligible or z in visited or c["kind"] != 1:
            continue
        stamps = [tuple(map(int,r.split(":"))) for r in c["samples"].split("|")]
        slots = [q for q in stamps if (q[0]==q[2] and q[2]+3<q[1]
                                      if c["out"] else q[0]<q[2] and q[2]+3==q[1])]
        require(len(slots)==1, "singleton")
        s,v,t,_,_ = slots[0]
        k = bisect_right(returns,s)
        require(0 < k < len(returns) and v <= returns[k],"partial lap")
        left,right = returns[k-1:k+1]
        u = t+3 if c["out"] else t
        mate = left+right-1-u
        require(path[u-a]==(x,y) and path[mate-a]==z,"reflected clocks")
        first = next(p for p in (step(z,d) for d in range(4)) if 1<=freq[p]<=32 and
                     any(step(p,d) in core for d in range(4)))
        extra.append(dict(x=x,y=y,start=s,stop=v,lap_start=left,lap_stop=right,clock=u,
                          mate=mate,mx=z[0],my=z[1],reads=freq[z],bx=first[0],by=first[1]))
    require(len(extra)==3, "reflected sites")
    return extra


def plan(folder, mate_file=None):
    direct, edges, core, eligible, freq, tape = load(folder)
    # The northern edge is the exception to the unrestricted grid test.
    special = (-10,16,1)
    anchor = [r for r in edges[special] if r[2]+1 in (50136824620,50136828412,50136851892)]
    require(len(anchor)==3 and anchor[0][0]<anchor[0][2]<anchor[0][1]-3, "interior")
    require([(v%4,w%4) for s,e,t,v,w in anchor]==[(0,0),(0,2),(2,0)], "ranks")
    require(all(step(x, 2) in core for x in [(-10,16),(-9,16)]),
            "straight anchor")
    for selected in candidates(edges,core,eligible,direct):
        clauses = []
        for k in selected:
            tests = windows(edges[k])
            for test in sorted(tests,key=lambda c:(len(c),sorted(c))):
                if not any(other<test for other in tests):
                    clauses.append((k,test))
        clauses.extend((z,frozenset(starts)) for z,starts in sorted(direct.items()))
        owner = solve(clauses,{q[0]:special for q in anchor})
        if owner:
            break
    else:
        raise ValueError("no disjoint reservation")
    claims, claimed, reserved = [],set(),set()

    def add(kind, z, k, word, out, group, samples, ids):
        require(z not in claimed and z in eligible and freq[z] > 0 and ids and not reserved.intersection(ids), "overlap")
        require(len(set(ids))==len(ids), "duplicate reservation")
        reserved.update(ids)
        claimed.add(z)
        claims.append(dict(kind=kind,x=z[0],y=z[1],reads=freq[z],group=group,
                           bx=k[0],by=k[1],d=k[2],word=word,out=int(out),
                           samples="|".join(":".join(map(str,q)) for q in samples)))

    for z in sorted(direct):
        start, = (i for i in direct[z] if owner.get(i)==z)
        stop, out = direct[z][start]
        add(0,z,(0,0,0),0,out,0,[(start,stop,start if out else stop-2,0,0)],[start])
    for group,k in enumerate(selected+[special],1):
        fixed = k == special
        samples = anchor if fixed else [q for q in edges[k] if owner.get(slot(q))==k]
        if not fixed:
            require(frozenset() not in windows(samples), "incomplete coverage")
        for word,z,out in arms(k,core,eligible):
            if z in claimed:
                continue
            ids = [s for s,v,t,_,_ in samples[1 if fixed else 0:]
                   if (s==t and t+3<v if out else s<t and t+3==v)]
            add(2 if fixed else 1,z,k,word,out,group,samples,ids)
    require(Counter(c["kind"] for c in claims)=={0:41,1:40,2:2}, "support")
    if mate_file is not None:
        save(mate_file,mates(claims, tape, eligible, freq, core))
    return claims


if __name__ == "__main__":
    save(Path(sys.argv[2]),plan(Path(sys.argv[1]), Path(sys.argv[3]) if len(sys.argv)>3 else None))
