"""Select different complete laps for heavy claims and assign distinct sites."""
from collections import Counter, defaultdict
from itertools import groupby
from pathlib import Path
import csv
import random
import sys

from summarize_records import require, save


def match(laps, sites, quota):
    """Ordinary augmenting paths, with quota copies of each lap."""
    owner = {}
    def seek(lap, seen):
        if lap in seen:
            return False
        seen.add(lap)
        for z in sites[lap]:
            if z not in owner:
                owner[z] = lap
                return True
        for z in sites[lap]:
            if seek(owner[z], seen):
                owner[z] = lap
                return True
        return False

    for lap in sorted(laps, key=lambda p: len(sites[p])):
        for _ in range(quota):
            if not seek(lap,set()):
                break
    return owner


def choose(demand, sites, visits, trials=100):
    """Each record needs h-q different suppliers. A supplier may
    be selected again on a different record. No lap or site is reused."""
    h = sum(n for n,_ in demand)
    covers = {p:set(zs) for p,zs in sites.items() if len(zs)>=h}
    if len(covers)<h or len(set().union(*covers.values()))<h*h:
        return None
    available = {x: sorted(ps & covers.keys()) for x,ps in visits.items()}
    units = [i for i,(n,_) in enumerate(demand) for _ in range(n)]
    options = [sorted((x,p) for x in xs for p in available.get(x,[])) for _,xs in demand]
    rng = random.Random(20261216)
    best, score = None, -1
    for k in range(trials):
        if k and k%3 and best:
            result = best.copy()
            i = rng.randrange(h)
            del result[i]
            order = [i]
        else:
            order = list(range(h))
            if k: rng.shuffle(order)
            else: order.sort(key=lambda i:len(options[units[i]]))
            result = {}
        occupied = {(units[i],x) for i,(x,p) in result.items()}
        used = {p for x,p in result.values()}
        counts = Counter(z for p in used for z in sites[p])
        for i in order:
            j = units[i]
            def merit(x,p):
                if not counts: return len(sites[p])
                return sum(1 if z not in counts else 0.16/counts[z] for z in sites[p])
            choices=[(x,p) for x,p in options[j] if (j,x) not in occupied and p not in used]
            if not choices: break
            x,p = max(choices,key=lambda a:merit(*a)*(rng.uniform(.6,1.4) if k else 1))
            result[i] = x,p
            occupied.add((j,x))
            used.add(p)
            counts.update(sites[p])
        if len(result)<h: continue
        owner = match(sorted(used),sites,h)
        if len(owner)==h*h:
            return [(units[i],x,p,sorted(z for z in owner if owner[z]==p))
                    for i,(x,p) in sorted(result.items())]
        if len(owner)>score or (len(owner)==score and rng.random()<.4):
            best,score = result,len(owner)
    return None

def construct(gap,records,laps,reads,sides):
    m,h = gap["area"],gap["H"]
    cand = defaultdict(dict)
    busy = set()
    for r in records:
        key = (r["x"],r["y"])
        i = r["record"]
        require(key not in cand[i] and r["opening"]<r["contact"]<r["closing"],"record")
        cand[i][key] = r
        busy.update(range(r["opening"],r["closing"]+1))
    demand = []
    for i in range(1,len(cand)+1):
        opts = cand[i]
        q = next(iter(opts.values()))["q"]
        require(0<=q<len(opts) and all(r["q"]==q and r["h"]==len(opts) for r in opts.values()),"sizes")
        demand.append((len(opts)-q,sorted(opts)))
    require(sum(n for n,_ in demand)==h and len(records)==gap["offers"],"demand")
    intervals = {l["piece"]:l for l in laps}
    require(len(intervals)==len(laps)==gap["source_laps"],"laps")
    for j,l in intervals.items():
        require(bool(l["active"])==(j in busy) and gap["opening"]<l["start"]<l["stop"]<=gap["closing"],"window")
    on, twice = defaultdict(set),defaultdict(set)
    source = {}
    for t in reads:
        x = (t["x"],t["y"])
        j = t["piece"]
        r = intervals[j]
        require(r["start"]<=t["t1"]<r["stop"] and (not t["t2"] or t["t1"]<t["t2"]<r["stop"]),"source read")
        on[x].add(j)
        if t["t2"]: twice[x].add(j)
        source[x,j] = t
    require(set(on)==set(x for _,xs in demand for x in xs),"suppliers")
    ports = {j:{} for j in intervals}
    for t in sides:
        j = t["piece"]
        z = (t["x"],t["y"])
        require(z not in ports[j] and 0<t["reads"]<=32 and t["layer"] in (1,2),"target")
        require(abs(t["bx"]-z[0])+abs(t["by"]-z[1])==1 and
                intervals[j]["start"]<=t["read1"]<t["read2"]<intervals[j]["stop"],"side clocks")
        ports[j][z] = t
    for j,l in intervals.items():
        require(len(ports[j])==l["first"]+l["second"] and
                sum(t["layer"]==1 for t in ports[j].values())==l["first"],"targets")
    def support(js):
        return set().union(*(ports[p].keys() for p in sorted(js)))
    all_targets = support(intervals)
    free = {p: sorted(zs) for p,zs in ports.items() if p not in busy}
    twice_laps = set().union(*twice.values()) - busy
    full = {p: sorted(zs) for p,zs in ports.items()}
    test = dict(gap)
    test.update(source_sites=len(all_targets),outside=len(support(free)),twice=len(support(twice_laps)),
                biggest=max(len(zs) for zs in ports.values()),
                quiet=max((len(zs) for zs in free.values()),default=0),
                repeat=max((len(ports[p]) for p in twice_laps),default=0))
    incidence = Counter(z for j in twice_laps for z in ports[j])
    used_twice = {j for j in twice_laps if ports[j]}
    counts = list(incidence.values())
    cap = [min(k,4) for k in counts]
    audit = dict(area=m, H=h, laps=len(twice_laps), reaching=len(used_twice), distinct=len(counts),
                 total=sum(counts), squares=sum(k*k for k in counts), most=max(counts,default=0),
                 once=sum(k==1 for k in counts), twice=sum(k==2 for k in counts),
                 three=sum(k==3 for k in counts), cap=sum(cap), capped_squares=sum(k*k for k in cap))
    for mode,(allowed,available) in enumerate([(free,twice),(free,on),(full,twice),(full,on)]):
        assignment = choose(demand,allowed,available)
        if assignment is not None:
            break
    else:
        test.update(mode=4,ring1=0,ring2=0)
        return test,[],[],audit
    picks,targets = [],[]
    for i,x,p,zs in assignment:
        s = source[x,p]
        l = intervals[p]
        picks.append(dict(area=m,record=i+1,x=x[0],y=x[1],piece=p,start=l["start"],stop=l["stop"],
                          t1=s["t1"],t2=s["t2"]))
        targets.extend(ports[p][z] for z in zs)
    one = sum(t["layer"]==1 for t in targets)
    test.update(mode=mode,ring1=one,ring2=len(targets)-one)
    return test,picks,targets,audit


def analyse(folder,out,limit=None):
    out.mkdir(parents=True,exist_ok=False)
    def tables(base):
        with (folder/(base+".csv")).open() as handle:
            for k,chunk in groupby(csv.DictReader(handle),lambda r:int(r["area"])):
                yield k,[{a:int(b) for a,b in r.items()} for r in chunk]
    gaps = tables("gaps")
    files = [tables(name) for name in ("records","laps","sources","sides")]
    measures,packages,targets,stats = [],[],[],[]
    for i,(m,rows) in enumerate(gaps):
        if limit and i>=limit: break
        require(len(rows)==1,"duplicated gap")
        data = [next(f) for f in files]
        require(all(k==m for k,_ in data),"order")
        test,picks,sites,totals = construct(rows[0],*(g for _,g in data))
        stats.append(totals)
        measures.append(test)
        packages.extend(picks)
        targets.extend(sites)
        if test["mode"]>0: print(m,test["H"],test["mode"],test["source_sites"],test["twice"],flush=True)
    if not limit: require(len(measures)==719 and all(next(f,None) is None for f in files),"count")
    save(out/"spread_scan.csv",measures)
    save(out/"spread_repeats.csv",stats)
    save(out/"spread_laps.csv",packages)
    save(out/"spread_sites.csv",targets)
    print("modes",Counter(r["mode"] for r in measures),"units",len(packages),"targets",len(targets))


if __name__=="__main__":
    analyse(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else None)
