"""Check the residual filter, assignments and overlap arithmetic.

The exceptional window can be checked from the short tape in the repository.
The complete two-replay check also compares all rows of the direction audit.
"""
from collections import Counter, defaultdict
from pathlib import Path
import sys

from summarize_records import read, require
from sync_certificate import M, load, step


def short(ev, records, chosen, sites, repeats):
    _, _, core, _, counts, (a,path,returns) = load(ev)
    cuts = [a]+returns+[a+len(path)]
    excluded = {j for r in records for j in range(r["opening"],r["closing"]+1)}
    suppliers = {(r["x"],r["y"]) for r in records}
    def near(xs):
        return {step(x,d) for x in xs for d in range(4) if 0<counts[step(x,d)]<=32}
    first = near(core)
    second = near(first)-first
    by_lap = {r["piece"]:r for r in chosen}
    require(len(by_lap)==len(chosen)==14,"selected laps")
    targets = defaultdict(list)
    for r in sites:
        targets[r["piece"]].append(r)
    require(set(targets)==set(by_lap),"piece labels")
    paid, freq = set(), Counter()
    for j in range(1,len(cuts)-2):
        if j in excluded: continue
        start,stop = cuts[j:j+2]
        visits = Counter(path[start-a:stop-a])
        if not any(visits[x]==2 for x in suppliers): continue
        reached = set()
        for x,n in visits.items():
            if n!=2 or (x not in core and x not in first): continue
            edge = first if x in core else second
            reached.update(step(x,d) for d in range(4) if step(x,d) in edge)
        freq.update(reached)
        if j not in by_lap: continue
        r = by_lap[j]
        x = r["x"],r["y"]
        require(x in suppliers and visits[x]==2 and (start,stop)==(r["start"],r["stop"]),"supplier")
        require(start<=r["t1"]<r["t2"]<stop and path[r["t1"]-a]==path[r["t2"]-a]==x,"two reads")
        require(len(targets[j])==14,"lap quota")
        for row in targets[j]:
            z = row["x"],row["y"]
            u,v = row["read1"],row["read2"]
            require(start<=u<v<stop and path[u-a]==path[v-a]==(row["bx"],row["by"]),"centre")
            require(z in reached and z not in paid and counts[z]==row["reads"],"allocation")
            require(z in (first if row["layer"]==1 else second),"layer")
            require(z in [path[i-a] for i in (u-1,u+1,v-1,v+1)],"adjacent clock")
            paid.add(z)
    require(len(paid)==196 and len(paid & first)==109 and len(paid & second)==87,"square")
    require(len(freq)==repeats["distinct"] and sum(freq.values())==repeats["total"] and
            sum(n*n for n in freq.values())==repeats["squares"] and
            sum(min(n,4) for n in freq.values())==repeats["cap"] and
            sum(min(n,4)**2 for n in freq.values())==repeats["capped_squares"],"multiplicity")
    print("exceptional tape",len(paid),"assigned",len(freq),"exposed",sum(freq.values()),"incidences")


def main(ev,folder,audit=None):
    def get(name):
        return read(folder/("spread_"+name+".csv"))
    scan,records,laps,sites,repeats = map(get,("scan","records","laps","sites","repeats"))
    heavy = [r for r in read(ev/"heavy.csv") if r["H"]**2>r["union"]]
    sync = [r for r in read(ev/"sync_scan.csv") if r["H"]**2>r["U"]]
    require(len(scan)==len(heavy)==len(sync)==len(repeats)==719,"residual census")
    require((len(records),len(laps),len(sites))==(1610,1553,6847),"row totals")
    for s,h,b,r in zip(scan,heavy,sync,repeats):
        require(all(s[k]==b[k] for k in ("area","opening","closing","H","U","B")) and
                s["S"]==b["outer"] and s["mode"]==0,"prior phase table")
        require(all(s[k]==h[k] for k in ("area","closing","H","offers")) and
                (s["B"],s["S"],s["U"])==(h["frontier"],h["outer"],h["union"]),"prior heavy table")
        require((s["area"],s["H"],s["twice"])==(r["area"],r["H"],r["distinct"]),"join")
        d,t = r["distinct"],s["H"]**2
        require(s["ring1"]+s["ring2"]==t and s["ring1"]<=s["B"] and s["ring2"]<=s["S"],"selected")
        require(t<=d<=s["outside"]<=s["source_sites"]<=s["all_B"]+s["all_S"]<=s["B"]+s["S"],"pools")
        require(d-r["once"]>=t and 3*d-2*r["once"]-r["twice"]>=3*t and
                8*r["cap"]>=16*t+r["capped_squares"],"overlap estimates")
    def take(rows):
        return [r for r in rows if r["area"]==M]
    short(ev,*map(take,(records,laps,sites)),take(repeats)[0])
    prior = read(ev/"heavy_offers.csv")
    overlap = {r["area"] for r in records} & {r["area"] for r in prior}
    def common(rows):
        return sorted(tuple(r[k] for k in records[0] if k!="record") for r in rows if r["area"] in overlap)
    require(len(common(records))==60 and common(records)==common(prior),"previous suppliers")
    if audit:
        cases=read(audit)
        require(len(cases)==719,"audit length")
        for r,s in zip(cases,scan):
            require(all(r[i]==s[j] for i,j in [("area","area"),("H","H"),("offers","offers"),
                    ("laps","H"),("first","ring1"),("second","ring2")]),"direction audit")
        print("independent direction audit",len(cases),"gaps")
    print("residual gaps",len(scan),"candidates",len(records),"laps",len(laps),"sites",len(sites))
    for field in ("ring1","ring2","full","source_laps","active_B","active_S","twice"):
        print(field,sum(r[field] for r in scan))
    for field in ("laps","reaching","total","distinct"):
        print("exposure",field,sum(r[field] for r in repeats))
    def failed(name,rows,test):
        print(name,[r["area"] for r in rows if not test(r,r["H"]**2)])
    failed("one lap",scan,lambda r,t:r["repeat"]>=t)
    failed("uncapped second moment",repeats,lambda r,t:r["total"]**2>=t*r["squares"])
    failed("four credits per site",repeats,lambda r,t:r["cap"]>=4*t)
    failed("three separate laps per site",repeats,lambda r,t:r["distinct"]-r["once"]-r["twice"]>=t)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
