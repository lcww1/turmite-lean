"""Reconcile fixed-width ledgers, raw scores and the earlier radial census.

The full per-gap table is conditional on O > 0. Prefix re-tests in
gaps with no final overflow do not contribute to any reported total.
"""
import csv
import gzip
import hashlib
import sys
from collections import defaultdict
from itertools import groupby, zip_longest
from pathlib import Path

from summarize_records import read, require, save
from summarize_radial import compressed

BASE = 9780367
CUT = 55776


def stream(path):
    with (gzip.open(path, "rt") if path.suffix == ".gz" else path.open()) as f:
        for row in csv.DictReader(f):
            yield {k: int(v) for k, v in row.items()}


def batches(path):
    for area, rows in groupby(stream(path), key=lambda x: x["area"]):
        yield area, list(rows)


def check_lines(root, n, gaps, selected, widths):
    # Both walkers enumerate keys in first-visit order. Join explicitly
    # since a positive raw bound need not give an actual central charge.
    marks = batches(root/f"central-{n}/lines.csv")
    pending = next(marks, (None, []))
    for m, lines in batches(root/f"swing-{n}/lines.csv"):
        r = gaps[m]
        active = []
        if pending[0] == m:
            active = pending[1]
            pending = next(marks, (None, []))
        keyed = {(a["axis"], a["index"]): a for a in lines}
        require(len(lines) == len(keyed) == r["lines"], "raw line coverage")
        require(len(active) == r["active"], "central line coverage")
        require(sum(x["H"] for x in lines) == r["H"], "initial heights")
        require(sum(x["J"]*x["K"] for x in lines) == r["JK"], "recovery heights")
        require(all(0 <= a["K"] <= a["H"] and a["H"] > 0 for a in lines), "raw maxima")
        for key, name in [("clips","D"), ("reuse","reuse"), ("record","record"),
                          ("nonrise","nonrise")]:
            require(sum(x[key] for x in active) == r[name], name)
        require(max((x["extra"] for x in active), default=0) == r["extra"], "critical width")
        for x in active:
            y = keyed[x["axis"], x["index"]]
            require(x["sites"] == y["sites"] and "clips" not in y, "key")
            b, d, a = x["sites"]//8, x["clips"], x["nonrise"]
            require(0 < d and a <= y["J"] and d <= y["H"] + a*y["K"], "run bound")
            require(d+b*(1+2*a) <= x["plus"] and a*(2*b+1) <= x["minus"], "widening")
            require(0 <= x["reuse"] < d and a <= d-x["record"], "restarts")
            y.update(x)
            if x["axis"] == x["index"] == 0:
                require((d,x["reuse"],x["record"]) == (r["x0"],r["x0_reuse"],r["x0_record"]),
                        "centre column")
        for y in lines:
            band = widths[y["sites"]//8]
            band[0] += 1
            band[1] += int("clips" in y)
            for i, key in enumerate(("clips","record","reuse","nonrise","H"),2):
                band[i] += y.get(key,0)
            band[7] += y["J"]*y["K"]
            band[8] = max(band[8], y.get("nonrise",0))
        if r["D"] >= 1000 or r["nonrise"] >= 25 or r["envelope"]**2 >= 30*r["sites"] or m in (
                85144, 88124, 331778, 428212, 4116658, 5909750, BASE+1):
            for x in lines:
                selected.append({k: x.get(k, 0) for k in
                    "area axis index sites H K J clips record nonrise reuse".split()})
        r["slack"] = sum(y["H"]+y.get("nonrise",0)*y["K"] for y in lines) - r["D"]
    require(pending[0] is None, "unmatched marks")


def check_bands(data, bands):
    seen = 0
    for (m, group), r in zip_longest(groupby(bands, key=lambda x: x["area"]), data):
        rows = list(group)
        require(m == r["area"] and sum(x["clips"] for x in rows) == r["O"], "band sum")
        require(max(x["band"] for x in rows) == r["R"]//512, "peak band")
        require(sum(x["sites"] for x in rows) <= r["sites"], "disjoint supply")
        require(len(rows) == len({x["band"] for x in rows}), "duplicate band")
        require(min(x["visible"]-64*x["clips"] for x in rows) == r["w512"], "visible margin")
        require(sum(max(0,65*x["clips"]-x["sites"]-11) for x in rows
                    if x["clips"] >= 12) == r["loss"], "dense shortage")
        center = [x for x in rows if x["band"] == 0]
        require(bool(center) == bool(r["D"]), "missing centre")
        if center:
            x = center[0]
            require((x["clips"],x["sites"],x["visible"]) == (r["D"],r["A"],r["V"]), "stock")
        r["bands"] = len(rows)
        r["v77"] = min(x["visible"]-77*x["clips"] for x in rows)
        seen += 1
    require(seen == len(data), "band coverage")


def summarize(label, data):
    print(label, "gaps", len(data), "central-positive", sum(r["D"]>0 for r in data))
    for keys in ("O D sources reuse record reuse_record nonrise source_nonrise",
                 "x0 x0_reuse x0_record origin absorbed fixed plus1 plus8 plus64 twice",
                 "H JK envelope exterior bands"):
        print(keys, *(sum(x[k] for x in data) for k in keys.split()))
    for k in ("D","reuse","mult","extra","nonrise","envelope","JK"):
        r = max(data, key=lambda x:x[k])
        print("max",k,r[k],r["area"])
    for k in ("D","envelope","O"):
        r = max(data, key=lambda x:x[k]**2/x["sites"])
        print("square",k,r[k],r["sites"],r["area"])
    for k, f in (("visible77",lambda x:x["v77"]), ("central65",lambda x:x["A"]+11-65*x["D"]),
                 ("full64",lambda x:x["sites"]-64*x["O"]),
                 ("outer512",lambda x:x["sites"]-512*x["exterior"]),
                 ("raw40",lambda x:40*x["sites"]-x["envelope"]**2),
                 ("dense",lambda x:-x["loss"]),
                 ("raw64",lambda x:x["sites"]-64*(x["envelope"]+x["exterior"]))):
        misses = [x["area"] for x in data if f(x)<0]
        print(k,"misses",len(misses),misses[-10:])
    print("covered at 213996",sum(x["sites"]>=213996 for x in data))
    print("no line restart",sum(x["nonrise"]==0 for x in data if x["D"]))
    print("repeat source",sum(x["reuse"]>0 for x in data))
    print("repeated source without line restart",sum(x["nonrise"]==0 and x["reuse"]>0 for x in data))
    print("least exterior ratio",min((x["sites"]/x["exterior"],x["area"])
                                     for x in data if x["exterior"]))


def check_columns(root, data, out):
    table = {x["area"]: x for x in data}
    clocks = []
    for name, area in [("early",85144), ("high",357342), ("first",7472366),
                       ("second",8063730), ("last",10831196)]:
        v, gap = read(root/f"columns/{name}.csv"), table[area]
        require(len(v) == gap["x0"] and sum(x["y"]==0 for x in v) == gap["origin"], "axis")
        require(sum(x["record"] for x in v) == gap["x0_record"], "column records")
        require(sum(x["reuse"]>0 for x in v) == gap["x0_reuse"], "column repeats")
        previous = 0
        clock, seen = gap["opening"]-1, 0
        for x in v:
            require(x["area"]==area and clock<x["time"]<gap["closing"], "column time")
            require(seen<=x["seen"] and x["seen"]//8<=x["b"]<x["critical"], "width")
            require(x["previous"]==previous and x["low"]<=previous, "previous height")
            if previous>=x["score"]:
                require(x["score"]-x["low"]>2*x["b"], "deep recovery")
            clock, previous, seen = x["time"], x["score"], x["seen"]
        clocks.extend(v)
    compressed(out/"central_column.csv.gz", clocks)


def main(root, ev, out):
    prev = iter(stream(ev/"radial_gaps.csv.gz"))
    earlier = iter(stream(ev/"radial_bands.csv.gz"))
    all_data, selected, new_bands, parts = [], [], [], []
    widths = defaultdict(lambda: [0]*9)
    complete = clock = 0
    for n in "abcdefghijkl":
        a, b = root/f"central-{n}", root/f"swing-{n}"
        trace = (a/"run.log").read_text().splitlines()
        end = trace[-1].split()
        other = (b/"run.log").read_text().splitlines()
        require(trace[0] == other[0] == f"begin {complete} {clock}", "start")
        require(end[0] == "end" and end[:-1] == other[-1].split()[:-1], "end")
        closed = int(end[-3])
        complete += closed
        clock = int(end[2])
        require(int(end[1]) == complete + int(n=="l"), "censored gap")
        data, bounds = read(a/"data.csv"), read(b/"data.csv")
        require(len(data)==int(end[-1]) and len(bounds)==int(other[-1].split()[-1]), "positive rows")
        gaps = {r["area"]: r for r in data}
        require(len(gaps) == len(data), "duplicate area")
        for r in data:
            r.update(lines=0,H=0,JK=0,envelope=0,slack=0,exterior=r["O"]-r["D"],
                     reuse=r["D"]-r["sources"])
        for z in bounds:
            r = gaps[z["area"]]
            require(r["envelope"] == 0 and z["envelope"]==z["H"]+z["JK"]>0, "raw sum")
            require(all(r[k]==z[k] for k in ("opening","closing","returns","sites")), "raw key")
            r.update(z)
        check_lines(root, n, gaps, selected, widths)
        if n in "kl":
            check = root/f"check-{n}"
            tail = (check/"run.log").read_text().splitlines()[-1].split()
            require(tail[:3]==end[:3] and tail[-4:]==end[-4:], "second walk")
            reference = read(check/"data.csv")
            new_bands.extend(read(check/"blocks.csv"))
            require(len(reference)==len(data), "extension coverage")
        else:
            reference = [next(prev) for _ in data]
        for x, y in zip(data, reference):
            require(all(x[k]==y[k] for k in x.keys() & y.keys()), "radial key or measurement")
            require(0 <= x["D"] <= min(x["envelope"],x["O"]) and x["slack"]>=0, "raw cap")
            require(x["D"]>=x["plus1"]>=x["plus8"]>=x["plus64"]>=0, "nesting")
            require(x["origin"]<=x["x0"]<=x["D"] and x["reuse_record"]<=x["reuse"], "reuse")
            require(x["record"]<=x["D"] and x["source_nonrise"]<=x["reuse"]-x["reuse_record"],
                    "height classification")
        all_data.extend(data)
        parts.append(dict(area=int(end[1]),time=clock,closed=closed,positive=len(data),
                          raw_positive=len(bounds),returns=int(end[6])))
    require(next(prev,None) is None and sum(x["area"]<=BASE for x in all_data)==118718, "base")
    require(complete==10877627 and clock==300000000000, "end clock")
    require(all(x["area"]<y["area"] and x["closing"]<y["opening"]
                for x,y in zip(all_data,all_data[1:])), "increasing")
    with (root/"splits/end.bin").open("rb") as f:
        header = f.readline().decode().split()
        require(header[1:7]==end[2:3]+end[1:2]+end[3:7], "final walker")
    digest = hashlib.sha256((root/"splits/end.bin").read_bytes()).hexdigest()
    print("Final state",*header,digest)
    base = [x for x in all_data if x["area"]<=BASE]
    later = [x for x in all_data if x["area"]>BASE]
    check_bands(base, earlier)
    check_bands(later, iter(new_bands))
    print("Completed gaps",complete,"base",BASE,"extension",complete-BASE)
    summarize("total",all_data)
    summarize("above 55776",[x for x in all_data if x["area"]>CUT])
    summarize("extension",later)
    minima = []
    for kind, key in enumerate(("envelope","exterior")):
        groups = defaultdict(list)
        for x in all_data:
            if x["area"] > 832:
                groups[x[key]].append(x)
        for value, cases in sorted(groups.items()):
            r = min(cases,key=lambda x:x["sites"])
            minima.append(dict(kind=kind,value=value,cases=len(cases),sites=r["sites"],area=r["area"]))
    print("Minima",len(minima))
    print("Early",[(x["area"],x["sites"],x["envelope"]) for x in all_data if x["area"]<=832])
    save(out/"central_minima.csv",minima)
    save(out/"central_parts.csv",parts)
    keys = "raw_lines active clips record reuse nonrise H JK max_nonrise".split()
    save(out/"central_widths.csv", [dict(b=b, **dict(zip(keys,v))) for b,v in sorted(widths.items())])
    for key,col in (("D",2),("active",1),("nonrise",5),("reuse",4),("H",6),("JK",7)):
        require(sum(x[key] for x in all_data)==sum(v[col] for v in widths.values()), "width totals")
    compressed(out/"central_gaps.csv.gz",all_data)
    compressed(out/"central_lines.csv.gz",selected)
    compressed(out/"central_bands.csv.gz",new_bands)
    check_columns(root, all_data, out)


if __name__ == "__main__":
    main(*(Path(p) for p in sys.argv[1:]))
