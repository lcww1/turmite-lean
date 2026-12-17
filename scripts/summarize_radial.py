"""Reconcile two independent scans and rebuild the radial quota evidence.

Arguments are the scan root, the repository evidence folder, the joint
audit directory and the 250 billion gap study directory, then a fresh
report directory. The join compares every record, not just maxima.
"""
from collections import Counter, defaultdict
from itertools import accumulate, groupby
from pathlib import Path
import csv
import gzip
import io
import sys

from summarize_records import read, require, save


def compressed(path, data):
    with path.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as f:
            with io.TextIOWrapper(f, newline="") as out:
                writer = csv.DictWriter(out, list(data[0]), lineterminator="\n")
                writer.writeheader()
                writer.writerows(data)


def grouped(data, value, label):
    by_count = defaultdict(list)
    for r in data:
        by_count[r[value]].append(r)
    for k, records in sorted(by_count.items()):
        worst = min(records, key=lambda r:r["visible"])
        yield dict(kind=label, units=k, cases=len(records), sites=min(r["sites"] for r in records),
                   visible=worst["visible"], area=worst["area"], band=worst.get("band", 0))


def compare_old(data, ev, joint, new):
    a = [(r["area"], r["sites"], r["light"], r["O"], r["d_light"])
         for r in data if r["closing"] <= 60000000000]
    b = [(r["area"], r["sites"], r["sites32"], r["O"], r["retreat32"])
         for r in read(ev/"outward.csv") if r["O"]]
    require(a == b, "first 60 billion")
    shared = ("area", "opening", "closing", "returns", "sites", "light", "O", "d_light")
    expected = [tuple(r[k] for k in shared) for r in data if r["closing"] > 130000000000]
    found = []
    count = 0
    for file in (joint/"output/earlier.csv.gz", joint/"output/shells.csv.gz", new/"data/fresh.csv.gz"):
        with gzip.open(file, "rt") as f:
            require(next(f).strip() == "area,opening,closing,returns,sites,sites32,O,quota0,retreat64",
                    "reference columns")
            for line in f:
                parts = line.strip().split(",")
                if parts[6] != "0":
                    found.append(tuple(map(int, parts[:7]+parts[8:])))
                count += 1
    require(count == 3100516 and found == expected, "all positive rows after 130 billion")
    print("Matched earlier positive rows through 60 billion and after 130 billion", len(a), len(found))


def windows(profile, d, t, kind):
    sites = [0]+list(accumulate(r[kind] for r in profile))
    requests = [0]+list(accumulate(r["clips"] for r in profile))
    worst = None
    maximum = None
    # For a fixed upper landing radius the tightest interval starts
    # at the largest earlier supply minus quota times earlier demand.
    for j, row in enumerate(profile):
        if not row["clips"]:
            continue
        lower = sites[max(0, j-d)]-64*requests[j]
        if maximum is None or lower > maximum[0]:
            maximum = (lower, j)
        a = maximum[1]
        have = sites[min(len(profile), j+1+t)]-sites[max(0, a-d)]
        need = requests[j+1]-requests[a]
        worst = min(worst or (10**15,), (have-64*need, a, j, need, have))
    return worst


def profiles(root, table, out):
    cases = defaultdict(list)
    for f in sorted(root.glob("?/profiles.csv")):
        for x in read(f):
            cases[x["area"]].append(x)
    checked = 0
    for f in sorted(root.glob("audit?/cases.csv")):
        for m, rows in groupby(read(f), key=lambda x:x["area"]):
            v = list(rows)
            require(m not in cases or v == cases[m], "snapshot reconstruction")
            cases[m] = v
            checked += 1
    require(checked == 12, "snapshot checks")
    probes, sharp = [], []
    for m, v in sorted(cases.items()):
        r = table[m]
        require([x["radius"] for x in v] == list(range(len(v))), "missing layer")
        for i, j in (("O","clips"), ("light","light"), ("sites","sites"), ("visible","visible"),
                     ("phase","phase")):
            require(sum(x[j] for x in v) == r[i], i)
        require(max(x["radius"] for x in v if x["clips"]) == r["R"], "landing peak")
        for x, y in zip(v[:r["R"]], v[1:]):
            require(x["sites"] + y["sites"] >= 3, "two-way travel")
        if m <= 55776:
            continue
        for kind, tag in (("visible","visible"), ("sites","all")):
            d, t = r["d_"+tag], r["t_"+tag]
            for axis, retreat, limit, expect in ((0,d,len(v),True), (0,d-1,len(v),False),
                                                (1,12,t,True), (1,12,t-1,False)):
                if retreat < 0 or limit < 0:
                    continue
                slack, a, b, n, supply = windows(v, retreat, limit, kind)
                require((slack >= 0) == expect, "two-sided test")
                probes.append(dict(area=m, full=int(tag=="all"), outward=axis, retreat=retreat,
                                   limit=limit, lo=a, hi=b, events=n, supply=supply, slack=slack))
        if m in (4043992, 4116658):
            seen = [0]+list(accumulate(x["visible"] for x in v))
            all_sites = [0]+list(accumulate(x["sites"] for x in v))
            need = [0]+list(accumulate(x["clips"] for x in v))
            for i, x in enumerate(v):
                if x["clips"]:
                    sharp.append(dict(area=m, radius=i, before=need[i], through=need[i+1],
                                      left=seen[max(i-12, 0)], right=seen[min(i+216, len(v))],
                                      left11=all_sites[max(i-11, 0)],
                                      right214=all_sites[min(i+215, len(v))],
                                      all_sites=all_sites[-1]))
    print("Full profiles, including independently reconstructed examples", len(cases), checked)
    compressed(out/"radial_profiles.csv.gz", [x for _, v in sorted(cases.items()) for x in v])
    save(out/"radial_windows.csv", probes)
    save(out/"radial_endpoints.csv", sharp)


def main(root, ev, joint, new, out):
    out.mkdir(parents=True, exist_ok=True)
    data, bands = [], []
    total = 0
    for piece in "abcdefghij":
        first, second = root/piece, root/("check"+piece)
        a, b = read(first/"radial.csv"), read(second/"test.csv")
        n, k = [(d/f).read_text().splitlines()[-1].split() for d, f in
                ((first,"progress.log"), (second,"run.log"))]
        require(n[0] == k[0] == "end" and n[1:3] == k[1:3] and n[-4:] == k[-4:], "endpoints")
        require(int(n[-1]) == len(a) == len(b), "total positives")
        total += int(n[-3])
        for x, y in zip(a, b):
            require(all(x[key] == y[key] for key in x.keys() & y.keys()), "independent scan")
            x.update(y)
            require(3*x["R"]+2 <= 2*x["sites"], "round trip")
            require(x["odd"] <= x["phase"] <= x["edges"] <= x["visible"] <= x["sites"],
                    "endpoint nesting")
            require(x["hidden_min"] == 0 if x["sites"] == x["visible"] else x["hidden_min"] >= 8,
                    "invisible site")
            require((x["d_all"] < 0) == (64*x["O"] > x["sites"]), "linear count")
            require((x["d_visible"] < 0) == (64*x["O"] > x["visible"]), "endpoint count")
        data.extend(a)
        bands.extend(read(second/"blocks.csv"))
    table = {r["area"]:r for r in data}
    require(total == 9780367 and len(data) == len(table) == 118718, "closed gaps")
    require(all(x["area"] < y["area"] and x["closing"] < y["opening"] for x,y in zip(data,data[1:])),
            "clock order")
    require({x["area"] for x in bands} == set(table), "band coverage")
    for m, items in groupby(bands, key=lambda x:x["area"]):
        r, v = table[m], list(items)
        require(len(set(x["band"] for x in v)) == len(v), "duplicate band")
        require(sum(x["clips"] for x in v) == r["O"], "units")
        require(max(x["band"] for x in v) == r["R"]//512, "outermost band")
        require(sum(x["visible"] for x in v) <= r["visible"], "non-reuse")
        require(min(x["visible"]-64*x["clips"] for x in v) == r["w512"], "least slack")
        for x in v:
            require(0 < x["clips"] and x["phase"] <= x["visible"] <= x["sites"], "supply")
            if x["band"] < r["R"]//512:
                require(x["sites"] >= (768 if x["band"] else 750), "inner band")
    print("Complete gaps, positives, charges", total, len(data), sum(x["O"] for x in data))
    compare_old(data, ev, joint, new)
    profiles(root, table, out)
    early = [r for r in data if r["area"] <= 55776]
    late = [r for r in data if r["area"] > 55776]
    active = [x for x in bands if x["area"] > 55776]
    failures = [x for x in data if 64*x["O"] > x["sites"]]
    print("Full area misses, last opening", len(failures), failures[-1]["area"])
    print("Endpoint misses", sum(x["d_visible"] < 0 for x in data))
    print("Full square misses", sum(x["O"]**2 > 40*x["sites"] for x in data))
    print("Light square misses", [x["area"] for x in data if x["O"]**2 > 40*x["light"]])
    print("Above 55776, positives and charges", len(late), sum(x["O"] for x in late))
    print("Paid by the farthest path alone", sum(128*x["O"] <= 3*x["R"]+2 for x in late))
    print("Positive retreat", sum(x["d_visible"] > 0 for x in late))
    print("Different retreat on full pool", sum(x["d_all"] != x["d_visible"] for x in late))
    for key in ("d_visible", "t_visible", "d_all", "t_all"):
        limit = max(x[key] for x in late)
        print(key, limit, [x["area"] for x in late if x[key] == limit])
    for width in (128,256,384,512,768,1024):
        bad = [x["area"] for x in late if x["w"+str(width)] < 0]
        print("Width", width, "misses", len(bad), *(bad if len(bad) <= 3 else []))
    print("Occupied bands, dense bands, gaps with dense bands", len(active),
          sum(x["clips"]>=12 for x in active), len({x["area"] for x in active if x["clips"]>=12}))
    low = min(active, key=lambda x:x["visible"]/x["clips"])
    print("Tightest occupied band", *(f"{k}={v}" for k,v in low.items()))
    print("Phase-only band misses", [(x["area"],x["band"]) for x in active
                                     if x["phase"] < 64*x["clips"]])
    compressed(out/"radial_gaps.csv.gz", data)
    compressed(out/"radial_bands.csv.gz", bands)
    save(out/"radial_minima.csv", list(grouped(late, "O", 0))+list(grouped(active, "clips", 1)))
    save(out/"radial_early.csv", [dict(area=x["area"], sites=x["sites"], O=x["O"],
                                      visible=x["visible"]) for x in early])


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
