"""Compare the independent replays and prepare the finite two-ended assignment."""
import hashlib
import sys
from collections import defaultdict
from itertools import groupby
from pathlib import Path

from summarize_records import read, require, save

TARGET = 3_830_724
CONTROLS = {298634, 368482, 1166318, 1434966, 1802580, 2398142,
            2538664, 3355638, TARGET, 3890988}


def ends(t, limit):
    if 0 < t["first"] and t["first"] - t["start"] <= limit+1:
        yield (t["fx"], t["fy"]), "out"
    if 0 < t["last"] and t["stop"] - t["last"] <= limit+1:
        yield (t["lx"], t["ly"]), "back"


def choices(trips, limit):
    options = defaultdict(set)
    direct = {"out": set(), "back": set()}
    for i, t in enumerate(trips):
        for site, side in ends(t, limit):
            direct[side].add(site)
            options[site].add(i)
    return options, direct


def prepare(trips):
    options, _ = choices(trips, 2)
    singles = [p for p, ids in options.items() if len(ids) == 1]
    require(len(singles) == 1, "expect one isolated obligation")
    solo = singles[0]
    fixed = next(iter(options[solo]))
    rows = []
    for p in [solo] + sorted(set(options)-{solo}):
        if p == solo:
            a = b = fixed
        else:
            a, b = sorted(options[p]-{fixed})[:2]
        rows.append(dict(x=p[0], y=p[1], one=a, two=b))

    # An explicit injection, checked again by Lean alongside the capacity proof.
    owner = {}

    def choose(i, used):
        row = rows[i]
        for j in (row["one"], row["two"]):
            if j in used:
                continue
            used.add(j)
            if j not in owner or choose(owner[j], used):
                owner[j] = i
                row["chosen"] = j
                return True
        return False

    for i in range(len(rows)):
        require(choose(i, set()), "unmatched site")
    require(len(owner) == len(options) == len(rows), "reuse")
    return rows


def check_paths(raw, cases):
    for m, group in groupby(raw, key=lambda t: t["area"]):
        c = cases[m]
        trips = list(group)
        require(len(trips) == c["depart"]-c["unfinished"], "completed trips")
        prev = c["opening"]
        for t in trips:
            require(prev <= t["start"] < t["stop"]-1 < c["closing"]-1, "clock order")
            prev = t["stop"]
            for side in ("first", "last"):
                if t[side]:
                    require(t["start"]+1 < t[side] < t["stop"]-1, "end clock")
            if t["first"] and t["last"]:
                require(t["first"] <= t["last"], "inverted ends")
        require(sum(t["stop"]-t["start"] == 2 for t in trips) == c["instant"], "immediate")


def main(scan, audit, ev, out):
    out.mkdir(parents=True, exist_ok=False)
    heavy = {r["area"]: r for r in read(ev/"heavy.csv")}
    rows = read(scan/"turns.csv")
    detail = read(scan/"sites.csv")
    independent = read(audit/"cases.csv")
    all_trips = read(audit/"trips.csv")
    needed = {m for m, r in heavy.items() if r["H"]**2 > r["union"]}
    require(len(heavy) == 26118 and len(needed) == 719 and
            [r["area"] for r in rows] == sorted(needed | CONTROLS), "scan coverage")
    by_area = {r["area"]: r for r in rows}
    for m, r in by_area.items():
        h = heavy[m]
        for k, source in [("closing","closing"), ("H","H"), ("U","union"),
                          ("B","frontier"), ("outer","outer")]:
            require(r[k] == h[source], "old count mismatch")
        require(r["depart"] == sum(r[k] for k in ("instant","lateral","deep","foreign","unfinished"))
                and r["instant"] == r["corner_back"] + r["bay_back"], "trip split")
        require(r["corner_visits"] == r["corner_back"]+r["through"]+r["idle"] and
                abs(r["corner_visits"]-2*r["through"]) <= 2*r["corners"] and
                r["corner_streak"] <= 2 and r["streak"] <= 32, "turn cycle")
        require(r["direct_sites"] <= r["first_sites"] <= r["out_sites"] <=
                r["either_sites"] <= r["outer"] and r["in_sites"] <= r["either_sites"]
                and r["complete_sites"] <= r["deep"], "contact inclusion")
    require({r["area"] for r in independent} == CONTROLS-{3355638}, "window selection")
    for r in independent:
        for k, v in r.items():
            if k == "component":
                require(v == heavy[r["area"]][k], "component area")
            else:
                require(v == by_area[r["area"]][k], f"direction audit {r['area']} {k}")
    for m, group in groupby(detail, key=lambda r: r["area"]):
        cells = list(group)
        require(len(cells) == by_area[m]["B"] and
                sum(c["back"] for c in cells) == by_area[m]["instant"], "site totals")
        for c in cells:
            same, thru = c["back"]+c["other"], c["leave"]+c["enter"]
            require(same+thru == c["visits"] <= 32, "site visits")
            if c["mask"] in (3,6,9,12):
                require(abs(same-thru) <= 2 and c["streak"] <= 2, "elbow")
            elif bin(c["mask"]).count("1") < 3:
                require(c["back"] == 0, "ineligible")
    check_paths(all_trips, by_area)
    trips = [t for t in all_trips if t["area"] == TARGET]
    selected = prepare(trips)
    residual = [r for r in rows if r["area"] in needed]
    save(out/"ring_turns.csv", rows)
    save(out/"ring_sites.csv", detail)
    save(out/"ring_trips.csv", trips)
    save(out/"ring_choices.csv", selected)
    save(out/"ring_cases.csv", independent)
    with (out/"ring_summary.txt").open("w") as f:
        for path in (scan/"turns.csv",scan/"sites.csv",audit/"cases.csv",audit/"trips.csv"):
            print(path.name, "sha256", hashlib.sha256(path.read_bytes()).hexdigest(), file=f)
        print("residual", len(residual), "controls outside residual", len(rows)-len(residual), file=f)
        for name in ("depart","instant","corner_back","bay_back","lateral","deep",
                     "foreign","unfinished","direct","corners","bays"):
            print(name, sum(r[name] for r in residual), file=f)
        print("streak of 32", sum(r["streak"] == 32 for r in residual), file=f)
        for name in ("direct_sites","first_sites","complete_sites","out_sites","in_sites","either_sites"):
            print(name, "short of outer", sum(r[name] < r["outer"] for r in residual),
                  "misses", [r["area"] for r in residual if r["H"]**2 > r["B"]+r[name]], file=f)
        print("area", TARGET, "completed", len(trips), file=f)
        for limit in (1,2,3,32):
            opts, direct = choices(trips, limit)
            print("limit",limit,"out",len(direct["out"]),"back",len(direct["back"]),
                  "union",len(opts),"at least twice",sum(len(ids)>=2 for ids in opts.values()),
                  "trips",len(set.union(*opts.values())), file=f)


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
