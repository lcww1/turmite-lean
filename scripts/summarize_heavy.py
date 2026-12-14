"""Cross-check the physical cuts, heavy records and spatial support counts."""
import hashlib
import sys
from itertools import groupby
from pathlib import Path

from summarize_records import read, require, save

CUT = 60_000_000_000
KEYS = ("area closing sites32 H offers dark empty_min empty_max close both "
        "excursion union origin component frontier medium outer").split()


def check_audit(audit, index, older, out):
    cases = read(audit / "examples.csv")
    offers = read(audit / "offers.csv")
    require([r["area"] for r in cases] ==
            [64, 368482, 1802580, 2538664, 204, 298634, 1166318,
             1434966, 2398142, 3830724, 3890988], "case order")
    for row in cases:
        area = row["area"]
        prior = older[area]
        require((row["closing"], row["sites32"], row["H"]) ==
                (prior["closing"], prior["sites32"], prior["heavy"]), "older row")
        if row["H"]:
            scan = index[area]
            for key in row.keys() & scan.keys():
                require(row[key] == scan[key], f"independent {key} at {area}")
        data = [o for o in offers if o["area"] == area]
        require(len(data) == row["offers"], "candidate count")
        H = lo = hi = groups = 0
        for group, it in groupby(data, lambda o: o["group"]):
            batch = list(it)
            h, q = len(batch), batch[0]["q"]
            groups += 1
            require(groups == group and h > q and
                    all((o["h"], o["q"]) == (h, q) for o in batch) and
                    len({(o["x"], o["y"]) for o in batch}) == h, "group")
            d = sum(o["light_visits"] == 0 for o in batch)
            H += h-q
            lo += max(0, d-q)
            hi += min(d, h-q)
        require((H, lo, hi, groups) ==
                (row["H"], row["empty_min"], row["empty_max"], row["groups"]), "demand")
        lit = sum(o["light_visits"] > 0 for o in data)
        external = sum(o["core"] == 0 for o in data)
        require((lit, external) == (row["lit"], row["external"]) and H-lo <= lit and
                lit+external <= row["crossings"] <= row["width"]*row["paid"] and
                row["paid"] <= 32*row["covered"] <= 32*row["medium"], "boundary budget")
        for o in data:
            require(row["opening"] <= o["from"] < o["to"] < row["closing"] and
                    o["opening"] < o["contact"] < o["closing"] and
                    (o["closing"]-o["opening"]) % 2 and o["reads"] > 32 and
                    (o["core"] == 1 or o["light_visits"] >= 2), "span")
            for side, dx, dy in [("ne",1,1), ("se",1,-1), ("sw",-1,-1), ("nw",-1,1)]:
                x = dx * (o[side+"_x"] - o["x"])
                y = dy * (o[side+"_y"] - o["y"])
                n, k = o[side+"_len"], o[side+"_reads"]
                require(x >= 0 and y >= 0 and 0 < n == x+y and 7 <= k <= 32 and
                        o["reads"]+2 <= 4**n * (k+2), "route")
        require(max(row["excursion"], row["medium"]) <= row["with_rim"] <=
                row["hull_rim"] <= row["sites32"] and
                row["union"] <= row["hull_rim"] <= row["union"]+row["medium"], "overlap")
    require(sum(c["offers"] for c in cases) == len(offers), "extra offers")
    save(out / "heavy_cases.csv", cases)
    save(out / "heavy_offers.csv", offers)


def report(f, name, rows):
    print(name, len(rows), "first", rows[0]["closing"], "last", rows[-1]["closing"], file=f)
    for key in ("H", "offers", "active", "partial", "dark", "empty_min", "empty_max"):
        print(key, "total", sum(r[key] for r in rows),
              "positive", sum(r[key] > 0 for r in rows),
              "max", max(r[key] for r in rows), file=f)
    for key in ("close", "open", "both", "three", "excursion", "union", "sites32"):
        bad = [r for r in rows if r["H"]**2 > r[key]]
        print(key, "empty", sum(not r[key] for r in rows), "below H^2", len(bad),
              "largest H missed", max((r["H"] for r in bad), default=0), file=f)
    for key in ("excursion", "union"):
        for two in (False, True):
            def bound(r):
                return max(r[key], r["frontier"] + (r["outer"] if two else 0))
            bad = [r["area"] for r in rows if r["H"]**2 > bound(r)]
            print("max", key, "two rings" if two else "one ring", "failures", bad, file=f)
    print("smallest origin count", min(r["origin"] for r in rows), file=f)
    print("boundary sites below seven", sum(r["frontier"]-r["medium"] for r in rows), file=f)


def main(scan, boundary, audit, ev, out):
    out.mkdir(parents=True, exist_ok=False)
    older = {r["area"]: r for r in read(ev / "older.csv")}
    prior = [r for r in older.values() if r["heavy"]]
    rows = read(scan / "access.csv")
    front = read(boundary / "frontier.csv")
    require(len(older) == 81625 and len(rows) == len(front) == len(prior) == 26118, "coverage")
    for r, b, p in zip(rows, front, prior):
        for k in ("area", "closing", "sites32", "H"):
            require(r[k] == b[k] == p["heavy" if k == "H" else k], "census join")
        r.update(b)
        require(0 < r["H"] == r["dark"] + r["mixed"] <= r["offers"] and
                0 <= r["empty_min"] <= r["empty_max"] <= r["H"] and
                0 < r["active"] <= r["groups"] <= r["H"], "active groups")
        require(r["close"] <= r["distinct_sum"] <= r["light_visits"] <= 32*r["close"] and
                r["excursion"] <= r["interval_visits"] <= 32*r["excursion"] and
                max(r["open"], r["close"]) <= r["both"] <= r["three"] <= r["union"] and
                max(r["three"],r["excursion"]) <= r["union"] <= r["sites32"] and
                r["union"] <= r["three"] + r["excursion"] and
                r["frontier"]+r["outer"] <= r["sites32"] and
                r["component"]+r["sites32"] <= r["sites"], "support")
    index = {r["area"]: r for r in rows}
    pieces = read(scan / "pieces.csv")
    for area, it in groupby(pieces, lambda p: p["area"]):
        ps = list(it)
        row = index[area]
        require(len(ps) == row["active"] and sum(p["H"] for p in ps) == row["H"] and
                sum(p["H"] for p in ps if not p["light_visits"]) == row["dark"] and
                sum(p["distinct_light"] for p in ps) == row["distinct_sum"], "active pieces")
    check_audit(audit, index, older, out)
    save(out / "heavy.csv", rows, KEYS)
    with (out / "heavy_summary.txt").open("w") as f:
        for path in (scan / "access.csv", scan / "pieces.csv", boundary / "frontier.csv",
                     audit / "examples.csv", audit / "offers.csv"):
            print(path.name, "sha256", hashlib.sha256(path.read_bytes()).hexdigest(), file=f)
        report(f, "original", [r for r in rows if r["closing"] < CUT])
        report(f, "extension", [r for r in rows if r["closing"] >= CUT])
        report(f, "combined", rows)


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
