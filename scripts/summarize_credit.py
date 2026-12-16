"""Verify marginal and credit arithmetic, including a compact physical check."""
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import sys

from summarize_records import read, require
from sync_certificate import M, load, step


def short(ev, table):
    """Compare piece 194 and every (site, length, single count) at area M."""
    _, _, core, _, counts, (a, path, returns) = load(ev)
    records = [r for r in read(ev/"spread_records.csv") if r["area"] == M]
    blocked = {i for r in records for i in range(r["opening"], r["closing"]+1)}
    suppliers = {(r["x"], r["y"]) for r in records}

    def light_neighbours(xs):
        return {step(x, d) for x in xs for d in range(4) if 0 < counts[step(x, d)] <= 32}

    first = light_neighbours(core)
    second = light_neighbours(first) - first
    size, miss, reach, joint = Counter(), Counter(), Counter(), Counter()
    pieces = defaultdict(list)
    for i, (start, stop) in enumerate(zip(returns, returns[1:]), 1):
        if i in blocked:
            continue
        contacts = Counter(path[start-a:stop-a])
        single = {x for x in contacts if contacts[x] == 1}
        double = {x for x in contacts if contacts[x] == 2}
        require(len(single) + 2*len(double) == stop-start, "multiplicity")
        key = stop-start, len(single)
        pieces[key].append(i)
        size[key] += 1
        miss[key] += not bool(suppliers & double)
        targets = set()
        for cells, ring in ((core, first), (first, second)):
            targets.update(step(x, d) for x in double & cells for d in range(4)
                           if step(x, d) in ring)
        reach.update((z, key) for z in targets)
        if suppliers & double:
            joint.update(targets)
        if i == 194:
            require((start, stop) == (50136821904, 50136822164), "return clocks")
            require({x for x, y in single if y == -2} == {-11, -6, -2, 1}, "row singles")
            require({x for x, y in double if y == -2} == {-10, -9, -8, -7, -1, 0},
                    "row doubles")
            require((0, -2) in suppliers and (-9, -2) in core and (-9, -1) in targets and
                    counts[-9, -1] == 23, "physical inputs for piece194")
    require(pieces[260, 160] == [194, 310] and pieces[164, 92] == [661, 1082], "two pairs")
    actual = {(z, k): (size[k], miss[k], v) for (z, k), v in reach.items()}
    reported = {((r["x"], r["y"]), (r["length"], r["singles"])):
                (r["size"], r["miss"], r["reach"]) for r in table if r["area"] == M}
    require(actual == reported and len(actual) == 1964, "all centre histograms")
    require(sum(min(3, v) for v in joint.values()) == 593, "direct credits")


def examples(table):
    for m, target in ((1098584, 82), (3830724, 592)):
        seen = set()
        classes = {}
        forced = Counter()
        for r in table:
            if r["area"] != m:
                continue
            z = r["x"], r["y"]
            key = r["length"], r["singles"]
            require((z, key) not in seen, "duplicate histogram")
            seen.add((z, key))
            info = r["size"], r["miss"]
            require(classes.setdefault(key, info) == info, "supplier counts")
            forced[z] += max(0, r["reach"]-r["miss"])
        require(sum(min(3, k) for k in forced.values()) == target, "forced credits")


def check(ev, result):
    table = read(result/"credit_examples.csv")
    short(ev, table)
    examples(table)
    print("Checked the compact tape, piece 194 and both marginal examples.")
    old = read(ev/"heavy.csv")
    new = read(result/"credit_extension.csv")
    require(len(old) == 26118 and len(new) == 6479, "heavy rows")
    prev = 120000000000
    for x in new:
        t = x["B"] + x["S"]
        require(prev < x["opening"] < x["closing"] < 180000000000 and x["H"] > 0, "window")
        prev = x["closing"]
        require(x["once"] + x["twice"] <= x["sites"] <= t <= x["light"], "coverage")
        require(x["I3"] + 2*x["once"] + x["twice"] == 3*x["sites"], "lost credits")
        require(x["I3"] <= x["inclusive"] <= x["raw"] <= 3*t, "unrestricted cap")
        require(x["I3"] <= x["touch"] <= x["open"] <= x["raw"], "free cap")
        require(x["I3"] <= x["odd"] + x["even"] <= 2*x["I3"], "parity classes")
    print("New positive H rows", len(new), "unconditional misses",
          sum(x["I3"] < 3*x["H"]**2 for x in new))
    print("Ring capacity misses before and after 120 billion",
          sum(x["frontier"] + x["outer"] < x["H"]**2 for x in old),
          sum(x["B"] + x["S"] < x["H"]**2 for x in new))
    keys = [(x["area"], x["H"], x["union"], x["frontier"]+x["outer"])
            for x in old if x["union"] < x["H"]**2]
    keys.extend((x["area"], x["H"], x["U"], x["B"]+x["S"])
                for x in new if x["U"] < x["H"]**2)
    data = read(result/"credit_radii.csv")
    bins = read(result/"credit_lengths.csv")
    require(keys == [(x["area"], x["H"], x["U"], x["B2"]) for x in data], "residual rows")
    require(len(set(x["area"] for x in data)) == len(data) == 843, "unique areas")
    grouped = defaultdict(list)
    for b in bins:
        require(0 < b["lo"] and not (b["lo"] & (b["lo"]-1)), "power of two")
        require(0 <= b["joint"] <= min(b["supplier"], b["centre"]) and
                b["supplier"] + b["centre"] <= b["joint"] + b["free"], "joint")
        grouped[b["area"]].append(b)
    require(set(grouped) == {r["area"] for r in data}, "bin keys")
    for x in data:
        group = grouped[x["area"]]
        require(len(set(b["lo"] for b in group)) == len(group), "bin uniqueness")
        for k in ("free", "supplier", "centre", "joint"):
            require(x[k] == sum(b[k] for b in group), "bin totals")
        require(x["I3"] == 3*x["sites"]-2*x["once"]-x["twice"] <= 3*x["B2"], "deficit")
        require(max(x["alone"], x["shared"]) <= x["shape"] <= x["alone"]+x["shared"],
                "singleton classes")
        for sequence in ([f"r{i}" for i in range(1, 9)], ["dyadic", "exact", "shape"],
                         ["w1024", "w256", "w64", "w16", "exact", "shape"]):
            values = [x[k] for k in sequence] + [x["I3"]]
            require(values == sorted(values), "monotonicity")
    def baseline(b):
        return Fraction(b["supplier"]*b["centre"], b["free"])
    for part in (data[:719], data[719:], data):
        print("Residual rows", len(part))
        print("Totals", *(f"{k}={sum(x[k] for x in part)}" for k in
              ("free", "singles", "doubles", "supplier", "centre", "joint", "incidences",
               "I3", "classes", "singletons", "shape")))
        print("Passing", *(f"{k}={sum(x[k] >= 3*x['H']**2 for x in part)}" for k in
              ("dyadic", "w1024", "w256", "w64", "w16", "exact", "shape", "alone", "shared",
               "r1", "r2", "r3", "r4", "I3")))
        by_length = [sum(map(baseline, grouped[x["area"]])) for x in part]
        print("Overlap expected under gap mixing and length-bin mixing",
              round(sum(map(float, map(baseline, part))), 3), round(sum(map(float, by_length)), 3))
        print("Below bin expectation", sum(x["joint"] < b for x, b in zip(part, by_length)))
    for k in ("exact", "shape", "r3", "r4", "I3"):
        print(k, "misses", [x["area"] for x in data if x[k] < 3*x["H"]**2])


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))
