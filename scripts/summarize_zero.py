"""Cross-check the zero-deficit census and the independent direction audit."""
import hashlib
import sys
from collections import Counter, defaultdict
from pathlib import Path

from summarize_records import read, require, save


def late(audit, ev, out, r, log):
    cols = "piece axis coordinate entry outward inward".split()
    events = sorted(read(audit / "events.csv"),
                    key=lambda x: (x["piece"], x["axis"], x["coordinate"]))
    line_rows = read(ev / "record_lines.csv")
    project = lambda v: tuple(v[k] for k in cols)
    require(list(map(project, events)) == sorted(project(v) for v in line_rows
                                                 if v["entry"] == v["threshold"]),
            "different at-level records")
    last = {}
    for v in line_rows:
        key = v["axis"], v["coordinate"]
        v["prior"] = last.get(key, -1)
        last[key] = v["piece"]
    prior = {project(v): v["prior"] for v in line_rows}
    counts, credits, repeats, forced = Counter(), Counter(), Counter(), Counter()
    streaks = defaultdict(list)
    for v in events:
        prev, paid, piece = v["last_change"], v["last_record"], v["piece"]
        require(-1 <= paid <= prev < piece and paid == prior[project(v)]
                and 0 <= v["balanced"] < piece - prev, "predecessor order")
        tag = ("seed" if prev < 0 else "tie" if prev != paid else
               "adjacent" if prev + 1 == piece else "delayed")
        surplus = v["outward"] - v["inward"]
        counts[tag] += 1
        credits[tag] += surplus
        repeats[tag] += v["old"]
        forced[tag] += max(0, v["old"] - v["inward"])
        require(0 <= v["old"] <= v["outward"] and
                (piece > v["first"] or not v["old"]), "source count")
        streaks[v["axis"], v["coordinate"], v["first"]].append(v)
    for (_, _, first), vs in streaks.items():
        require(vs[0]["piece"] == first and
                all(b["last_change"] == a["piece"] for a, b in zip(vs, vs[1:])), "run")
    require(len(streaks) == r["runs"] and max(map(len, streaks.values())) == r["max_length"]
            and max(sum(v["outward"] - v["inward"] for v in vs)
                    for vs in streaks.values()) == r["max_gain"], "streak totals")
    require(len(events) == r["at_high"] and sum(repeats.values()) == r["reused"]
            and sum(forced.values()) == r["forced"], "old sources")
    print("late class records gain repeated forced", file=log)
    for tag in ("seed", "tie", "adjacent", "delayed"):
        require(r[tag] == credits[tag], "wrong class")
        print(tag, counts[tag], credits[tag], repeats[tag], forced[tag], file=log)
    print("late longest wait", max(v["piece"] - v["last_change"] for v in events
                                   if v["last_change"] == v["last_record"] >= 0), file=log)
    for positive in (False, True):
        delay = [v for v in events if v["piece"] > v["last_change"] + 1 and
                 v["last_change"] == v["last_record"] >= 0 and bool(v["balanced"]) == positive]
        require(all(0 <= v["carried"] <= v["outward"] for v in delay), "opening time")
        print("balanced" if positive else "silent", "records carry new inward min_carry min_new",
              len(delay), sum(v["carried"] for v in delay),
              sum(v["outward"] - v["carried"] for v in delay),
              sum(v["inward"] for v in delay),
              sum(max(0, v["carried"] - v["inward"]) for v in delay),
              sum(max(0, v["outward"] - v["carried"] - v["inward"]) for v in delay), file=log)
    pairs = [v for v in read(ev / "record_mirrors.csv") if v["area"] == r["area"]
             and v["upper_deficit"] == v["lower_deficit"] == 0]
    for v in pairs:
        require(2*(v["upper_gain"] - v["lower_gain"]) ==
                v["upper_correction"] - v["lower_correction"], "mirror spread")
    print("late simultaneous level pairs, gain, absolute difference", len(pairs),
          sum(v["upper_gain"] + v["lower_gain"] for v in pairs),
          sum(abs(v["upper_gain"] - v["lower_gain"]) for v in pairs), file=log)
    save(out / "zero_events.csv", events)


def main(raw, audit, ev, out):
    out.mkdir()
    data = read(raw)
    records, peaks, outward = (read(ev / (k + ".csv")) for k in ("records", "peaks", "outward"))
    require(len(data) == len(records) == len(peaks) == len(outward) == 56598, "census size")
    index = {v["area"]: v for v in data}
    require(list(index) == sorted(index) and len(index) == len(data), "area order")
    ks, cs, tests = [], [], []
    for v, r, p, o in zip(data, records, peaks, outward):
        m, s, a, b = (v[k] for k in ("area", "sites32", "A", "B"))
        require(m == r["area"] == p["area"] == o["area"] and s == o["sites32"] and
                a == r["at_high_gain"] and a + b == p["boundary"], f"old rows {m}")
        t, j, w = v["seed"] + v["tie"], v["adjacent"], v["delayed"]
        require(t + j + w == a == v["outward"] - v["inward"] and v["balanced"] <= w and
                v["forced"] <= v["reused"] <= v["outward"] and
                v["runs"] <= v["at_high"] <= a, f"split {m}")
        require(a <= v["full"] <= v["half"] <= v["three_eighths"] <= v["quarter"] and
                v["half"] <= v["floor_half"] and a <= v["cap4"] <= v["cap3"] <=
                v["cap2"] <= v["cap1"], f"cap order {m}")
        k = 4*(t*t + j*j) + 2*w*w
        e = p["adjacent"] - p["peak"] + o["O"] - p["boundary"]
        tests.append((3*k / max(1, 40*s), m, 3*k, 40*s))
        if k + 2*b*b + 6*e*e > 24*s:
            ks.append(m)
        if v["three_eighths"]**2 + 2*b*b + 6*e*e > 24*s:
            cs.append(m)
    examples = read(audit / "examples.csv")
    require(sorted(x["area"] for x in examples) == [64, 204, 368482, 1434966, 1802580, 2538664],
            "independent coverage")
    for ex in examples:
        require(all(index[ex["area"]][k] == v for k, v in ex.items()), f"audit {ex['area']}")
    save(out / "zero.csv", data, "area seed tie adjacent delayed quarter three_eighths half full".split())
    save(out / "zero_cases.csv", [index[m] for m in sorted(x["area"] for x in examples)])
    save(out / "zero_depths.csv", sorted(read(audit / "depths.csv"),
                                        key=lambda v: (v["area"], v["axis"], v["coordinate"])))
    with (out / "zero_summary.txt").open("w") as log:
        print("raw sha256", hashlib.sha256(raw.read_bytes()).hexdigest(), file=log)
        print("gaps", len(data), file=log)
        for k in list(data[0])[2:11]:
            print(k, sum(v[k] for v in data), file=log)
        print("cap overcounted_gaps extra_gain failed_separate_test", file=log)
        for k in list(data[0])[17:]:
            print(k, sum(v[k] > v["A"] for v in data), sum(v[k] - v["A"] for v in data),
                  sum(3*v[k]**2 > 40*v["sites32"] for v in data), file=log)
        print("quarter exceptions", [v["area"] for v in data
                                     if 3*v["quarter"]**2 > 40*v["sites32"]], file=log)
        print("tightest source test, area, 3K, 40s32", *max(tests)[1:], file=log)
        print("source joint exceptions", ks, file=log)
        print("three eighths joint exceptions", cs, file=log)
        late(audit, ev, out, index[2538664], log)


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
