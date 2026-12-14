"""Check both census ranges, the six independent walks and the earlier tables."""
import csv
import hashlib
import sys
from fractions import Fraction
from itertools import groupby
from pathlib import Path

from older_certificates import key
from summarize_records import read, require, save

CUT = 60_000_000_000
END = 120_000_000_000


def integers(path):
    with path.open() as f:
        for row in csv.DictReader(f):
            yield {k: int(v) for k, v in row.items()}


def ratios(r):
    s, v, m, h = (r[k] for k in ("sites32", "V", "matched_all", "heavy"))
    require(s > 0 or v == 0, "positive gain without light sites")
    return (Fraction(5*v*v, max(1, 11*s)), Fraction(325*(m*m+64*(v-m)**2), max(1, 704*s)),
            Fraction(35*(3*(v-h)**2+4*h*h), max(1, 132*s)))


def report(rows, label, f):
    print(label, "gaps", len(rows), "positive", sum(bool(r["V"]) for r in rows), file=f)
    print("first and last closing clock", rows[0]["closing"], rows[-1]["closing"], file=f)
    for k in ("V", "events", "offers", "inward", "distinct", "reused", "no_growth",
              "forced_static", "matched_all", "mandatory", "matched_light", "repeated_light", "heavy"):
        print(k, sum(r[k] for r in rows), file=f)
    print("gaps forcing reuse", sum(r["mandatory"] > 0 for r in rows), file=f)
    tests = list(map(ratios, rows))
    for j, title in enumerate(("square", "distinct", "frequency")):
        i = max(range(len(rows)), key=lambda i: tests[i][j])
        fails = [r["area"] for r, x in zip(rows, tests) if x[j] > 1]
        print(title, "highest ratio", round(float(tests[i][j]), 9), "at", rows[i]["area"],
              "exceptions", fails, file=f)


def main(scan, audit, cert, ev, out):
    raw = scan / "older.csv"
    metadata = {k: int(v) for k, v in (p.split("=") for p in (scan / "summary.txt").read_text().split())}
    data = list(integers(raw))
    require(metadata["steps"] == END and metadata["measured"] == len(data) and
            len(data) + metadata["no_return"] + 1 == metadata["area"], "cutoff")
    base = [r for r in data if r["closing"] < CUT]
    later = data[len(base):]
    require(len(base) == 56598 and later and base[-1]["closing"] < CUT <= later[0]["closing"], "split")
    for r, t, u in zip(base, integers(ev / "survival.csv"), integers(ev / "outward.csv"), strict=True):
        require(r["area"] == t["area"] == u["area"] and r["V"] == t["remote_A"] and
                r["sites"] == u["sites"] and r["sites32"] == u["sites32"], "earlier census")
    last = clock = 0
    for r in data:
        v, m, l, h, rr = (r[k] for k in ("V", "matched_all", "matched_light", "heavy", "repeated_light"))
        require(last < r["area"] and clock < r["closing"] < END, "order")
        last, clock = r["area"], r["closing"]
        require(v+r["inward"] == r["offers"] == r["distinct"]+r["reused"] and
                r["reused"] == r["no_growth"]+r["growth"] and r["forced_static"] <= r["no_growth"],
                f"old offers at {last}")
        require(l+rr+h == v and l <= m <= v and v-m <= r["forced_repeat"] <= r["reused"] and
                l <= r["light"] <= r["sites32"] and l+rr <= 16*l, f"matching at {last}")
        r["mandatory"] = v-m
    index = {r["area"]: r for r in data}
    samples = read(audit / "examples.csv")
    require(len(samples) == 6, "independent sample")
    for sample in samples:
        m = sample["area"]
        require(all(index[m][k] == v for k, v in sample.items()), f"independent example {m}")
    src = sorted(read(scan / "offers.csv"), key=lambda r: (*key(r), r["y"], r["x"]))
    dest = sorted(read(cert / "older_offers.csv"), key=lambda r: (*key(r), r["y"], r["x"]))
    require(len(src) == len(dest) == 6300, "detailed site count")
    for a, b in zip(src, dest):
        require(all(b[k] == v for k, v in a.items()), "different supplier")
    for m, lines in groupby(read(cert / "older_lines.csv"), key=lambda v: v["area"]):
        group = list(lines)
        require(len(group) == index[m]["active"], "lines")
        for k in ("V", "matched_all", "mandatory", "matched_light", "repeated_light", "heavy"):
            require(sum(r[k] for r in group) == index[m][k], f"certificate {m} {k}")
    out.mkdir()
    cases = {r["area"] for r in samples}
    for rows in (base, later):
        cases.update(max(rows, key=lambda r: ratios(r)[j])["area"] for j in range(3))
        cases.update(max(rows, key=lambda r: r[k])["area"] for k in ("V", "max_load", "mandatory"))
    save(out / "older_cases.csv", [index[m] for m in sorted(cases)])
    save(out / "older.csv", data, "area closing sites32 V matched_all matched_light repeated_light heavy".split())
    with (out / "older_summary.txt").open("w") as f:
        print("raw sha256", hashlib.sha256(raw.read_bytes()).hexdigest(), file=f)
        print((scan / "summary.txt").read_text().strip(), file=f)
        report(base, "original", f)
        report(later, "extension", f)


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
