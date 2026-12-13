"""Check the phase replay against the preceding tables and the sign-word audit."""
import csv
import hashlib
import sys
from pathlib import Path


def read(path):
    with path.open(newline="") as f:
        return [{k: int(v) if k != "axis" else v for k, v in r.items()}
                for r in csv.DictReader(f)]


def save(path, data, fields=None):
    with path.open("w", newline="") as f:
        out = csv.DictWriter(f, fields or list(data[0]), lineterminator="\n", extrasaction="ignore")
        out.writeheader()
        out.writerows(data)


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def fails(r, key):
    return r[key]**2 + 9*(r["O"]-r["peak"])**2 > 36*r["sites32"]


def main(replay, audit, evidence, out):
    summary = replay.with_name("summary.txt").read_text()
    check(summary.strip() == (evidence / "outward_summary.txt").read_text().splitlines()[0], "clock")
    rows = read(replay)
    old = read(evidence / "outward.csv")
    check(len(rows) == len(old) == 56598, "size")
    cases = {c["area"]: c for c in read(evidence / "outward_cases.csv")}
    words = read(audit)
    sample = {w["area"]: w for w in words}
    check(len(sample) == len(words) == 5, "word audit")
    detailed = []
    for r, prior in zip(rows, old):
        m = r["area"]
        check(all(r[k] == prior[k] for k in ("area", "O", "sites", "sites32")), m)
        check(0 <= r["final"] <= r["boundary"] <= r["peak"] <= r["O"] and
              r["peak"] <= r["adjacent"] <= r["lap_bound"] and
              2*r["peak"] + 2*r["bands"] == r["raw_at"] + r["tail_at"], m)
        if m in cases:
            c = cases.pop(m)
            check((r["opening"], r["closing"], r["returns"], r["peak"]) ==
                  (c["opening"], c["closing"], c["returns"], c["initial_peak"]), m)
        if m in sample:
            w = sample[m]
            check(all(w[k] == r[k] for k in w.keys() & r.keys()) and
                  w["rebound"] + w["peak"] == r["O"], m)
            levels = [w[k] for k in ("lap_bound", "adjacent", "round2", "round4",
                                      "round8", "round16", "peak")]
            check(levels == sorted(levels, reverse=True), m)
        if m in sample or fails(r, "lap_bound") or m in (55776, 59300, 88124, 4236194):
            detailed.append(r)
    check(not cases and sample.keys() <= {r["area"] for r in detailed}, "missing overlap")
    out.mkdir(exist_ok=True)
    save(out / "peaks.csv", rows, ["area", "boundary", "peak", "adjacent", "lap_bound"])
    save(out / "peak_cases.csv", detailed)
    save(out / "peak_words.csv", words)
    with (out / "peak_summary.txt").open("w") as f:
        print(summary.rstrip(), file=f)
        print("full replay sha256", hashlib.sha256(replay.read_bytes()).hexdigest(), file=f)
        for label, group in (("all return gaps", rows),
                             ("m > 59300", [r for r in rows if r["area"] > 59300])):
            print(label, len(group), file=f)
            for key in ("O", "peak", "adjacent", "lap_bound", "boundary", "final",
                        "active", "raw_at", "tail_at", "bands", "raw_loss", "column0", "tail_only"):
                print(key, sum(r[key] for r in group), file=f)
            print("exact after one round", sum(r["peak"] == r["adjacent"] for r in group), file=f)
            print("positive O without excess", sum(0 == r["peak"] < r["O"] for r in group), file=f)
            for k in ("lap_bound", "adjacent", "peak", "w4", "w8", "w16", "w32", "w64"):
                print(k, "failed at", [r["area"] for r in group if fails(r, k)], file=f)


if __name__ == "__main__":
    main(*(Path(a) for a in sys.argv[1:]))
