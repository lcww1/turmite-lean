"""Cross-check lap matches and export the boundary-bias witnesses."""
import csv
import hashlib
import sys
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(path):
    with path.open(newline="") as f:
        return [{k: v if k == "axis" else int(v) for k, v in row.items()}
                for row in csv.DictReader(f)]


def save(path, rows, fields=None):
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fields or list(rows[0]), extrasaction="ignore", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def main(raw, check, ev, out):
    summary = raw.with_name("summary.txt").read_text()
    require(summary.strip() == (ev / "peak_summary.txt").read_text().splitlines()[0], "horizon")
    data, audit = read(raw), read(check)
    peaks, outward = read(ev / "peaks.csv"), read(ev / "outward.csv")
    require(len(data) == len(peaks) == len(outward) == 56598, "census size")
    cases = {r["area"]: r for r in audit}
    require(len(cases) == len(audit) == 5, "matching audit size")
    show = {64, 94, 290, 452, 528, 796, 832, 55776, 59300, 357342, 4236194}
    show.update(cases)
    for x, p, u in zip(data, peaks, outward):
        m = x["area"]
        require(m == p["area"] == u["area"] and p["boundary"] == x["L"], m)
        require(x["sites32"] == u["sites32"] and x["sites"] == u["sites"], m)
        require(x["gains"] >= x["records"] == x["absorbed"] + x["L"], m)
        require(x["L"] <= x["c4s"] <= x["c2s"] <= x["cs"] <= x["c4"] <= x["c2"]
                <= x["c1"] <= x["c0"] <= x["gains"], m)
        require(x["c2"] <= u["O"] and x["overS"] <= x["over4"] <= x["nonzero"], m)
        require(x["overS"] or x["L"] == x["cs"], m)
        if m in cases:
            a = cases.pop(m)
            require(all(a[k] == x[k] for k in a.keys() & x.keys()), m)
            require(a["matched"] == x["gains"] - x["records"], m)
        x["O"] = u["O"]
        x["D"] = p["adjacent"] + u["O"] - p["peak"] - x["c2"]
        if x["overS"] or x["c2"]**2 > 30*x["sites32"] or 3*x["D"]**2 > 2*x["sites32"]:
            show.add(m)
    require(not cases, "missing match cases")
    out.mkdir(exist_ok=True)
    save(out / "return_bias.csv", data, ["area", "L", "c2", "cs", "overS"])
    save(out / "return_cases.csv", [r for r in data if r["area"] in show])
    save(out / "return_matches.csv", audit)
    with (out / "return_summary.txt").open("w") as f:
        print(summary.strip(), file=f)
        print("raw sha256", hashlib.sha256(raw.read_bytes()).hexdigest(), file=f)
        for key, test in (("carry", lambda r: r["c2"]**2 > 30*r["sites32"]),
                          ("remainder", lambda r: 3*r["D"]**2 > 2*r["sites32"])):
            print(key, "failed at", [r["area"] for r in data if test(r)], file=f)
        for label, rows in (("return gaps", data), ("above 832", [r for r in data if r["area"] > 832])):
            print(label, len(rows), file=f)
            for k in ("gains", "losses", "records", "absorbed", "L", "active", "nonzero",
                      "over4", "overS", "active_overS", "excess_need"):
                print(k, sum(r[k] for r in rows), file=f)
            for k in ("c0", "c1", "c2", "c4", "cs", "c2s", "c4s"):
                print(k, sum(r[k] for r in rows), "exact", sum(r[k] == r["L"] for r in rows), file=f)


if __name__ == "__main__":
    main(*(Path(arg) for arg in sys.argv[1:]))
