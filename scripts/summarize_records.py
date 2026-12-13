"""Check the record scan, the direction audit and the previous blank census."""
import csv
import hashlib
import sys
from collections import defaultdict
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(path):
    with path.open(newline="") as f:
        return [{k: v if k == "axis" else int(v) for k, v in row.items()}
                for row in csv.DictReader(f)]


def save(path, rows, keys=None):
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, keys or list(rows[0]), extrasaction="ignore", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def audit_late(folder, r, out):
    pieces = read(folder / "record_pieces.csv")
    lines = read(folder / "record_lines.csv")
    require(len(pieces) == r["pieces"] and len(lines) == r["events"], "late counts")
    grouped = defaultdict(list)
    seen, highs = set(), {}
    for v in lines:
        i, key = v["piece"], (v["axis"], v["coordinate"])
        require((i, key) not in seen and key != ("y", -1), "duplicate line or gate row")
        seen.add((i, key))
        require(v["threshold"] == highs.get(key, v["tolerance"]) >= v["entry"] and
                v["exit"] == v["entry"] + v["outward"] - v["inward"] and
                v["exit"] - v["threshold"] == v["gain"] > 0, "record step")
        highs[key] = v["exit"]
        grouped[i].append(v)
    require(sorted(grouped) == [p["piece"] for p in pieces], "piece indices")
    last = r["opening"]
    for p in pieces:
        require(last <= p["opening"] < p["closing"] <= r["closing"], "clock order")
        last = p["closing"]
        g = grouped[p["piece"]]
        require(len(g) == p["lines"] and
                sum(v["threshold"] - v["entry"] for v in g) == p["debt"] and
                sum(v["gain"] for v in g if v["entry"] == v["threshold"]) == p["at_high_gain"],
                "piece debt")
        for k in ("outward", "inward", "gain"):
            require(sum(v[k] for v in g) == p[k], k)
    for k in ("outward", "inward", "debt", "at_high_gain", "new_sites"):
        require(sum(p[k] for p in pieces) == r[k], k)
    require(sum(v["gain"] for v in lines) == r["L"] and
            sum(max(0, v["gain"] - v["new_sources"]) for v in lines) == r["reused_gain"],
            "source total")
    save(out / "record_pieces.csv", pieces)
    save(out / "record_lines.csv", lines)
    # Pair vertical line records on the same clock. Take y >= 0 just
    # once for each pair. The excluded gate row never appears here.
    upper = {(v["piece"], v["coordinate"]) for v in lines
             if v["axis"] == "y" and v["coordinate"] >= 0}
    return {k: sum((i, ("y", k-y)) in seen and k-y < 0 for i, y in upper)
            for k in (-2, -1, 0)}


def main(raw, audit, ev, out):
    info = raw.with_name("summary.txt").read_text()
    require(info.strip() == (ev / "return_summary.txt").read_text().splitlines()[0], "cutoff")
    data = read(raw)
    peaks, old = read(ev / "peaks.csv"), read(ev / "outward.csv")
    require(len(data) == len(peaks) == len(old) == 56598, "census length")
    subset = {r["area"]: r for r in read(audit / "examples.csv")}
    windows = {r["area"]: r for r in read(audit / "record_windows.csv")}
    require(len(subset) == 5 and subset.keys() == windows.keys(), "audit selection")
    out.mkdir(exist_ok=True)
    selected = set(subset) | {94, 452, 832, 55776, 59300, 4236194}
    reflected = {}
    for r, p, u in zip(data, peaks, old):
        m = r["area"]
        require(m == p["area"] == u["area"] and r["L"] == p["boundary"] and
                r["sites"] == u["sites"] and r["sites32"] == u["sites32"], m)
        require(r["outward"] == r["L"] + r["inward"] + r["debt"] and
                r["at_high_gain"] + r["unopposed_gain"] + r["both_gain"] ==
                r["L"] + r["free_gain"] and
                r["pieces"] <= r["events"] <= r["L"] <= u["O"] and
                r["events"] <= r["above_debt"] <= r["candidates"] and
                r["debt"] >= r["events"] - r["at_high"] and
                r["all_old_gain"] <= r["reused_gain"] <= r["L"] and
                r["L"] - r["reused_gain"] <= r["sources"] <= r["sites"], m)
        a = r["at_high_gain"]
        b = r["L"] - a
        e = p["adjacent"] - p["peak"] + u["O"] - r["L"]
        r.update(below_gain=b, extra=e, O=u["O"])
        if a*a + 2*b*b + 6*e*e > 24*r["sites32"]:
            selected.add(m)
        if m in subset:
            ref = subset.pop(m)
            require(all(ref[k] == r[k] for k in ref.keys() & r.keys()), m)
            r.update(next_lap=ref["next_lap"], partial_pieces=ref["partial_pieces"])
            w = windows[m]
            require(w["L"] == r["L"], m)
            for width in (1, 4, 16, 64, 256, 1024, 4096, 16384, 65536):
                require(r["L"] <= w[f"changes{width}"] <= w[f"laps{width}"], m)
            if m == 2538664:
                reflected = audit_late(audit, r, out)
    require(not subset, "audit coverage")
    for field in ("events", "largest", "pieces", "max_piece"):
        selected.add(max(data, key=lambda r: r[field])["area"])
    save(out / "records.csv", data,
         ["area", "pieces", "events", "outward", "inward", "debt", "at_high_gain"])
    save(out / "record_cases.csv", [r for r in data if r["area"] in selected],
         [*data[0], "next_lap", "partial_pieces"])
    save(out / "record_windows.csv", list(windows.values()))
    mirrors = read(audit / "record_mirrors.csv")
    for v in mirrors:
        require(v["upper"] > 0 and v["lower"] == -1-v["upper"], "mirror coordinates")
        for side in ("upper", "lower"):
            require(v["raw"] + v[side+"_correction"] - 2*v[side+"_deficit"] ==
                    2*v[side+"_gain"] > 0, "shared record")
    require(sum(v["area"] == 2538664 for v in mirrors) == reflected[-1], "late row pairs")
    save(out / "record_mirrors.csv", mirrors)
    with (out / "record_summary.txt").open("w") as f:
        print(info.strip(), file=f)
        print("raw sha256", hashlib.sha256(raw.read_bytes()).hexdigest(), file=f)
        print("late same-piece row pairs by sum of coordinates", reflected, file=f)
        for k in ("pieces", "events", "outward", "inward", "debt", "L", "at_high", "at_high_gain",
                  "below_gain", "candidates", "above_debt", "ties", "no_new", "no_new_gain",
                  "sources", "reused_gain", "all_old_gain", "hot_gain"):
            print(k, sum(r[k] for r in data), file=f)
        for label, test in (("level", lambda r: 3*r["at_high_gain"]**2 > 40*r["sites32"]),
                            ("below", lambda r: 3*r["below_gain"]**2 > 10*r["sites32"]),
                            ("joint", lambda r: r["at_high_gain"]**2 + 2*r["below_gain"]**2 +
                             6*r["extra"]**2 > 24*r["sites32"])):
            print(label, "failures", [r["area"] for r in data if test(r)], file=f)


if __name__ == "__main__":
    main(*(Path(s) for s in sys.argv[1:]))
