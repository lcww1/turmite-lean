"""Cross-check the two 60-billion-step replays and export finite witnesses."""
import csv
import hashlib
import sys
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def records(path):
    with path.open(newline="") as f:
        return [{k: int(v) for k, v in row.items()} for row in csv.DictReader(f)]


def export(path, rows, keys=None):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, keys or list(rows[0]), extrasaction="ignore", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main(census, matching, examples, old, out):
    summary = census.with_name("summary.txt").read_text()
    require(summary == matching.with_name("summary.txt").read_text(), "different run totals")
    info = dict((k, int(v)) for k, v in (s.split("=") for s in summary.split()))
    require(info["steps"] == 60_000_000_000 and
            info["no_return"] + info["measured"] == info["area"] - 1, "horizon")
    rows, other = records(census), records(matching)
    require(len(rows) == len(other) == info["measured"], "gap count")
    with old.open(newline="") as f:
        prior = {int(r["opening"]): r for r in csv.DictReader(f)}
    require(len(prior) == 7089, "old census size")
    area = clock = 0
    for x, y in zip(rows, other):
        m, s, o = x["area"], x["sites"], x["O"]
        for key in ("opening", "closing", "area", "sites", "returns", "O", "q16", "q32", "qall"):
            require(x[key] == y[key], f"disagreement on {key} at area {m}")
        x.update(y)
        require(area < m < info["area"] and clock < x["opening"] < x["closing"] < info["steps"]
                and 0 < x["returns"] and x["sites16"] <= x["sites32"] <= s <= m, f"order at {m}")
        require(x["two_old"] <= min(x["no_new"], x["two_steps"]) and
                x["no_new"] + x["added64"] <= x["closed"] <= o and
                x["max_radius"] <= x["outermost"] and
                x["max_source"] <= o <= x["max_source"] * x["sources"], f"counts at {m}")
        for suffix, supply, q in (("16", x["sites16"], "q16"), ("32", x["sites32"], "q32"),
                                  ("_all", s, "qall")):
            d = x["retreat" + suffix]
            require((d == -1) == (64*o > supply) and d >= -1 and
                    (d == 0) == (o == 0 or x[q] >= 64), f"allocation at {m}")
        area, clock = m, x["closing"]
        if clock > x["opening"] + m:
            prev = prior.pop(x["opening"])
            for key in ("closing", "area", "sites", "returns", "O"):
                require(int(prev["outward" if key == "O" else key]) == x[key], f"old {key} at {m}")
    require(not prior, "missing large gaps")
    early = records(examples)
    by_area = {r["area"]: r for r in rows}
    for r in early:
        x = by_area[r["area"]]
        require(x["opening"] <= r["launch"] < x["closing"] - 2 and x["two_old"] > 0 and
                x["max_radius"] == r["radius"] and
                r["outer_sites"] >= x["qall"] * r["at_radius"], "short trip")
    out.mkdir(exist_ok=True)
    export(out / "outward.csv", rows, ["area", "sites", "O", "sites32", "retreat32"])
    selected = {64, 55776, 59300, 59338, 71500, 85144, 92534, 94168, 96224, 430988,
                1434966, 2538664, 3092822, 4043992, 4236194}
    export(out / "outward_cases.csv", [r for r in rows if r["area"] in selected or
                                       r["retreat32"] or r["retreat16"] < 0])
    export(out / "outward_examples.csv", [r for r in early if r["area"] in selected])
    late = [r for r in rows if r["area"] > 59300]
    failures = [r for r in rows if 64*r["O"] > r["sites"]]
    with (out / "outward_summary.txt").open("w") as f:
        print(summary.rstrip(), file=f)
        for path in (census, matching, examples):
            data = path.read_bytes().replace(b"\r\n", b"\n")
            print(path.name, "sha256", hashlib.sha256(data).hexdigest(), file=f)
        print("matched_old=7089", "failures=" + str(len(failures)),
              "last_failure=" + str(failures[-1]["area"]), file=f)
        for name, group in (("all return gaps", rows), ("return gaps with m > 59300", late)):
            print(name, file=f)
            print("gaps", len(group), "positive", sum(x["O"] > 0 for x in group), file=f)
            for key in ("O", "closed", "no_new", "two_steps", "two_old", "added64",
                        "sources", "origin", "column0", "over64"):
                print(key, sum(x[key] for x in group), file=f)
            for field in ("retreat_all", "retreat32", "retreat16"):
                values = [x[field] for x in group]
                print(field, "impossible", values.count(-1), "need_inward", sum(d > 0 for d in values),
                      "max", max(values), file=f)


if __name__ == "__main__":
    main(*(Path(arg) for arg in sys.argv[1:]))
