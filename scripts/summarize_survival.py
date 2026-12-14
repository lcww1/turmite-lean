"""Reconcile the phase run, direction audit and the earlier gap and event tables."""
import hashlib
import sys
from pathlib import Path

from summarize_records import read, require, save


def key(r):
    return r["piece"], r["axis"], r["coordinate"]


def delayed(stock, contacts, events, late, out, report):
    rows = sorted(read(stock), key=key)
    tape = sorted(read(contacts), key=key)
    old = [r for r in read(events) if r["last_record"] == r["last_change"] >= 0
           and r["piece"] > r["last_change"] + 1]
    require(len(rows) == len(tape) == len(old) == 643, "late coverage")
    for r, v, w in zip(rows, tape, old):
        require(all(r[k] == v[k] for k in r.keys() & v.keys()), "different tape counts")
        require(key(r) == key(w) and r["record"] == w["last_record"] and
                all(r[k] == w[k] for k in ("outward", "inward", "carried")), "old event")
        r.update(v)
        j, b, u, h = (r[k] for k in ("piece", "record", "contact", "reach"))
        p, q, n, z = (r[k] for k in ("outward", "inward", "added", "shared"))
        require(b <= h <= u < j and b+1 < j, "order")
        require((r["depth"] >= abs(r["coordinate"])) == (u > b) and
                (r["depth"] > abs(r["coordinate"])) == (h > b), "radial depth")
        require(r["waiting"] == sum(r[k] for k in ("lost", "wrong_parity", "unreached", "carried"))
                and r["cancelled"] <= r["wrong_parity"], "stock")
        require(r["on_record"] + r["older"] == r["carried"] <= p and
                (h > b or r["carried"] == p) and (u > b or r["lost"] == 0), "release")
        require((j-b) % 2 or not r["on_record"], "opening parity")
        require(p+q <= n+z and r["on_contact"] <= z and p-r["on_contact"] <= n and
                ((j-u) % 2 or (r["on_contact"] == 0 and p+q <= n)), "overlap")
    require(sum(min(r["on_contact"], r["outward"] - r["inward"]) for r in rows)
            == late["recent"], "last contact")
    for k in ("carried", "older", "on_record", "inward"):
        require(sum(r[k] for r in rows) == late[k], k)
    save(out / "survival_events.csv", rows)
    print("late stock", file=report)
    for k in ("waiting", "lost", "wrong_parity", "cancelled", "unreached", "carried", "on_record", "older"):
        print(k, sum(r[k] for r in rows), file=report)
    print("lap difference since last contact, events, shared, added, outward, inward, on contact", file=report)
    for i in (0, 1):
        group = [r for r in rows if (r["piece"]-r["contact"]) % 2 == i]
        print(["even", "odd"][i], len(group),
              *(sum(r[k] for r in group) for k in ("shared", "added", "outward", "inward", "on_contact")),
              file=report)


def main(raw, stock, audit, ev, out):
    out.mkdir()
    data, examples = read(raw), read(audit / "examples.csv")
    zero, peaks, outward = (read(ev / (k + ".csv")) for k in ("zero", "peaks", "outward"))
    by_area = {r["area"]: r for r in data}
    require(len(data) == len(by_area) == len(zero) == len(peaks) == len(outward) == 56598,
            "census size")
    require(list(by_area) == sorted(by_area), "census order")
    require(sorted(v["area"] for v in examples) == [64, 204, 368482, 1434966, 1802580, 2538664],
            "audit coverage")
    for ex in examples:
        require(all(by_area[ex["area"]][k] == v for k, v in ex.items()), "audit mismatch")
    recent, remote, failures = [], [], []
    for r, z, p, o in zip(data, zero, peaks, outward):
        m, a, d, u, v = (r[k] for k in ("area", "A", "D", "recent_A", "remote_A"))
        s = o["sites32"]
        b = p["boundary"]-a
        e = p["adjacent"]-p["peak"]+o["O"]-p["boundary"]
        require(m == z["area"] == p["area"] == o["area"] and d == z["delayed"]
                and u+v == a == d+z["tie"]+z["seed"]+z["adjacent"], f"baseline {m}")
        require(r["recent"]+r["remote"] == d == r["miss"]+r["grazed"]+r["crossed"]
                and r["miss"] <= r["quiet"] <= d and r["even_miss"] <= r["remote"]
                and r["carried"]+r["new"] == d+r["inward"], f"balance {m}")
        recent.append((u*u / max(1, s), m, u, s))
        remote.append((v*v / max(1, s), m, v, s))
        if 10*u*u+15*v*v+12*b*b+36*e*e > 144*s:
            failures.append(m)
    save(out / "survival.csv", data, "area miss grazed crossed recent_A remote_A".split())
    save(out / "survival_cases.csv", [by_area[m] for m in sorted(x["area"] for x in examples)])
    with (out / "survival_summary.txt").open("w") as f:
        print("raw sha256", hashlib.sha256(raw.read_bytes()).hexdigest(), file=f)
        print("gaps", len(data), file=f)
        for k in ("A", "D", "records", "miss", "grazed", "crossed", "recent_A", "remote_A"):
            print(k, sum(r[k] for r in data), file=f)
        print("max recent ratio, area, gain, sites32", *max(recent), file=f)
        print("max remote ratio, area, gain, sites32", *max(remote), file=f)
        print("joint exceptions", failures, file=f)
        delayed(stock, audit / "contacts.csv", ev / "zero_events.csv", by_area[2538664], out, f)


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
