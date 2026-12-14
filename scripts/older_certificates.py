"""Check independent offers and certify the maximum distinct choices on each line."""
import sys
from collections import Counter, defaultdict, deque
from itertools import groupby
from pathlib import Path

from summarize_records import read, require, save


def cell(r):
    return r["x"], r["y"]


def key(r):
    return r["area"], r["axis"], r["coordinate"], r["piece"]


def assign(groups, prefix, limit):
    # One unit per left vertex, connected to the eligible sites on its record.
    # Breadth-first alternating paths, independent of the phase scan's DFS.
    jobs, sites, sizes, owner = [], [], [], {}
    for j, g in enumerate(groups):
        sites.append(sorted(cell(r) for r in g if not limit or r["reads"] <= limit))
        sizes.append(min(g[0]["demand"], len(sites[j])))
        jobs.extend([j] * sizes[j])
    filled = {}
    for u in range(len(jobs)):
        todo, seen, free = deque([u]), {}, None
        while todo and free is None:
            a = todo.popleft()
            for c in sites[jobs[a]]:
                if c in seen:
                    continue
                seen[c] = a
                if c not in owner:
                    free = c
                    break
                todo.append(owner[c])
        while free is not None:
            a = seen[free]
            owner[free] = a
            free, filled[a] = filled.get(a), free

    # All sites reachable from unmatched requests. Every such site is occupied.
    todo = deque(u for u in range(len(jobs)) if u not in filled)
    cover = set()
    while todo:
        for c in sites[jobs[todo.popleft()]]:
            if c not in cover:
                require(c in owner, "augmenting path left")
                cover.add(c)
                todo.append(owner[c])
    cap = len(cover) + sum(d for d, s in zip(sizes, sites) if not cover.issuperset(s))
    require(cap == len(owner), "cover gap")

    picks = [set() for _ in groups]
    for c, u in owner.items():
        picks[jobs[u]].add(c)
    for j, g in enumerate(groups):
        # Complete every record. Reuse a site only if it is already assigned elsewhere.
        for c in sites[j]:
            if len(picks[j]) == sizes[j]:
                break
            picks[j].add(c)
        require(len(picks[j]) == sizes[j] and picks[j] <= owner.keys(), "incomplete draw")
        for r in g:
            r[prefix+"chosen"] = int(cell(r) in picks[j])
            r[prefix+"cover"] = int(cell(r) in cover)
    return sum(sizes), cap


def main(audit, out):
    out.mkdir()
    data = sorted(read(audit / "offers.csv"), key=lambda r: (*key(r), r["clock"]))
    result = []
    examples = {r["area"]: r for r in read(audit / "examples.csv")}
    require(sorted(examples) == [64, 204, 368482, 1434966, 1802580, 2538664], "wrong cases")
    for area, chunk in groupby(data, key=lambda r: r["area"]):
        uses = Counter()
        prior = {}
        for (axis, coordinate), line in groupby(chunk, key=lambda r: (r["axis"], r["coordinate"])):
            groups = [list(g) for _, g in groupby(line, key=lambda r: r["piece"])]
            for g in groups:
                require(len(set(map(cell, g))) == len(g), "duplicate supplier")
                for r in g:
                    c = cell(r)
                    require((axis == "x" and c[0] == coordinate and sum(c) % 2 == 0) or
                            (axis == "y" and c[1] == coordinate != -1 and sum(c) % 2 == 1), "axis")
                    require(r["opening"] < r["contact"] < r["piece"] and
                            (r["piece"] - r["opening"]) % 2 == 1, "parity")
                    require(r["inward"] == g[0]["inward"] < len(g) and
                            r["demand"] == len(g)-r["inward"], "demand")
                    uses[c] += 1
                    require(uses[c] == r["occurrence"] <= min(r["reads"]//2, r["reentries"]), "load")
                    if c in prior:
                        last = prior[c]
                        require(last["piece"] < r["opening"] and last["reads"] == r["reads"] and
                                last["reentries"] == r["reentries"] and last["clock"] < r["clock"] and
                                r["added"] == r["seen"] - last["seen"] >= 0, "reuse")
                    else:
                        require(r["added"] == -1, "first appearance")
                    prior[c] = r
            v, distinct = assign(groups, "", 0)
            light, paid = assign(groups, "light_", 32)
            result.append(dict(area=area, axis=axis, coordinate=coordinate, events=len(groups),
                               V=v, matched_all=distinct, mandatory=v-distinct,
                               light_units=light, matched_light=paid, repeated_light=light-paid,
                               heavy=v-light))
        require(sum(uses.values()) == examples[area]["offers"], "offer count")
        require(sum(t["V"] for t in result if t["area"] == area) == examples[area]["V"], "gap gain")
    save(out / "older_offers.csv", data)
    save(out / "older_lines.csv", result)


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
