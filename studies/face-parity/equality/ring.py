"""Finite-start control for a proposed lower L price, in Miller's east/south coordinates."""

from pathlib import Path
from csv import DictReader
from fractions import Fraction
from collections import Counter

# N, E, S, W. Rooms are labelled by the NW corner.
steps = [(0, -1), (1, 0), (0, 1), (-1, 0)]
offset = [(0, 0), (-1, 0), (-1, -1), (0, -1)]


def add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def room(p, h):
    return add(p, offset[h])


def corners(r):
    return {add(r, d) for d in ((0, 0), (1, 0), (1, 1), (0, 1))}


crossings = {(0, 1), (1, 1), (1, 2), (0, 3), (-1, 3), (-2, 2), (-2, 1), (-1, 1)}


def check(w, i):
    assert w[0] == "R" and w[i] == "L"
    seed = {p: i for p in crossings}
    phases = seed.copy()
    start = (0, 1)
    p, h = start, 1
    initial = room(p, h)
    history = []
    for t in range(20):
        v = phases.get(p, 0)
        c = w[v]
        history.append((p, room(p, h), v, c))
        phases[p] = (v + 1) % len(w)
        h = (h + (1 if c == "R" else -1)) % 4
        p = add(p, steps[h])
    assert (p, h) == (start, 1)
    assert len({z for z, r, v, c in history}) == 20
    S = {r for z, r, v, c in history[1:]}
    assert initial not in S and len(S) == 7
    assert {z for z, r, v, c in history if c == "L"} == crossings
    assert Counter((v, c) for z, r, v, c in history) == Counter(
        {(0, "R"): 12, (i, "L"): 8}
    )
    for r in S:
        assert len(corners(r) & crossings) == 2
        assert sum(w[: seed.get(z, 0)].count("L") % 2 for z in corners(r)) % 2 == 0
        assert sum(r) % 2 == sum(initial) % 2
    assert "".join(t[3] for t in history) == "LRRLRRLRLRRLRLRRLRRL"
    return history


total = 0
for r in DictReader((Path(__file__).parent / "Closest.csv").open()):
    w = r["tested_word"]
    assert w[:14].count("L") == w.count("L") == 6
    assert 6 * Fraction(19, 8) > 14
    for i, c in enumerate(w):
        if c == "L":
            sample = check(w, i)
            total += 1
assert total == 114
print(
    total,
    "finite starts verified. Enter after one step, spend 19 moves in S, exit on move 20.",
)
print("Example at", w, "with phase", w.rindex("L"))
for t, (site, r, v, c) in enumerate(sample):
    print(t, site, r, v, c)
