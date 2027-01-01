"""Reconstruct the twenty row obstructions and find attaining entry lists."""

from functools import cache
from pathlib import Path
import json

base = Path(__file__).resolve().parent


def square(i, r):
    row = rows[i - 1]
    a, b, c = row[1:7], row[10:16], row[16:22]
    s = 1 - r
    n = a[r], b[r], c[s], b[s]
    e = b[2 + 2 * r], c[2 + 2 * s], b[s] - b[2 + 2 * s], a[r] - a[2 + 2 * r]
    assert e == (a[r] - a[3 + 2 * r], b[r] - b[3 + 2 * r], c[3 + 2 * s], b[3 + 2 * s])
    return n, e


cuts = [
    ((448,), None, 3, (0, 4)),
    ((253, 257, 379, 217), 1, 2, (1, 1, 3, 0)),
    ((449,), None, 3, (1, 3)),
    ((262, 232, 395, 200), 0, 2, (1, 1, 3, 0)),
    ((450,), None, 3, (3, 1)),
    ((451,), None, 3, (4, 0)),
    ((173, 378, 216), 0, 3, (1, 3, 1)),
    ((176, 381, 217), 0, 2, (0, 3, 0)),
    ((156, 397, 200), 1, 2, (0, 3, 0)),
    ((159, 399, 201), 1, 3, (1, 3, 1)),
] + [
    ((i,), None, 2, (1, 2) if i == 347 else (2, 1))
    for i in (355, 347, 355, 347, 347, 347, 355, 355, 347, 355)
]


rows = [
    tuple(map(int, s.split()))
    for s in (base / "inputs/all.txt").read_text().splitlines()
]
D = json.loads((base / "inputs/cycles.json").read_text())
cycles = [
    c
    for c in D["cycles"]
    if all(f"{i}-{j}" not in D["bad"] for i, j in zip(c, c[1:] + c[:1]))
]
assert list(map(len, cycles)) == [7] * 14 + [14] * 6


def schedule(n, E, both, k, goal):
    # Search only. The Lean kernel replays the list and proves its optimality.
    @cache
    def go(t, e, rem):
        if rem < 0:
            return None
        if t == n:
            return () if not any(e) and not rem else None
        for i in range(4):
            a, b = e[i - 1], e[i]
            w = sum(j % 5 in (0, 4) for j in range(t[i], n[i]))
            if not abs(a - b) <= w <= min(a + b, 2 * (n[i] - t[i]) - a - b):
                return None
        for start in range(4):
            i = start
            v = list(t)
            d = list(e)
            internal = False
            h = 0
            while v[i] < n[i]:
                v[i] += 1
                if (
                    internal
                    and (i == 0 or both and i == 2)
                    and v[i] % 5 == 0
                    and v[i] <= 5 * k
                ):
                    h += 1
                if v[i] % 5 in (0, 1):
                    internal = not internal
                if not internal:
                    out = go(tuple(v), tuple(d), rem - h)
                    if out is not None:
                        return (start,) + out
                    break
                if not d[i]:
                    break
                d[i] -= 1
                i = (i + 1) % 4

    out = go((0,) * 4, E, goal)
    go.cache_clear()
    assert out is not None
    return list(out)


def generate():
    hist = {}
    orig = set()
    log = []
    z = ["import Profile", "namespace Corners", "set_option maxRecDepth 8192"]
    for j, (c, (w, r, k, b)) in enumerate(zip(cycles, cuts, strict=True), 1):
        assert any(tuple((c + c)[t : t + len(w)]) == w for t in range(len(c)))
        assert all(
            rows[a - 1][16:] == rows[d - 1][1:10] for a, d in zip(c, c[1:] + c[:1])
        )
        assert 7 * sum((864 - 3 * rows[i - 1][0]) // 5 for i in c) == 816 * len(c)
        out = []
        for t, goal in enumerate(b):
            i, s = (w[0], t) if r is None else (w[t], r ^ (t % 2))
            n, e = square(i, s)
            marks = (
                (1, 3)
                if r is None
                else (2,)
                if not t
                else (0,)
                if t + 1 == len(b)
                else (0, 2)
            )
            orig.add((n, e, marks, k))
            a = marks[0]
            both = len(marks) > 1
            n = n[a:] + n[:a]
            e = e[a:] + e[:a]
            p = n, e, both, k
            if p not in hist:
                code = len(hist)
                hist[p] = (code, goal)
                entries = schedule(*p, goal)
                z.append(
                    f"def f{code} : Profile := ⟨"
                    + ",".join(map(str, n + e))
                    + f",{str(both).lower()},{k}⟩"
                )
                z.append(
                    f"theorem exact{code} : Exact f{code} {goal} :=\n  certify _ _ {entries} (by decide +kernel) (by decide +kernel)"
                )
                z.append(f"#print axioms exact{code}")
                print("profile", code, n, e, both, k, goal, flush=True)
            code, v = hist[p]
            assert v == goal
            out.append(code)
        log.append((j, w, r, k, b, out))
    assert len(orig) == 14 and len(hist) == 11
    Path("Profiles.lean").write_text("\n".join(z + ["end Corners", ""]))
    Path("coverage.json").write_text(json.dumps(log, indent=2) + "\n")
    for item in log:
        print(*item)


if __name__ == "__main__":
    generate()


def lean_rows():
    lines = ["import Patterns", "namespace Corners", "def data : Nat → List Nat"]
    for i in sorted({i for c in cycles for i in c}):
        lines.append(f"  | {i} => {list(rows[i - 1])}")
    lines += [
        "  | _ => []",
        "structure Example where",
        "  ids : List Nat",
        "  start : Nat",
        "  k : Nat",
        "  size : Nat",
        "def twenty : List Example := [",
    ]
    for c, (w, r, k, b) in zip(cycles, cuts, strict=True):
        j = c.index(w[0])
        seq = c[j:] + c[:j]
        assert tuple(seq[: len(w)]) == w
        lines.append(f"  ⟨{seq},{r or 0},{k},{len(w)}⟩,")
    lines[-1] = lines[-1][:-1] + "]"
    Path("Rows.lean").write_text("\n".join(lines + ["end Corners", ""]))


if __name__ == "__main__":
    lean_rows()
