from base import groups
from collections import deque
from pathlib import Path
from functools import cache


@cache
def edges(u):
    p, a, b = u
    out = []
    for t, sk, e, n, x, i in groups(p):
        w = (p[0] + n[0]) // 5
        y = (x >> (4 - p[0])) & 1
        v = t, min(3, a + w * int(y or a > 0)), min(2, b + y)
        q = sum(sk)
        m, l, r = (1 - q - j for j in e[:3])
        out.append(
            (
                v,
                (
                    q,
                    q - 2 * y,
                    3 * m + 4 * r,
                    2 * m + 2 * q + sk[0] + 3 * (sk[1] + sk[3]),
                    3 * m + 2 * l + 2 * r,
                ),
                i,
            )
        )
    return out


start = ((0,) * 4, 0, 0)


def find(j):
    Q = deque([start])
    D = {start: 0}
    E = {start: ""}
    todo = {start}
    while Q:
        u = Q.popleft()
        todo.remove(u)
        for v, f, i in edges(u):
            g = D[u] + f[j]
            if D.get(v, 10000) > g:
                assert g >= -100
                D[v] = g
                E[v] = E[u] + str(i)
                if v not in todo:
                    Q.append(v)
                    todo.add(v)
    best = min(
        (d, E[v], v[1:])
        for v, d in D.items()
        if v[0] == (1,) * 4 and (v[2] >= 2 if j == 4 else v[1] >= (3 if j == 3 else 2))
    )
    print(j, len(D), min(D.values()), max(D.values()), best)
    for u in D:
        for v, f, i in edges(u):
            assert D[v] <= D[u] + f[j]
    return D


def index(u):
    p, a, b = u
    return sum(x * 5**j for j, x in enumerate(p)) * 12 + 3 * a + b


if __name__ == "__main__":
    F = [find(j) for j in range(5)]
    s = [0] * 7500
    for u in F[0]:
        row = 0
        for j, d in enumerate(F):
            v = d[u] + 8
            assert 0 < v < 64
            row += v << (6 * j)
        assert not s[index(u)]
        s[index(u)] = row
    chunks = [
        sum(v << (30 * i) for i, v in enumerate(s[l : l + 300]))
        for l in range(0, len(s), 300)
    ]
    with Path("Table.lean").open("w") as f:
        print("namespace Fifth\ndef chunk (n : Nat) : Nat :=", file=f)
        for j, z in enumerate(chunks):
            print(f"  if n == {j} then 0x{z:x} else", file=f)
        print("  0\nend Fifth", file=f)
    with Path("Checked.lean").open("w") as f:
        print(
            "import Model\nnamespace Fifth\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000",
            file=f,
        )
        for j in range(25):
            print(
                f"theorem part{j} : Segment {25 * j} 25 := segment (by decide +kernel)",
                file=f,
            )
        expr = "part0"
        for j in range(1, 25):
            expr = f"(merge {expr} part{j})"
        print(f"theorem checked : Segment 0 625 := {expr}\nend Fifth", file=f)
