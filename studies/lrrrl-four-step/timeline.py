from pathlib import Path
from collections import Counter
from profiles import R, block, read


def validate(path):
    entries = [line.split() for line in Path(path).read_text().splitlines()]
    data = []
    W = {}
    marks = []
    total = 0
    for i, (row, s, t) in enumerate(entries):
        j = int(row)
        assert 1 <= j <= len(R)
        z = R[j - 1]
        data.append(z)
        assert z[16:] == R[int(entries[(i + 1) % len(entries)][0]) - 1][1:10]
        d, *lev = block(z)

        def price(n):
            return n + 12 * (3 + 2 * n - 5 * ("LRRRL" * n)[:n].count("L"))

        assert d == sum(fac * sum(map(price, x[:2])) for x, fac in zip(lev, [1, 2, 1]))
        score = (864 - 3 * d) // 5
        total += score
        print("row", j, "cost", d, "score", score)
        for r, seq in enumerate((s, t)):
            n, e = read(block(z))[r]
            v = [[] for _ in range(4)]
            D = [0] * 4
            for c in seq:
                h = int(c)
                assert 0 <= h < 4
                interior = 0
                while True:
                    k = len(v[h])
                    assert k < n[h]
                    v[h].append(interior)
                    if "LRRRL"[k % 5] == "L":
                        interior = 1 - interior
                    if not interior:
                        break
                    D[h] += 1
                    h = (h + 1) % 4
            assert tuple(map(len, v)) == n and tuple(D) == e
            W[i, r] = v
        marks.append(
            (
                j,
                *(
                    sum(x << k for k, x in enumerate(W[i, r][0][4::5]))
                    for r in range(2)
                ),
            )
        )
    assert len(entries) == 4 and total == 456
    pairs = Counter()
    for i in range(len(entries)):
        for r in (0, 1):
            for h, l, m in [(1, i, 3), (2, (i + 1) % len(entries), 0)]:
                a, b = W[i, r][h], W[l, 1 - r][m]
                assert len(a) == len(b)
                for k, (x, y) in enumerate(zip(a, b), 1):
                    assert x + y == 1
                    pairs[k] += 1
    assert sum(pairs.values()) == 196
    print(
        "matched",
        sum(pairs.values()),
        "at indices",
        sorted(pairs.items()),
        "mean",
        total // 4,
    )
    return marks, data, W


def arcs(W):
    # Lift depth and y to integers before reducing modulo 8 and 2.
    E = {}
    for (i, r), v in W.items():
        for h in range(4):
            l, t = 2 * i + [0, 1, 2, 1][h], r + [0, 0, 1, 1][h]
            dl, dt = [(1, 0), (1, 1), (-1, 0), (-1, -1)][h]
            A = [z for z, b in enumerate(v[h], 1) if b ^ ("LRRRL"[(z - 1) % 5] == "L")]
            B = [z for z, b in enumerate(v[(h + 1) % 4], 1) if b]
            for a, b in zip(A, B, strict=True):
                s = (l % 8, t % 2, a)
                assert s not in E
                E[s] = ((l + dl) % 8, (t + dt) % 2, b), dl, dt
    assert len(E) == 196 and set(E) == set(v[0] for v in E.values())
    return E


def conflicts(E):
    found = []
    for s in sorted(E):
        t = s
        l = r = 0
        q = [s]
        for _ in range(4):
            t, h, u = E[t]
            l += h
            r += u
            q.append(t)
        if l == 0 and ((r == -2 and t[2] <= s[2]) or (r == 2 and t[2] >= s[2])):
            found.append((t[2] != s[2], q, r))
    return sorted(found)
