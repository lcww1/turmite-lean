"""Decode each edge of the supplied graph into two clockwise square profiles."""

from collections import defaultdict
from pathlib import Path


def block(a):
    return a[0], a[1:7], a[10:16], a[16:22]


def rot(f, i):
    return tuple(t[i:] + t[:i] for t in f)


def read(b):
    _, a, m, c = b
    out = []
    for r in (0, 1):
        s = 1 - r
        n = a[r], m[r], c[s], m[s]
        e = m[2 + 2 * r], c[2 + 2 * s], m[s] - m[2 + 2 * s], a[r] - a[2 + 2 * r]
        assert e == (
            a[r] - a[3 + 2 * r],
            m[r] - m[3 + 2 * r],
            c[3 + 2 * s],
            m[3 + 2 * s],
        )
        out.append((n, e))
    return tuple(out)


def row_cycles(J):
    A = defaultdict(list)
    for x, y in sorted(J):
        A[x].append(y)

    def walk(path, seen):
        for j in A[path[-1]]:
            if j == path[0]:
                yield path
            elif j > path[0] and j not in seen:
                yield from walk(path + (j,), seen | {j})

    for j in sorted(A):
        yield from walk((j,), {j})


rotate = rot
faces = read
R = [
    tuple(map(int, line.split()))
    for line in Path("reduced.txt").read_text().splitlines()
]


def normalize(f):
    return min(rotate(f, i) for i in range(4))


F = sorted(
    {normalize(f) for z in R for f in faces(block(z))}, key=lambda f: (sum(f[0]), f)
)
assert len(R) == 74 and all(len(z) == 25 for z in R) and len(F) == 29
assert {n for ns, es in F for n in ns} == {6, 11, 16}


if __name__ == "__main__":
    with open("ff", "w") as ff, open("spec", "w") as spec:
        print(len(F), len(R), file=spec)
        for i, (n, e) in enumerate(F):
            for fh in (ff, spec):
                print(i, *n, *e, file=fh)
        for z in R:
            for f in faces(block(z)):
                g = normalize(f)
                print(
                    F.index(g),
                    next(k for k in range(4) if rotate(g, k) == f),
                    file=spec,
                )
            adj = [j for j, y in enumerate(R) if z[16:] == y[1:10]]
            print(len(adj), *adj, file=spec)

    def cost(n):
        return n + 12 * (3 + 2 * n - 5 * ("LRRRL" * n)[:n].count("L"))

    h = defaultdict(int)
    for z in R:
        d, a, b, c = block(z)
        assert d == sum(w * sum(map(cost, t[:2])) for w, t in zip((1, 2, 1), (a, b, c)))
        assert (864 - 3 * d) % 5 == 0
    for _ in R:
        for z in R:
            a, b = z[1:10], z[16:]
            h[b] = min(h[b], h[a] + 114 - (864 - 3 * z[0]) // 5)
    assert len(h) == 66
    for z in R:
        assert (864 - 3 * z[0]) // 5 + h[z[16:]] == 114 + h[z[1:10]]
    print("Verified mean 114 on every closed walk of the 74 rows")
