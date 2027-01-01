from profiles import *
from functools import cache


def recover(f, z):
    g = normalize(f)
    k = next(k for k in range(4) if rotate(g, k) == f)
    result = []
    for i, n in enumerate(f[0]):
        x = (z >> (16 * ((i + k) % 4))) & 65535
        w = []
        for u in range(n // 5):
            m = (x >> (2 * (n // 5) + 1 + 2 * u)) & 3
            w += (
                [(x >> (2 * u)) & 1]
                + [1] * m
                + [0] * (3 - m)
                + [(x >> (2 * u + 1)) & 1]
            )
        w += [(x >> (2 * (n // 5))) & 1]
        result.append(w)
    return result


from reorder import ranks, variations, failures
from itertools import product
from collections import Counter
from functools import cache

L = [tuple(map(int, w.split())) for w in open("alive")]


def word(x):
    i, u, v = x
    return [recover(f, z) for f, z in zip(faces(block(R[i - 1])), [u, v])]


def match(a, b):
    return (
        len(a) == len(b)
        and all(a[i] != b[i] for i in range(len(a)) if i % 5 in (0, 4))
        and all(sum(a[i : i + 3]) + sum(b[i : i + 3]) == 3 for i in range(1, len(a), 5))
    )


V = list(map(word, L))
ids = [j for j, x, y in L]
G = {}
for i, a in enumerate(V):
    assert all(match(a[r][1], a[1 - r][3]) for r in [0, 1])
    G[i] = [
        j
        for j, b in enumerate(V)
        if R[ids[i] - 1][16:] == R[ids[j] - 1][1:10]
        and all(match(a[r][2], b[1 - r][0]) for r in [0, 1])
    ]


@cache
def classify(h, W):
    ch = [[ranks(w, h, j) for w in variations(u)] for j, u in enumerate(W)]
    return Counter(len(list(failures(X, h))) for X in product(*ch))


def cuts():
    C = {}
    for i, a in enumerate(V):
        C[i] = [
            classify(h, tuple(tuple(w[z]) for w in a for z in (h, h + 1)))
            for h in (0, 1)
        ]
    return C


if __name__ == "__main__":
    C = cuts()
    print(
        "links",
        Counter(len(j) for j in G.values()),
        Counter(u for j in G.values() for u in j).most_common(5),
    )
    for i in G:
        print(
            i + 1,
            ids[i],
            [j + 1 for j in G[i]],
            [(sum(c.values()), min(c), c[0]) for c in C[i]],
        )
    print(
        "cycles",
        [[i + 1 for i in c] for c in row_cycles({(i, j) for i in G for j in G[i]})],
    )
    A = {i for i in G if all(min(c) == 0 for c in C[i])}
    while A:
        print("left", len(A), sorted(i + 1 for i in A))
        B = {i for i in A if A.intersection(G[i])}
        if A == B:
            break
        A = B
