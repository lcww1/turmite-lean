from itertools import permutations, product


def variations(w):
    parts = []
    for i in range(0, len(w), 5):
        parts.append([(w[i],)])
        parts.append(sorted(set(permutations(w[i + 1 : i + 4]))))
        if i + 4 < len(w):
            parts.append([(w[i + 4],)])
    for p in product(*parts):
        yield sum(p, ())


def ranks(w, h, i):
    # At the first site the chosen square owns the outgoing edge.
    # At the second it owns the incoming edge.
    incoming = i % 2 == 1 or h == 0
    outgoing = i % 2 == 0 or h == 1
    A = []
    B = []
    for j, b in enumerate(w):
        if b == incoming:
            A.append(j + 1)
        if (b ^ ("LRRRL"[j % 5] == "L")) == outgoing:
            B.append(j + 1)
    return A, B


def failures(R, h):
    edges = [dict(zip(R[i][1], R[(i + 1) % 4][0], strict=True)) for i in range(4)]
    for i in range(4):
        for a in edges[i]:
            b = a
            for j in range(4):
                b = edges[(i + j) % 4].get(b)
                if not b:
                    break
            if b and (b <= a if h == 0 else b >= a):
                yield i, a, b
