from ring import *


def canonical(a, h):
    W = [tuple(w[z]) for w in a for z in (h, h + 1)]
    Y = []
    for j, v in enumerate(W):
        w = list(v)
        if (j % 2) + h == 1:
            for k in range(1, len(w), 5):
                w[k : k + 3] = sorted(w[k : k + 3])
        Y.append(ranks(w, h, j))
    return list(failures(Y, h))


def cycles():
    return sorted(row_cycles({(i, j) for i in G for j in G[i]}))


if __name__ == "__main__":
    C = cuts()
    for i, a in enumerate(V):
        for h in (0, 1):
            assert len(canonical(a, h)) == min(C[i][h])
    for c in cycles():
        print(
            [ids[i] for i in c],
            [(len(canonical(V[i], 0)), len(canonical(V[i], 1))) for i in c],
            sum(len(canonical(V[i], h)) for i in c for h in (0, 1)),
        )
    print(
        "total raw",
        sum(sum(c.values()) for a in C.values() for c in a),
        "forced",
        sum(min(c) > 0 for a in C.values() for c in a),
    )
