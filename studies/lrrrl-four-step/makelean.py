from canonical import *
from pathlib import Path


def ring_proof(c):
    candidates = []
    for ii in c:
        for h in (0, 1):
            if not canonical(V[ii], h):
                continue
            ws = [tuple(w[z]) for w in V[ii] for z in (h, h + 1)]
            ch = [[ranks(w, h, j) for w in variations(u)] for j, u in enumerate(ws)]
            enc = [
                "⟨"
                + str(
                    [
                        (w[k], sum(w[k + 1 : k + 4]), w[k + 4])
                        for k in range(0, len(w) - 1, 5)
                    ]
                )
                + ", "
                + str(w[-1])
                + "⟩"
                for w in ws
            ]
            for i, a, b in failures([x[0] for x in ch], h):
                E = [None] * 4
                E[i] = ch[i][0][1].index(a)
                for k in range(1, 4):
                    j = (i + k) % 4
                    x, y = ch[j][0]
                    E[j] = y.index(x[E[j - 1]])
                if all(
                    all(
                        (
                            x[E[j - 1]] == y[E[j]]
                            if j != i
                            else x[E[j - 1]] >= y[E[j]]
                            if h
                            else x[E[j - 1]] <= y[E[j]]
                        )
                        for x, y in z
                    )
                    for j, z in enumerate(ch)
                ):
                    candidates.append(
                        (sum(map(len, ch)), ii + 1, ids[ii], h, i, enc, E)
                    )
    return min(candidates)


out = Path("Base.txt").read_text() + "\n"
for num, c in enumerate(cycles(), 1):
    cnt, k, id, h, i, W, E = ring_proof(c)
    out += f"-- Case {num}, record {k}, row {id}, {cnt} individual words.\n"
    out += (
        f"def case{num} : Ring := ⟨{str(bool(h)).lower()}, {i}, [\n    "
        + ",\n    ".join(W)
        + f"], {E}⟩\n"
    )
    out += f"theorem blocked{num} : check case{num} = true := by decide +kernel\n#print axioms blocked{num}\n\n"
out += "#print axioms allOrders\nend Stair\n"
Path("Stairs.lean").write_text(out)
