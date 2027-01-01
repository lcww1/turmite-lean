from canonical import *
import timeline
from pathlib import Path
from realise import realise
from contextlib import redirect_stdout
import io, json


def complete():
    assert len(L) == 48 and len(set(ids)) == 40
    assert all(len(g) == 1 for g in G.values())
    assert sorted(u for g in G.values() for u in g) == list(range(48))
    assert len(cycles()) == 12 and all(len(c) == 4 for c in cycles())
    C = cuts()
    assert sum(sum(c.values()) for a in C.values() for c in a) == 106096
    assert sum(min(c) > 0 for a in C.values() for c in a) == 52
    assert all(len(canonical(V[i], h)) == min(C[i][h]) for i in G for h in (0, 1))
    out = []
    path = Path("attain")
    path.mkdir(exist_ok=True)
    for num, c in enumerate(cycles(), 1):
        raw = {}
        p = path / f"{num:02}.txt"
        with p.open("w") as fh:
            for j, i in enumerate(c):
                faces0 = faces(block(R[ids[i] - 1]))
                e = []
                for r, f in enumerate(faces0):
                    w = [a.copy() for a in V[i][r]]
                    for h in (0, 1):
                        for k in range(1, len(w[h]), 5):
                            w[h][k : k + 3] = sorted(w[h][k : k + 3])
                    raw[j, r] = w
                    e.append(realise(f, w))
                print(ids[i], *e, file=fh)
        with redirect_stdout(io.StringIO()):
            marks, D, W = timeline.validate(p)
        assert W == raw
        witness = timeline.conflicts(timeline.arcs(W))
        mins = [[min(z) for z in C[i]] for i in c]
        result = sum(map(sum, mins))
        assert result == len(witness)
        print("case", num, [ids[i] for i in c], mins, result)
        out.append(
            dict(
                case=num,
                rows=[ids[i] for i in c],
                indices=[i + 1 for i in c],
                minima=mins,
                total=result,
                conflicts=witness,
            )
        )
    assert sorted(x["total"] for x in out) == [11] * 2 + [17] * 2 + [19] * 4 + [24] * 4
    Path("cycles.json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    complete()
