"""Rebuild the equality roster, the full finite audit and the literal Lean declarations."""

import csv
import hashlib
import io
import sys
from collections import Counter
from itertools import product
from pathlib import Path
from fractions import Fraction as F

here = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run with assertions enabled")
ledger = Path(sys.argv[1])
assert (
    hashlib.sha256(ledger.read_bytes()).hexdigest()
    == "216430641fe109851ad069911857b7d1458f8387c8cf94b1d6144c1f60f26111"
)
data = list(csv.DictReader(ledger.open()))
rows = {r["rule"]: r for r in data}
assert len(data) == 65535
assert sorted(rows, key=lambda w: (len(w), w)) == [
    "L" + "".join(t) for i in range(16) for t in product("LR", repeat=i)
]


def test(w):
    """Smallest pair-closing margin and the prefix lengths attaining it."""
    if w.count("L") % 2 or "L" not in w or "R" not in w:
        return
    ii = [i for i, c in enumerate(w) if c == "L"]
    pairs = list(zip(ii[::2], ii[1::2]))
    sep = all(i + 1 == j and w[(j + 1) % len(w)] == "R" for i, j in pairs)
    s = 0
    tab = []
    for k, (i, j) in enumerate(pairs, 1):
        s += j - i - 1
        o = j + 1 - 2 * k - s
        tab.append((9 * o - 26 * k if sep else o - 3 * (s + k), j + 1))
    m = min(a for a, b in tab)
    return m, [b for a, b in tab if a == m], sep


def mirror(w):
    return w.translate(str.maketrans("LR", "RL"))


def emit(name, content):
    if name == "Finite-audit.csv":
        assert (
            hashlib.sha256(content.encode()).hexdigest()
            == "246bbb02d82fe7b62a59ad9bfcdbe23cb13d831cd413bd7034c8ef2607e0fce1"
        )
        return
    path = here / name
    if "--write" in sys.argv:
        path.write_bytes(content.encode())
    elif path.read_bytes() != content.encode():
        raise ValueError("Mismatch: " + name)


def code(w):
    return "[" + ",".join("." + c for c in w) + "]"


def literal(w):
    return "[" + ",".join(".left" if c == "L" else ".right" for c in w) + "]"


hits = [
    (a, mirror(a))
    for a in sorted(rows, key=lambda a: (len(a), a))
    if test(mirror(a)) and test(mirror(a))[0] == 0
]
assert len(hits) == 80
names = [
    "noTranslation",
    "certify",
    "mappedRun",
    "transfer",
    "Boundary.quadratic",
    "Boundary.square",
    "Boundary.certify",
]
lean = """import Growth
open WordAnt
namespace AtlasBridge.Boundary
set_option maxHeartbeats 2000000

"""
for a, w in hits:
    lean += f"""theorem exclude_{a} : Excluded (word {code(a)}) := by
  apply AtlasBridge.Boundary.certify _ (word {code(w)})
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_{a}

"""
    names.append("Boundary.exclude_" + a)
lean += "open TurmiteLean TurmiteLean.Highways\n\n"
for a, w in hits:
    lean += f"""theorem atlas_{a} :
    ¬ TranslatedTail (fun t => (orbit ⟨{literal(a)}, by decide⟩ t).cell) :=
  transfer _ exclude_{a}
#print axioms AtlasBridge.Boundary.atlas_{a}

"""
    names.append("Boundary.atlas_" + a)
emit("BoundaryCases.lean", lean + "end AtlasBridge.Boundary\n")
emit(
    "axioms.txt",
    "".join(
        f"'AtlasBridge.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        for name in names
    ),
)


# Independent scan of each site's actual cost sequence. The score at the
# full length also tests whether a whole-cycle estimate alone would pass.
def score(w):
    if not ("R" in w and "L" in w):
        return "constant", "", ""
    if w.count("L") % 2:
        return "odd L", "", ""
    odd = False
    sep = True
    for i, c in enumerate(w):
        if odd and (c != "L" or w[(i + 1) % len(w)] != "R"):
            sep = False
        odd ^= c == "L"
    # Units of 1/18 give integer costs in both branches.
    cost = 0
    prefix = []
    for i, c in enumerate(w, 1):
        if c == "L":
            cost += 44 if sep else 45
            odd = not odd
        elif odd:
            cost += 72
        prefix.append(F(cost, 18 * i))
    peak = max(prefix)
    m, js, separate = test(w)
    assert sep == separate and (peak < 1) == (m > 0) and (peak == 1) == (m == 0)
    assert m != 0 or js == [i for i, x in enumerate(prefix, 1) if x == 1]
    return "separate" if sep else "general", peak, prefix[-1]


def table(name, fields, records):
    out = io.StringIO()
    wr = csv.writer(out, lineterminator="\n")
    wr.writerow(fields)
    wr.writerows(records)
    emit(name, out.getvalue())


allFinite = []
boundary = []
classes = Counter()
controls = []
near = []
failed = []
for a in sorted(rows, key=lambda a: (len(a), a)):
    r = rows[a]
    w = mirror(a)
    branch, theta, cycle = score(w)
    b2, other, cycle2 = score(a)
    for u, br, t, cy in [(w, branch, theta, cycle), (a, b2, other, cycle2)]:
        if t and t > 1 and r["status"] == "finite":
            failed.append([a, u, br, t, cy])
        if cy and cy <= 1 and t > 1:
            if r["status"] not in ("finite", "excluded"):
                controls.append(
                    [a, u, t, cy, r["status"], r["period"], r["dx"], r["dy"]]
                )
            elif r["status"] == "finite":
                near.append([a, u, br, t, cy])
    assert other == "" or other > 1
    if theta != "" and theta <= 1:
        classes[theta == 1, r["status"]] += 1
    if theta == 1:
        boundary.append(
            [
                a,
                len(a),
                w,
                r["status"],
                branch,
                theta,
                " ".join(map(str, test(w)[1])),
                r["mc_long"],
                r["historical_depth"],
                r["frontier_depth"],
                "AtlasBridge.Boundary.atlas_" + a,
                r["exclusion"],
            ]
        )
    if r["status"] == "finite":
        why = (
            "odd L count"
            if theta == ""
            else (
                "equality"
                if theta == 1
                else ("prefix fails only" if cycle <= 1 else "full cycle fails")
            )
        )
        allFinite.append([a, len(a), w, branch, theta, cycle, b2, other, cycle2, why])
assert classes == {
    (False, "excluded"): 360,
    (True, "finite"): 70,
    (True, "excluded"): 10,
}
assert len(allFinite) == 52126
assert [(t[0], t[2]) for t in boundary] == hits
fields = "rule length miller_word atlas_status branch theta equality_prefix_lengths mc_long historical_depth frontier_depth theorem existing_exclusion".split()
fresh = [x for x in boundary if x[3] == "finite"]
table(
    "theorems.csv",
    ["word", "mirror", "theta", "theorem"],
    [(t[0], t[2], t[5], t[10]) for t in boundary],
)
table("Equality-80.csv", fields, boundary)
table("Additional-70.csv", fields, fresh)
table(
    "Finite-audit.csv",
    "rule length miller_word branch theta cycle_ratio opposite_branch opposite_theta opposite_cycle_ratio outcome".split(),
    allFinite,
)
print("ledger", Counter(r["status"] for r in data))
print("eligibility", classes)
print("finite", Counter(t[-1] for t in allFinite))
print("boundary by length", Counter(t[1] for t in boundary))
print("new by length", Counter(t[1] for t in fresh))
print("long search values", Counter(t[7] for t in fresh))
assert all(t[-1] == "even cyclic runs" for t in boundary if t[3] != "finite")
print(
    "first prefix failures",
    [(t[0], str(t[4]), str(t[5])) for t in allFinite if t[-1] == "prefix fails only"][
        :6
    ],
)
best = min(t[3] for t in failed)
shortlist = [t for t in failed if t[3] == best]
assert best == F(22, 21) and len(shortlist) == 19 and len(controls) == 36
table(
    "Cycle-controls.csv",
    "rule tested_word theta cycle_ratio status period dx dy".split(),
    controls,
)
table("Closest.csv", "rule tested_word branch theta cycle_ratio".split(), shortlist)
print("cycle-only controls", len(controls), len(set(x[0] for x in controls)))
print("cycle-only finite", len(near), len(set(x[0] for x in near)))
print(
    "smallest failed ratio", best, len(shortlist), Counter(len(t[0]) for t in shortlist)
)
