"""verbatim_check.py -- check the destination modules against their sources. Writes A/verbatim_check.txt.

Checks
 W. whole files: SHA-256 of destination == SHA-256 of source (WordWalker, GrowthClock, AreaClock, ZeroTours).
 E. EdgeClock: destination bytes after the first newline == source bytes after the first newline;
    the two first lines are printed.
 R1. reduced modules, by the build plan: each kept block's destination line range == its source line range.
 R2. reduced modules, independently of the plan: the destination is re-parsed; every declaration or
    #print block must equal, byte for byte, the source block with the same name (and kind).
 R3. reduced modules: every destination line is classified: kept-block line, header command (namespace /
    open / end) equal to the corresponding source line, import line, header doc comment, or blank.
    Anything else is reported.
 F. forbidden tokens in every destination file (sorry, admit, axiom, native_decide, unsafe, implemented_by,
    #eval, #reduce, decide +kernel).
"""
import hashlib, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blocks
from survey import S, A

DEST = "/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways"
SRC = {
    "WordWalker": "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/WordWalker.lean",
    "FourLeftFourRight": "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/FourLeftFourRight.lean",
    "GrowthClock": "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/GrowthClock.lean",
    "AreaClock": "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/AreaClock.lean",
    "ZeroTours": "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/ZeroTours.lean",
    "TourStarts": "LLRR-doubling-parallel-20261120/footprint/TourStarts.lean",
    "Clock": "LLRR-growth-strategies-20261121/clock/Clock.lean",
    "EdgeClock": "LLRR-growth-strategies-20261121/clock/EdgeClock.lean",
}
WHOLE = ["WordWalker", "GrowthClock", "AreaClock", "ZeroTours"]
REDUCED = ["FourLeftFourRight", "TourStarts", "Clock"]
NEW = ["VisitedBridge"]


def key(b):
    return ("print:" + b["name"]) if b["kind"] == "print" else (b["kind"] + ":" + b["name"])


def main():
    out = []
    fails = 0

    def rd(p):
        return open(p, "rb").read()

    out.append("== W. whole files")
    for m in WHOLE:
        s = rd(os.path.join(S, SRC[m])); d = rd(os.path.join(DEST, m + ".lean"))
        hs, hd = hashlib.sha256(s).hexdigest(), hashlib.sha256(d).hexdigest()
        ok = hs == hd
        fails += not ok
        out.append("%s %s source %s destination %s" % ("OK  " if ok else "FAIL", m, hs, hd))

    out.append("== E. EdgeClock (identical after line 1)")
    s = rd(os.path.join(S, SRC["EdgeClock"])); d = rd(os.path.join(DEST, "EdgeClock.lean"))
    s1, srest = s.split(b"\n", 1); d1, drest = d.split(b"\n", 1)
    ok = srest == drest
    fails += not ok
    out.append("%s rest-of-file identical (%d bytes); source line 1: %r; destination line 1: %r"
               % ("OK  " if ok else "FAIL", len(srest), s1.decode(), d1.decode()))
    out.append("     sha256 of rest: source %s destination %s" % (hashlib.sha256(srest).hexdigest(),
                                                                   hashlib.sha256(drest).hexdigest()))

    out.append("== R1. reduced modules: kept blocks by build plan")
    plan = [l.rstrip("\n").split("\t") for l in open(os.path.join(A, "build_plan.tsv"))][1:]
    for m in REDUCED:
        sl = rd(os.path.join(S, SRC[m])).split(b"\n")
        dl = rd(os.path.join(DEST, m + ".lean")).split(b"\n")
        for r in plan:
            if r[0] != m:
                continue
            ss, se, ds, de = map(int, r[4:8])
            ok = sl[ss - 1:se] == dl[ds - 1:de]
            fails += not ok
            out.append("%s %s %s %s source %d-%d destination %d-%d" % ("OK  " if ok else "FAIL", m, r[1], r[3],
                                                                       ss, se, ds, de))

    out.append("== R2. reduced modules: independent re-parse (destination block == same-named source block)")
    for m in REDUCED:
        sdata = rd(os.path.join(S, SRC[m])); ddata = rd(os.path.join(DEST, m + ".lean"))
        slines, sbl = blocks.parse(sdata)
        dlines, dbl = blocks.parse(ddata)
        sidx = {}
        for b in sbl:
            sidx.setdefault(key(b), []).append(b)
        for b in dbl:
            if b["kind"] in ("import", "moddoc", "namespace", "open", "end", "section"):
                continue
            dtext = b"\n".join(dlines[b["start"] - 1:b["end"]])
            cands = sidx.get(key(b), [])
            match = [c for c in cands if b"\n".join(slines[c["start"] - 1:c["end"]]) == dtext]
            ok = len(match) == 1
            fails += not ok
            out.append("%s %s %s destination %d-%d == source %s" % (
                "OK  " if ok else "FAIL", m, key(b), b["start"], b["end"],
                ", ".join("%d-%d" % (c["start"], c["end"]) for c in match) or "NONE"))

    out.append("== R3. reduced modules: every destination line classified")
    for m in REDUCED:
        sl = rd(os.path.join(S, SRC[m])).split(b"\n")
        raw = rd(os.path.join(DEST, m + ".lean"))
        dl = raw.split(b"\n")
        if dl and dl[-1] == b"":
            dl = dl[:-1]
        cls = [None] * len(dl)
        for r in plan:
            if r[0] != m:
                continue
            ss, se, ds, de = map(int, r[4:8])
            for k in range(ds, de + 1):
                if r[1] == "kept":
                    cls[k - 1] = "kept"
                else:
                    cls[k - 1] = "header-command" if dl[k - 1] == sl[ss - 1 + (k - ds)] else "MISMATCH"
        # header doc comment: from the first line starting with /-! to the first line that is -/
        i0 = next(i for i, l in enumerate(dl) if l.startswith(b"/-!"))
        i1 = next(i for i in range(i0, len(dl)) if dl[i] == b"-/")
        for k in range(i0, i1 + 1):
            cls[k] = cls[k] or "header-doc"
        for k, l in enumerate(dl):
            if cls[k] is None:
                if l.startswith(b"import "):
                    cls[k] = "import"
                elif l.strip() == b"":
                    cls[k] = "blank"
                else:
                    cls[k] = "UNCLASSIFIED"
        counts = {}
        for c in cls:
            counts[c] = counts.get(c, 0) + 1
        bad = [k + 1 for k, c in enumerate(cls) if c in ("UNCLASSIFIED", "MISMATCH")]
        fails += bool(bad)
        out.append("%s %s lines %d: %s%s" % ("OK  " if not bad else "FAIL", m, len(dl),
                                              ", ".join("%s=%d" % kv for kv in sorted(counts.items())),
                                              (" bad lines " + str(bad)) if bad else ""))
        out.append("     import line(s): %s" % [l.decode() for l in dl if l.startswith(b"import ")])
        out.append("     raw ends with newline: %s" % raw.endswith(b"\n"))

    out.append("== F. forbidden tokens in destination files")
    pat = re.compile(rb"\bsorry\b|\badmit\b|^\s*axiom\b|\baxiom\s+\w+\s*:|native_decide|\bunsafe\b|implemented_by|"
                     rb"#eval|#reduce|decide\s*\+kernel", re.M)
    for m in WHOLE + REDUCED + ["EdgeClock"] + NEW:
        d = rd(os.path.join(DEST, m + ".lean"))
        hits = [(d[:mt.start()].count(b"\n") + 1, mt.group().decode()) for mt in pat.finditer(d)]
        fails += bool(hits)
        out.append("%s %s %s" % ("OK  " if not hits else "FAIL", m, hits if hits else "none"))

    out.append("== destination files")
    for m in WHOLE + REDUCED + ["EdgeClock"] + NEW:
        d = rd(os.path.join(DEST, m + ".lean"))
        status = ("whole-file" if m in WHOLE else "reduced" if m in REDUCED else
                  "whole-file except line 1" if m == "EdgeClock" else "new")
        out.append("%s\t%s\tlines %d\tbytes %d\tsha256 %s" % (m, status, d.count(b"\n"), len(d),
                                                            hashlib.sha256(d).hexdigest()))
    out.append("TOTAL FAILURES: %d" % fails)
    open(os.path.join(A, "verbatim_check.txt"), "w").write("\n".join(out) + "\n")
    print("\n".join(out))


if __name__ == "__main__":
    main()
