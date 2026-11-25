"""build_reduced.py -- write the three reduced modules and EdgeClock into REPO/TurmiteLean/Highways/.

Kept text is copied from the source as byte ranges of whole lines (blocks.py line ranges); nothing kept is
retyped. Only the import line(s), the new header doc comment, and the blank separator lines are written by
this script. Refuses to overwrite an existing destination file. Writes A/build_plan.tsv.
"""
import hashlib, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blocks
from survey import S, A

DEST = "/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways"
M5 = "/Volumes/TurmiteData/Research/"
PHRASE = ("reduced copy: the declarations below are verbatim; omitted declarations are listed in the "
          "integration manifest.")

PLAN = [
    {
        "module": "FourLeftFourRight",
        "rel": "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/FourLeftFourRight.lean",
        "imports": ["import TurmiteLean.Highways.WordWalker"],
        "note": ["Import line: the source imports `TurmiteLean.Highways.PairedReturns`; this module imports",
                 "`TurmiteLean.Highways.WordWalker`, which defines `Word`."],
        "keep": ["word"],
        "doc_then_namespace_blank": True,
    },
    {
        "module": "TourStarts",
        "rel": "LLRR-doubling-parallel-20261120/footprint/TourStarts.lean",
        "imports": ["import TurmiteLean.Highways.ZeroTours"],
        "note": ["Import line: the source imports `Footprint`; this module imports `TurmiteLean.Highways.ZeroTours`.",
                 "The source's module docstring and the `#print axioms` lines of omitted theorems are not",
                 "reproduced."],
        "keep": ["R", "clock_mono", "index_unique", "discovery_tour_even", "physical_offset",
                 "print:discovery_tour_even"],
        "doc_then_namespace_blank": False,
    },
    {
        "module": "Clock",
        "rel": "LLRR-growth-strategies-20261121/clock/Clock.lean",
        "imports": ["import TurmiteLean.Highways.TourStarts"],
        "note": ["Import line: the source imports `DebtGrowth`; this module imports `TurmiteLean.Highways.TourStarts`,",
                 "which provides the namespace opened here as `Footprint`. The source's module docstring, its later",
                 "`open DebtGrowth (partitionDebt cost excess)` command and the `#print axioms` lines of omitted",
                 "theorems are not reproduced."],
        "keep": ["Z", "discoveries_plus_zero"],
        "doc_then_namespace_blank": False,
    },
]


def key(b):
    return ("print:" + b["name"]) if b["kind"] == "print" else b["name"]


def write_new(path, data):
    if os.path.exists(path):
        raise SystemExit("REFUSED: destination exists: " + path)
    with open(path, "wb") as f:
        f.write(data)


def main():
    rows = []
    for p in PLAN:
        src = os.path.join(S, p["rel"])
        data = open(src, "rb").read()
        sha = hashlib.sha256(data).hexdigest()
        lines, bl = blocks.parse(data)
        header_cmds = [b for b in bl if b["kind"] in ("namespace", "open") and b["start"] <= 10]
        ends = [b for b in bl if b["kind"] == "end"]
        assert len(ends) == 1 and ends[0]["end"] == len(lines), p["module"]
        kept = []
        for k in p["keep"]:
            hits = [b for b in bl if key(b) == k and b["kind"] not in ("namespace", "open", "end", "import", "moddoc")]
            assert len(hits) == 1, (p["module"], k, len(hits))
            kept.append(hits[0])
        kept.sort(key=lambda b: b["start"])  # source order
        out = []  # list of bytes lines
        for imp in p["imports"]:
            out.append(imp.encode("utf-8"))
        out.append(b"")
        doc = ["/-!",
               "Reduced copy of the M5 source file",
               "`" + M5 + p["rel"] + "`,",
               "SHA-256 `" + sha + "`.",
               "",
               PHRASE,
               ""] + p["note"] + ["-/"]
        for d in doc:
            out.append(d.encode("utf-8"))
        if p["doc_then_namespace_blank"]:
            out.append(b"")
        # namespace and open lines exactly as in the source (by line range)
        for b in header_cmds:
            for ln in range(b["start"], b["end"] + 1):
                out.append(lines[ln - 1])
                rows.append((p["module"], "header-command", b["kind"], b["name"], ln, ln, len(out), len(out)))
        if p["doc_then_namespace_blank"]:
            pass
        for b in kept:
            out.append(b"")
            d0 = len(out) + 1
            for ln in range(b["start"], b["end"] + 1):
                out.append(lines[ln - 1])
            rows.append((p["module"], "kept", b["kind"], key(b), b["start"], b["end"], d0, len(out)))
        out.append(b"")
        e = ends[0]
        out.append(lines[e["start"] - 1])
        rows.append((p["module"], "header-command", "end", e["name"], e["start"], e["start"], len(out), len(out)))
        payload = b"\n".join(out) + b"\n"
        write_new(os.path.join(DEST, p["module"] + ".lean"), payload)
        print(p["module"], "lines", len(out), "bytes", len(payload), "sha256", hashlib.sha256(payload).hexdigest())

    # EdgeClock: identical except line 1
    rel = "LLRR-growth-strategies-20261121/clock/EdgeClock.lean"
    data = open(os.path.join(S, rel), "rb").read()
    first, rest = data.split(b"\n", 1)
    assert first == b"import Clock", first
    payload = b"import TurmiteLean.Highways.Clock\n" + rest
    write_new(os.path.join(DEST, "EdgeClock.lean"), payload)
    rows.append(("EdgeClock", "line-1-replaced", "import", "Clock -> TurmiteLean.Highways.Clock", 1, 1, 1, 1))
    print("EdgeClock lines", payload.count(b"\n"), "bytes", len(payload), "sha256", hashlib.sha256(payload).hexdigest())

    with open(os.path.join(A, "build_plan.tsv"), "w") as f:
        f.write("module\trole\tkind\tname\tsrc_start\tsrc_end\tdest_start\tdest_end\n")
        for r in rows:
            f.write("\t".join(map(str, r)) + "\n")


if __name__ == "__main__":
    main()
