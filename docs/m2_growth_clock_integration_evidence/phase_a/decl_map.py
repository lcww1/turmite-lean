"""decl_map.py -- A/decl_map.tsv: one row per top-level block (declarations and commands) of the 14 source
modules, the per-destination import/header differences, and the rows of the new VisitedBridge module."""
import hashlib, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blocks
from survey import SOURCES, S, A

DEST = "/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways"
M5 = "/Volumes/TurmiteData/Research/"
WHOLE = {"WordWalker", "GrowthClock", "AreaClock", "ZeroTours", "EdgeClock"}
REDUCED = {"FourLeftFourRight", "TourStarts", "Clock"}
NOT_INTEGRATED = {
    "PrefixCertificate": "module not integrated (D2): highway-certificate machinery; no D3 target depends on it "
                         "(deps_closure.txt: 0 needed)",
    "Recurrence": "module not integrated (D2): highway-exclusion lemma for translated tails; no D3 target depends "
                  "on it (deps_closure.txt: 0 needed)",
    "PairedReturns": "module not integrated (D2): mirror-symmetric returns for pair-aligned words (needs "
                     "Parity.ReflectionLap); used only by FourLeftFourRight's no-highway theorems; no D3 target "
                     "depends on it (deps_closure.txt: 0 needed)",
    "Footprint": "no destination module: no D3 target (EdgeClock included) uses any declaration of this file "
                 "(deps_closure.txt: 0 needed); see analysis.txt, design note on Footprint",
    "Triple": "module not integrated (D2): pairs/triples strategy programme; no D3 target depends on it",
    "DebtGrowth": "module not integrated (D2): debt strategy programme; no D3 target depends on it",
}
NOTES = {
    ("FourLeftFourRight", "early_turn_break"): "closed-instance evaluation (`by decide` on `orbit word 13`); not needed",
    ("FourLeftFourRight", "paired"): "needs PairedReturns (not integrated); not needed by any D3 target",
    ("FourLeftFourRight", "exact_returns"): "needs PairedReturns (not integrated); not needed by any D3 target",
    ("FourLeftFourRight", "mirror_at_home"): "needs PairedReturns (not integrated); not needed by any D3 target",
    ("FourLeftFourRight", "no_highway"): "needs PairedReturns/Recurrence (not integrated); not needed by any D3 target",
    ("FourLeftFourRight", "displacement_zero"): "needs Recurrence/PrefixCertificate (not integrated); not needed by any D3 target",
    ("Footprint", "return_site"): "source bridge `sites` vs walker `visited` at positive returns; not needed "
                                  "by the targets; the new VisitedBridge.seen_at_return covers the same ground",
    ("Footprint", "return_area_even"): "needs Parity.ReflectionLap; not needed by the targets",
    ("Footprint", "early_returns"): "",
    ("TourStarts", "early_returns"): "closed-instance evaluation (`decide +kernel` on `W Parity.blank` at times "
                                     "4, 8 and all n < 10); not needed",
    ("TourStarts", "first_gap"): "closed-instance evaluation (`decide +kernel` on `area llrr` at 3, 8, 9; uses "
                                 "early_returns); not needed",
    ("TourStarts", "one_start_increment"): "uses Footprint's weight (not integrated); not needed by EdgeClock",
    ("TourStarts", "start_interval"): "uses Footprint's footprintSum/sum_succ (not integrated); not needed by EdgeClock",
    ("TourStarts", "physical_epoch"): "uses start_interval / footprintSum; not needed",
    ("TourStarts", "sharp_dyadic_starts"): "conditional dyadic theorem (budget hypothesis); not needed",
    ("TourStarts", "interpolate_offset"): "private helper of sharp_area_all_times; not needed",
    ("TourStarts", "sharp_area_all_times"): "conditional dyadic theorem (budget hypothesis); not needed",
    ("TourStarts", "first_stretch_paid"): "pairs strategy; rests on first_gap (closed-instance); not needed",
    ("TourStarts", "global_pairs_suffice"): "pairs strategy (conditional); not needed",
    ("Triple", "early_two"): "closed-instance evaluation (`decide +kernel` on `area llrr 44`)",
    ("Triple", "initial_allowance"): "closed-instance evaluation (`decide +kernel` on `area llrr 79`)",
    ("Clock", "S"): "footprint-mass prefix sum (Footprint.footprintSum, not integrated); not needed by EdgeClock",
    ("Clock", "quadratic_iff"): "unconditional equivalence, but needs physical_envelope/prefix_capacity and "
                                "through them Footprint (weight, footprintSum, mass_even_of_gap, return_area_even, "
                                "Parity.ReflectionLap) and TourStarts.start_interval; not a D3 target",
    ("Clock", "necessary"): "unconditional (all-time quadratic bound => Z bound); not a D3 target",
    ("Clock", "clocks"): "uses S and TourStarts.start_interval; not needed by EdgeClock",
    ("Clock", "physical_envelope"): "uses clocks (S); not needed by EdgeClock",
    ("Clock", "prefix_capacity"): "footprint-mass bound (uses mass_even_of_gap via odd_zero); not needed",
    ("Clock", "even_prefix"): "footprint-mass bound; not needed",
    ("Clock", "endpoint_suffices"): "conditional (paid hypothesis); not needed",
    ("Clock", "signed_endpoint_growth"): "conditional (paid hypothesis); not needed",
    ("Clock", "cut_price"): "debt programme (DebtGrowth.partitionDebt); not needed",
    ("Clock", "dyadic_prefix_from_debt"): "debt programme (conditional); not needed",
    ("Clock", "all_prefix_from_debt"): "debt programme (conditional); not needed",
    ("Clock", "sharp_growth_from_debt"): "debt programme (conditional); not needed",
    ("Clock", "dyadic_signed_growth"): "conditional (cumulative budget hypothesis); not needed",
}


def key(b):
    return ("print:" + b["name"]) if b["kind"] == "print" else b["name"]


def main():
    plan = {}
    for l in list(open(os.path.join(A, "build_plan.tsv")))[1:]:
        r = l.rstrip("\n").split("\t")
        if r[1] == "kept":
            plan[(r[0], r[3])] = (int(r[6]), int(r[7]))
    rows = []
    for mod, rel in SOURCES:
        data = open(os.path.join(S, rel), "rb").read()
        sha = hashlib.sha256(data).hexdigest()
        _, bl = blocks.parse(data)
        path = M5 + rel
        for b in bl:
            k = key(b)
            kind = b["kind"] + (" (private)" if b["private"] else "")
            name = b["full"] if b["kind"] not in ("print", "moddoc") else (
                "#print axioms " + b["name"] if b["kind"] == "print" else "module docstring")
            dest, dline, note = "", "", ""
            if mod in WHOLE:
                status = "whole-file"
                dest = "TurmiteLean.Highways." + mod
                dline = str(b["start"])
                if mod == "EdgeClock" and b["kind"] == "import":
                    note = "line 1 changed: `import Clock` -> `import TurmiteLean.Highways.Clock`"
            elif mod in REDUCED:
                if (mod, k) in plan and b["kind"] not in ("namespace", "open", "end", "import", "moddoc"):
                    status = "kept verbatim"
                    dest = "TurmiteLean.Highways." + mod
                    ds, de = plan[(mod, k)]
                    dline = "%d-%d" % (ds, de)
                    note = "needed by a D3 target (deps_closure.txt)" if b["kind"] != "print" else \
                        "#print axioms line of a kept theorem"
                elif b["kind"] in ("namespace", "end") or (b["kind"] == "open" and b["start"] <= 10):
                    status = "kept verbatim (header command)"
                    dest = "TurmiteLean.Highways." + mod
                    note = "namespace/open/end line copied from the source"
                elif b["kind"] == "import":
                    status = "replaced"
                    dest = "TurmiteLean.Highways." + mod
                    dline = "1"
                    note = {"FourLeftFourRight": "`import TurmiteLean.Highways.PairedReturns` -> `import TurmiteLean.Highways.WordWalker`",
                            "TourStarts": "`import Footprint` -> `import TurmiteLean.Highways.ZeroTours`",
                            "Clock": "`import DebtGrowth` -> `import TurmiteLean.Highways.TourStarts`"}[mod]
                elif b["kind"] == "moddoc":
                    status = "omitted"
                    note = "source module docstring (describes the whole source module); replaced by the reduced-copy header"
                elif b["kind"] == "open":
                    status = "omitted"
                    note = "mid-file `open DebtGrowth (...)` (DebtGrowth not integrated); no kept text uses its aliases (collision_check.txt)"
                elif b["kind"] == "print":
                    status = "omitted"
                    note = "#print axioms line of an omitted theorem"
                else:
                    status = "omitted"
                    note = NOTES.get((mod, b["name"]), "not needed by any D3 target (deps_closure.txt)")
            else:
                status = "omitted"
                note = NOT_INTEGRATED[mod]
                extra = NOTES.get((mod, b["name"]))
                if extra:
                    note += "; " + extra
            if mod in REDUCED and status.startswith("kept verbatim (header") :
                # destination line of header command from build plan
                for l in list(open(os.path.join(A, "build_plan.tsv")))[1:]:
                    r = l.rstrip("\n").split("\t")
                    if r[0] == mod and r[1] == "header-command" and int(r[4]) == b["start"]:
                        dline = r[6]
            rows.append([mod, path, sha, str(b["start"]) + ("-" + str(b["end"]) if b["end"] != b["start"] else ""),
                         kind, name, status, dest, dline, note])
    # new module
    vb = open(os.path.join(DEST, "VisitedBridge.lean"), "rb").read()
    vsha = hashlib.sha256(vb).hexdigest()
    _, vbl = blocks.parse(vb)
    for b in vbl:
        if b["kind"] in ("namespace", "end", "open", "import", "moddoc"):
            continue
        name = b["full"] if b["kind"] != "print" else "#print axioms " + b["name"]
        rows.append(["VisitedBridge", "(new in this milestone; no source)", "",
                     "", b["kind"] + (" (private)" if b["private"] else ""), name, "new",
                     "TurmiteLean.Highways.VisitedBridge",
                     "%d-%d" % (b["start"], b["end"]) if b["end"] != b["start"] else str(b["start"]),
                     "helper lemma (private)" if b["private"] else (
                         "fixed statement of the brief (D4)" if b["kind"] == "theorem" else "#print axioms of a D4 theorem")])
    with open(os.path.join(A, "decl_map.tsv"), "w") as f:
        f.write("source_module\tsource_file_m5\tsource_sha256\tsource_line\tkind\tname\tstatus\t"
                "destination_module\tdestination_line\treason_or_note\n")
        for r in rows:
            f.write("\t".join(r) + "\n")
        f.write("\n# per-destination differences (import lines and headers)\n")
        f.write("# destination\tsha256\tdifference\n")
        for m, diff in [
            ("WordWalker", "none (byte-identical to the source)"),
            ("GrowthClock", "none (byte-identical to the source)"),
            ("AreaClock", "none (byte-identical to the source)"),
            ("ZeroTours", "none (byte-identical to the source)"),
            ("EdgeClock", "line 1 only: `import Clock` -> `import TurmiteLean.Highways.Clock`"),
            ("FourLeftFourRight", "import `TurmiteLean.Highways.PairedReturns` -> `TurmiteLean.Highways.WordWalker`; new reduced-copy header doc comment (lines 3-12); only `word` kept"),
            ("TourStarts", "import `Footprint` -> `TurmiteLean.Highways.ZeroTours`; source module docstring replaced by the reduced-copy header (lines 3-13); 5 declarations + 1 #print kept"),
            ("Clock", "import `DebtGrowth` -> `TurmiteLean.Highways.TourStarts`; source module docstring replaced by the reduced-copy header (lines 3-14); mid-file `open DebtGrowth (...)` omitted; 2 declarations kept"),
            ("VisitedBridge", "new module (D4); header doc comment says it is new"),
        ]:
            d = open(os.path.join(DEST, m + ".lean"), "rb").read()
            f.write("# %s\t%s\t%s\n" % (m, hashlib.sha256(d).hexdigest(), diff))
    counts = {}
    for r in rows:
        counts[(r[0], r[6])] = counts.get((r[0], r[6]), 0) + 1
    for k in sorted(counts):
        print(k, counts[k])


if __name__ == "__main__":
    main()
