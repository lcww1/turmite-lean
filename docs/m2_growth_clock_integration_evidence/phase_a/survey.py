"""survey.py -- block table of the 14 source modules (read-only on S). Writes A/source_blocks.tsv."""
import hashlib, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blocks

S = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/gci_sources/m5/research"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/gci"
M5 = "/Volumes/TurmiteData/Research"
SOURCES = [
    ("WordWalker", "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/WordWalker.lean"),
    ("PrefixCertificate", "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/PrefixCertificate.lean"),
    ("Recurrence", "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/Recurrence.lean"),
    ("PairedReturns", "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/PairedReturns.lean"),
    ("FourLeftFourRight", "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/FourLeftFourRight.lean"),
    ("GrowthClock", "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/GrowthClock.lean"),
    ("AreaClock", "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/AreaClock.lean"),
    ("ZeroTours", "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/ZeroTours.lean"),
    ("Footprint", "LLRR-doubling-parallel-20261120/footprint/Footprint.lean"),
    ("TourStarts", "LLRR-doubling-parallel-20261120/footprint/TourStarts.lean"),
    ("Triple", "LLRR-doubling-parallel-20261120/footprint/Triple.lean"),
    ("DebtGrowth", "LLRR-triple-test-20261120/proof/DebtGrowth.lean"),
    ("Clock", "LLRR-growth-strategies-20261121/clock/Clock.lean"),
    ("EdgeClock", "LLRR-growth-strategies-20261121/clock/EdgeClock.lean"),
]

if __name__ == "__main__":
    with open(os.path.join(A, "source_blocks.tsv"), "w") as f:
        f.write("module\tm5_path\tsha256\tstart\tend\tdecl_line\tkind\tprivate\tname\tfull\tfirst\n")
        for mod, rel in SOURCES:
            data = open(os.path.join(S, rel), "rb").read()
            h = hashlib.sha256(data).hexdigest()
            _, bl = blocks.parse(data)
            for b in bl:
                f.write("\t".join([mod, M5 + "/" + rel, h, str(b["start"]), str(b["end"]), str(b["decl_line"]),
                                   b["kind"], "private" if b["private"] else "", b["name"], b["full"],
                                   b["first"][:120]]) + "\n")
            print(mod, len(bl), "blocks")
