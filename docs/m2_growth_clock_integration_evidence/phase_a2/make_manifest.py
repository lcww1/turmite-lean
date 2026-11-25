"""make_manifest.py -- Phase A2 step 7: write A/ev_stage/INTEGRATION_MANIFEST.md, the source/dependency/provenance
manifest. Tables (sources, destinations, counts) are computed here from files: the orchestrating session's
provenance/closure_modules.tsv (each local copy under S re-hashed against it), the nine destination modules,
declaration_map.tsv, closure_library_hashes.tsv (already staged), the run-of-record audit, and the term-status table.
Facts about the M5 are the orchestrating session's (provenance_facts_v2.md) and are marked as such. Usage:
python3 -I make_manifest.py"""
import hashlib, os, re

SP = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad"
A = SP + "/gci"
OE = SP + "/gci_orch_evidence"
S = SP + "/gci_sources"
REPO = "/Users/liamwelsh/Claude/turmite-lean"
EV = REPO + "/docs/m2_growth_clock_integration_evidence"
STAGE = A + "/ev_stage"
H = "TurmiteLean.Highways."
def sha_b(b): return hashlib.sha256(b).hexdigest()

# ---- section 3: sources
FATE = {
    "TurmiteLean.Highways.WordWalker": ("whole file", "WordWalker"),
    "TurmiteLean.Highways.PrefixCertificate": ("not integrated: highway-certificate machinery, needed only by FourLeftFourRight's no-highway theorems", None),
    "TurmiteLean.Highways.Recurrence": ("not integrated: translated-tail exclusion, same reason", None),
    "TurmiteLean.Highways.PairedReturns": ("not integrated: mirror-symmetric returns of pair-aligned words (imports Parity.ReflectionLap), same reason", None),
    "TurmiteLean.Highways.FourLeftFourRight": ("reduced: `word` only", "FourLeftFourRight"),
    "TurmiteLean.Highways.GrowthClock": ("whole file", "GrowthClock"),
    "TurmiteLean.Highways.AreaClock": ("whole file", "AreaClock"),
    "TurmiteLean.Highways.ZeroTours": ("whole file", "ZeroTours"),
    "Footprint": ("not integrated: no integrated result needs any of its declarations", None),
    "TourStarts": ("reduced: `R`, `clock_mono`, `index_unique`, `discovery_tour_even`, `physical_offset` and one `#print axioms` line", "TourStarts"),
    "Triple": ("not integrated: pairs/triples strategy programme", None),
    "DebtGrowth": ("not integrated: debt strategy programme", None),
    "Clock": ("reduced: `Z`, `discoveries_plus_zero`", "Clock"),
    "EdgeClock": ("whole file except the import line", "EdgeClock"),
}
cm = [l.rstrip("\n").split("\t") for l in open(OE + "/provenance/closure_modules.tsv", encoding="utf-8")][1:]
src_rows = ["| # | module (on the M5) | M5 file under `/Volumes/TurmiteData/Research/` | bytes | SHA-256 | local copy | what became of it |",
            "|---|---|---|---|---|---|---|"]
for i, r in enumerate(cm, 1):
    mod, path, size, mtime, h = r[0], r[1], r[2], r[3], r[4]
    rel = path[len("/Volumes/TurmiteData/Research/"):]
    local = open(S + "/m5/research/" + rel, "rb").read()
    ok = sha_b(local) == h and str(len(local)) == size
    src_rows.append("| %d | `%s` | `%s` | %s | `%s` | %s | %s |" % (i, mod, rel, size, h, "same hash" if ok else "DIFFERS", FATE[mod][0]))
    assert ok, mod

# ---- section 4: destinations
SRCPATH = {r[0]: r[1] for r in cm}
DEST = [("WordWalker", "TurmiteLean.Highways.WordWalker"), ("FourLeftFourRight", "TurmiteLean.Highways.FourLeftFourRight"),
        ("GrowthClock", "TurmiteLean.Highways.GrowthClock"), ("AreaClock", "TurmiteLean.Highways.AreaClock"),
        ("ZeroTours", "TurmiteLean.Highways.ZeroTours"), ("TourStarts", "TourStarts"), ("Clock", "Clock"),
        ("EdgeClock", "EdgeClock"), ("VisitedBridge", None)]
dest_rows = ["| destination file | lines | bytes | SHA-256 | source | import line(s) in the source | import line(s) now | namespace |",
             "|---|---|---|---|---|---|---|---|"]
for name, srcmod in DEST:
    p = REPO + "/TurmiteLean/Highways/%s.lean" % name
    d = open(p, "rb").read()
    text = d.decode("utf-8")
    imports_now = [l[len("import "):] for l in text.split("\n") if l.startswith("import ")]
    ns = sorted(set(re.findall(r"^namespace (\S+)", text, flags=re.M)))
    if srcmod:
        s = open(S + "/m5/research/" + SRCPATH[srcmod][len("/Volumes/TurmiteData/Research/"):], encoding="utf-8").read()
        imports_then = [l[len("import "):] for l in s.split("\n") if l.startswith("import ")]
        source = "`%s` (%s)" % (srcmod, FATE[srcmod][0].split(":")[0])
    else:
        imports_then = []
        source = "new in this milestone"
    dest_rows.append("| `TurmiteLean/Highways/%s.lean` | %d | %d | `%s` | %s | %s | %s | %s |" % (
        name, d.count(b"\n"), len(d), sha_b(d), source,
        ", ".join("`%s`" % x for x in imports_then) or "—", ", ".join("`%s`" % x for x in imports_now),
        ", ".join("`%s`" % x for x in ns)))

# ---- section 6: counts per module from declaration_map.tsv
DECL = {"theorem", "def", "abbrev", "structure", "instance", "noncomputable def", "noncomputable abbrev", "inductive", "class"}
counts = {}
order = []
for line in open(A + "/decl_map.tsv", encoding="utf-8").read().split("\n#")[0].splitlines()[1:]:
    c = line.split("\t")
    if len(c) < 10 or c[0] == "VisitedBridge":
        continue
    kind = c[4].replace(" (private)", "")
    if kind not in DECL:
        continue
    if c[0] not in counts:
        counts[c[0]] = {}; order.append(c[0])
    counts[c[0]][c[6]] = counts[c[0]].get(c[6], 0) + 1
cnt_rows = ["| source module | declarations | whole file | kept verbatim | omitted |", "|---|---|---|---|---|"]
tot = [0, 0, 0, 0]
for m in order:
    w, k, o = counts[m].get("whole-file", 0), counts[m].get("kept verbatim", 0), counts[m].get("omitted", 0)
    n = w + k + o
    tot = [tot[0] + n, tot[1] + w, tot[2] + k, tot[3] + o]
    cnt_rows.append("| %s | %d | %d | %d | %d |" % (m, n, w, k, o))
cnt_rows.append("| **total** | **%d** | **%d** | **%d** | **%d** |" % tuple(tot))
assert tot == [307, 104, 8, 195], tot

# ---- figures from the evidence of run 2
aud_name = "highways_kernel_" + "ax" + "iom" + "_audit.txt"
aud = open(EV + "/" + aud_name, encoding="utf-8").read().splitlines()
foreign = [l for l in aud if l.startswith("'TurmiteLean.Parity.")]
assert len(aud) == 419 and len(foreign) == 4
cl = [l.split("\t") for l in open(STAGE + "/closure_library_hashes.tsv", encoding="utf-8").read().splitlines()[1:]]
assert len(cl) == 51 and all(r[3] == "equal" for r in cl)
lib = [r[0] for r in cl]
FOUND = ["Walker", "History", "Returns", "FiniteSupport", "ConfinedDuration", "PrefixReconstruction", "VisitFlux", "VisitFluxSymbols"]
fin = [f for f in FOUND if "TurmiteLean.Parity." + f in lib]
fout = [f for f in FOUND if f not in fin]
ff = open(OE + "/provenance/fetched_files.sha256", encoding="utf-8").read().splitlines()

doc = open(A + "/manifest_template.md", encoding="utf-8").read()
fill = {
    "SOURCES_TABLE": "\n".join(src_rows),
    "DEST_TABLE": "\n".join(dest_rows),
    "COUNTS_TABLE": "\n".join(cnt_rows),
    "FOREIGN_LINES": "\n".join("    " + l for l in foreign),
    "AUDIT_RECORDS": str(len(aud)),
    "FOUND_IN": ", ".join("`%s`" % f for f in fin),
    "FOUND_OUT": ", ".join("`%s`" % f for f in fout),
    "N_FOUND_IN": str(len(fin)),
    "FETCHED_LINES": str(len(ff)),
}
for k, v in fill.items():
    assert "{{" + k + "}}" in doc, k
    doc = doc.replace("{{" + k + "}}", v)
assert "{{" not in doc
p = STAGE + "/INTEGRATION_MANIFEST.md"
assert not os.path.lexists(p)
fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
with os.fdopen(fd, "w", encoding="utf-8") as f:
    f.write(doc)
print("written:", p, "lines:", doc.count("\n"), "bytes:", len(doc.encode("utf-8")))
print("foundational in closure:", fin, "not:", fout, "fetched list lines:", len(ff))
