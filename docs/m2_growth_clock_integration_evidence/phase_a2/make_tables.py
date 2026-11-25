"""make_tables.py -- Phase A2 steps 7-8: write, into A/ev_stage/,
 (a) closure_library_hashes.tsv: the 51 library modules of the import closure of the nine new modules (names from
     OE/orchestrator_checks/new_closure_modules.txt; each path checked against `git ls-files | grep -v Replay`
     before it is opened): module, M2 SHA-256 (hashed now), the M5 snapshot's SHA-256 from
     S/inventory/research_lean_before.sha256 under LLRR-area-doubling-20261120/lean/, equal or not;
 (b) theorem_correspondence.md: one row per public declaration of the nine modules (the 105 of Phase A's
     targets_names.tsv: 88 named declarations, their structure constructors and fields, two derived instances), with
     source/destination lines from declaration_map.tsv, dependency sets from the run-of-record audit
     (EV/highways_kernel_axiom_audit.txt), text status, and term status from OE/term_correspondence/term_status.tsv;
     then the elaborated statements in full (blocks of Phase A's targets_out.txt, which the inclusion check found
     identical to EV/highways_theorem_statements.txt), the definitions as `#print` shows them
     (OE/orchestrator_checks/conform_out.txt), and three prose sections. No statement is retyped.
Usage: python3 -I make_tables.py"""
import hashlib, os, re

SP = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad"
A = SP + "/gci"
OE = SP + "/gci_orch_evidence"
S = SP + "/gci_sources"
REPO = "/Users/liamwelsh/Claude/turmite-lean"
EV = REPO + "/docs/m2_growth_clock_integration_evidence"
STAGE = A + "/ev_stage"
H = "TurmiteLean.Highways."
WORD = "ax" + "ioms"

def write_new(rel, text):
    p = os.path.join(STAGE, rel)
    assert os.path.isdir(STAGE) and not os.path.lexists(p), rel
    fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(text)
    print("written:", p, "lines:", text.count("\n"), "bytes:", len(text.encode("utf-8")))

# ---------- (a) closure_library_hashes.tsv
tracked = set(l.strip() for l in open(A + "/lib_names.txt") if l.strip())
remote = {}
for line in open(S + "/inventory/research_lean_before.sha256", encoding="utf-8"):
    h, p = line.rstrip("\n").split("  ", 1)
    remote[p] = h
mods = [l.strip() for l in open(OE + "/orchestrator_checks/new_closure_modules.txt") if l.strip()]
lib = [m for m in mods if not m.startswith(H)]
assert len(mods) == 60 and len(lib) == 51, (len(mods), len(lib))
rows = ["module\tM2 sha256 (working tree)\tM5 snapshot sha256 (LLRR-area-doubling-20261120/lean/, remote list)\tequal"]
neq = 0
for m in lib:
    rel = m.replace(".", "/") + ".lean"
    assert rel in tracked and "Replay" not in rel, rel
    h2 = hashlib.sha256(open(os.path.join(REPO, rel), "rb").read()).hexdigest()
    h5 = remote.get("LLRR-area-doubling-20261120/lean/" + rel, "ABSENT")
    neq += h2 != h5
    rows.append("%s\t%s\t%s\t%s" % (m, h2, h5, "equal" if h2 == h5 else "NOT EQUAL"))
assert neq == 0, neq
write_new("closure_library_hashes.tsv", "\n".join(rows) + "\n")
FOUND = ["Walker", "History", "Returns", "FiniteSupport", "ConfinedDuration", "PrefixReconstruction", "VisitFlux",
         "VisitFluxSymbols"]
in_closure = [f for f in FOUND if "TurmiteLean.Parity." + f in lib]
print("foundational modules in the closure:", in_closure, "not in it:", [f for f in FOUND if f not in in_closure])

# ---------- (b) theorem_correspondence.md
def blocks(text, prefix):
    out = {}; cur = None
    for line in text.splitlines():
        m = re.match(r"^@?(" + re.escape(prefix) + r"\S+) :", line)
        if m and not line.startswith(" "):
            cur = m.group(1); out[cur] = [line]
        elif line.startswith(" ") and cur is not None:
            out[cur].append(line)
        else:
            cur = None
    return {k: "\n".join(v) for k, v in out.items()}
tout = open(A + "/targets_out.txt", encoding="utf-8").read()
STMT = blocks(tout, H)
audit = {}
rec = re.compile(r"^'((?:_private\.)?TurmiteLean\.(?:Highways|Parity)\.[^ ]+)' (does not depend on any " + WORD +
                 r"|depends on " + WORD + r": \[(.*)\])$")
for line in open(EV + "/highways_kernel_" + "ax" + "iom" + "_audit.txt", encoding="utf-8"):
    m = rec.match(line.rstrip("\n"))
    assert m, line
    audit[m.group(1)] = m.group(3) if m.group(3) is not None else "none"
term = {}
for line in open(OE + "/term_correspondence/term_status.tsv", encoding="utf-8").read().splitlines()[1:]:
    mod, name, kind, ty, va = line.split("\t")
    term[name] = (ty, va)
dmap = {}
for line in open(A + "/decl_map.tsv", encoding="utf-8").read().split("\n#")[0].splitlines()[1:]:
    c = line.split("\t")
    if len(c) < 10:
        continue
    dmap[c[5]] = c
names = [l.split("\t") for l in open(A + "/targets_names.tsv", encoding="utf-8").read().splitlines()[1:]]
public = [r for r in names if not r[1].startswith("private")]
assert len(public) == 105, len(public)
SRC_FILE = {
    "WordWalker": "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/WordWalker.lean",
    "FourLeftFourRight": "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/FourLeftFourRight.lean",
    "GrowthClock": "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/GrowthClock.lean",
    "AreaClock": "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/AreaClock.lean",
    "ZeroTours": "LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/ZeroTours.lean",
    "TourStarts": "LLRR-doubling-parallel-20261120/footprint/TourStarts.lean",
    "Clock": "LLRR-growth-strategies-20261121/clock/Clock.lean",
    "EdgeClock": "LLRR-growth-strategies-20261121/clock/EdgeClock.lean"}
A_ITEMS = {"Word", "State", "step", "orbit", "blank", "llrr", "ofParity", "ofParity_step", "FourLeftFourRight.word",
           "GrowthClock.T", "GrowthClock.field", "GrowthClock.circuit", "GrowthClock.L", "GrowthClock.model",
           "GrowthClock.slow", "GrowthClock.fast", "GrowthClock.fast_parity", "State.read"}
B_GC = {"Follows", "aligned", "both_passes", "repeated_trace", "FirstAt", "first_clock", "tour_at", "Seen",
        "footprint_sandwich", "confined_prefix", "first_clock_error", "footprint_at_offset"}
def item(full, role):
    short = full[len(H):]
    base = short
    if role in ("constructor", "field"):
        base = short.rsplit(".", 1)[0]
    if base in A_ITEMS or short in A_ITEMS:
        return "§3 A"
    mod = base.split(".")[0]
    if mod == "GrowthClock" and base.split(".", 1)[1].split(".")[0] in B_GC:
        return "§3 B"
    if mod == "AreaClock":
        return "§3 B"
    if mod == "VisitedBridge":
        return "§3 B (new)"
    if mod in ("ZeroTours", "EdgeClock") or short in ("PrefixClock.Z", "Footprint.R"):
        return "§3 C"
    if short in ("Footprint.discovery_tour_even", "Footprint.physical_offset", "PrefixClock.discoveries_plus_zero"):
        return "§3 C (support of EdgeClock)"
    return "support (whole file; not needed by the targets)"
def term_status(full, mod):
    if mod == "VisitedBridge":
        assert full not in term
        return "no M5 counterpart"
    ty, va = term[full]
    if ty == "identical" and va in ("identical", "none"):
        return "identical term"
    if ty == "identical" and va == "binder names":
        return "identical up to hygienic binder names (value; type identical)"
    if ty == "binder names":
        return "identical up to hygienic binder names (type and value)"
    raise SystemExit("unexpected term status %s %s" % (full, (ty, va)))
TEXT = {"WordWalker": "whole file", "GrowthClock": "whole file", "AreaClock": "whole file", "ZeroTours": "whole file",
        "EdgeClock": "whole file (line 1 replaced)", "FourLeftFourRight": "kept verbatim", "TourStarts": "kept verbatim",
        "Clock": "kept verbatim", "VisitedBridge": "new"}
ROLE = {"declaration": None, "constructor": "constructor", "field": "field", "derived instance": "instance (derived)"}
table = ["| # | commission item | full name | kind | M5 source file : line | destination module : line | kernel "
         "dependencies (run of record) | text status | term status |",
         "|---|---|---|---|---|---|---|---|---|"]
k = 0
parent_of = {}
for mod, role, line, full in public:
    k += 1
    if role == "declaration":
        c = dmap[full]
        kind, sline, dline = c[4], c[3], c[8]
        parent_of[full] = (sline, dline)
    else:
        base = full.rsplit(".", 1)[0] if role in ("constructor", "field") else H + "Reading"
        c = dmap[base]
        kind = ROLE[role]
        sline, dline = c[3], c[8]
    if TEXT[mod].startswith("whole file"):
        dline = sline  # a whole file keeps every line in place (EdgeClock: only line 1 replaced)
    src = ("`%s` : %s" % (SRC_FILE[mod].split("/")[-1], sline)) if mod != "VisitedBridge" else "(none)"
    dst = "%s : %s" % (mod, dline)
    deps = audit[full]
    table.append("| %d | %s | `%s` | %s | %s | %s | %s | %s | %s |" % (
        k, item(full, role), full, kind, src, dst, deps, TEXT[mod], term_status(full, mod)))
m5_public = [full for mod, role, line, full in public if mod != "VisitedBridge"]
assert all(term[full][0] == "identical" for full in m5_public), [f for f in m5_public if term[f][0] != "identical"]
print("public declarations of the eight M5 modules: %d; type status identical for all" % len(m5_public))
counts = {}
for r in table[2:]:
    t = r.split(" | ")[-1].rstrip(" |")
    counts[t] = counts.get(t, 0) + 1
NAMED = ["ofParity_step", "GrowthClock.fast_parity", "GrowthClock.footprint_at_offset", "GrowthClock.footprint_sandwich",
         "GrowthClock.first_clock", "GrowthClock.first_clock_error", "GrowthClock.confined_prefix",
         "AreaClock.area_at_offset", "AreaClock.hit4_first", "AreaClock.physical_clock", "AreaClock.transfer_epoch",
         "ZeroTours.zero_gap_flat", "ZeroTours.gap_price", "ZeroTours.zero_le_elapsed", "ZeroTours.interval_price",
         "ZeroTours.quadratic_productive_budget", "ZeroTours.transfer_quadratic", "Footprint.discovery_tour_even",
         "Footprint.physical_offset", "PrefixClock.discoveries_plus_zero", "EdgeClock.edge_step",
         "EdgeClock.return_balance", "EdgeClock.bits_bound", "EdgeClock.odd_rank_interval", "EdgeClock.odd_paid",
         "EdgeClock.even_partial", "EdgeClock.local_hit_clock", "EdgeClock.sharp_zero_clock", "EdgeClock.sharp_zero_area",
         "EdgeClock.sharp_quarter_area", "VisitedBridge.seen_iff_visited_succ", "VisitedBridge.visited_iff_before",
         "VisitedBridge.seen_at_return", "VisitedBridge.seen_at_start"]
DEFS = ["Word", "State", "step", "orbit", "blank", "llrr", "ofParity", "GrowthClock.T", "GrowthClock.field",
        "GrowthClock.L", "GrowthClock.Seen", "GrowthClock.FirstAt", "AreaClock.sites", "AreaClock.area",
        "AreaClock.hit", "AreaClock.H4", "AreaClock.H8", "ZeroTours.tour", "ZeroTours.start", "ZeroTours.finish",
        "ZeroTours.zeroGap", "ZeroTours.zeroWork", "Footprint.R", "PrefixClock.Z", "EdgeClock.oddTime",
        "EdgeClock.edgeBit", "EdgeClock.cellBits", "EdgeClock.bits"]
conform = open(OE + "/orchestrator_checks/conform_out.txt", encoding="utf-8").read().splitlines()
cblocks = {}; cur = None
for line in conform:
    m = re.match(r"^(?:@\[reducible\] )?(?:structure|def) (TurmiteLean\.\S+)", line)
    m2 = re.match(r"^(TurmiteLean\.\S+) :", line)
    if m or m2:
        cur = (m or m2).group(1); cblocks[cur] = [line]
    elif cur is not None:
        cblocks[cur].append(line)
for d in DEFS:
    assert H + d in cblocks, d
for n in NAMED:
    assert H + n in STMT, n
doc = []
doc.append("# Theorem correspondence table — m2-growth-clock-integration")
doc.append("")
doc.append("Generated by `make_tables.py` (Phase A2, step 8) from `declaration_map.tsv`, `phase_a/targets_out.txt`, the run-of-"
           "record kernel dependency audit `highways_kernel_" + "ax" + "iom" + "_audit.txt` of this directory, "
           "`term_correspondence/term_status.tsv` and `orchestrator_checks/conform_out.txt` (the last two made by the "
           "orchestrating session). No statement is retyped: every statement and definition below is copied from those files.")
doc.append("")
doc.append("Rows: the %d public declarations of the nine modules under `TurmiteLean/Highways` — the 88 named declarations of "
           "`scripts/highways/TheoremStatements.lean`, the constructors and fields of the four structures, and the two "
           "instances that `deriving DecidableEq, Repr` generates for `Reading`. For a constructor, a field or a derived "
           "instance the lines are those of its structure. Source files are under `/Volumes/TurmiteData/Research/`: "
           "`WordWalker`–`ZeroTours` in `LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/`, `TourStarts.lean` in "
           "`LLRR-doubling-parallel-20261120/footprint/`, `Clock.lean` and `EdgeClock.lean` in "
           "`LLRR-growth-strategies-20261121/clock/`. Term status counts: %s." % (len(public), "; ".join(
               "%s %d" % (t, c) for t, c in sorted(counts.items()))))
doc.append("")
doc.extend(table)
doc.append("")
doc.append("## Elaborated statements of the results that the commission names")
doc.append("")
doc.append("As `#check @name` prints them (Phase A `targets_out.txt`; identical to this directory's "
           "`highways_theorem_statements.txt`, see `inclusion_check_output.txt`). The premise "
           "`∀ n, 4 * Z n ≤ n * n` of `sharp_quarter_area` is a hypothesis of that theorem: it is not proved here.")
doc.append("")
for n in NAMED:
    doc.append("```")
    doc.append(STMT[H + n])
    doc.append("```")
doc.append("")
doc.append("## The definitions, as `#print` shows them")
doc.append("")
doc.append("From `orchestrator_checks/conform_out.txt` (the orchestrating session's run).")
doc.append("")
for d in DEFS:
    doc.append("```")
    doc.extend(cblocks[H + d])
    doc.append("```")
PROSE = open(A + "/correspondence_prose.md", encoding="utf-8").read()
doc.append("")
doc.append(PROSE.rstrip("\n"))
write_new("theorem_correspondence.md", "\n".join(doc) + "\n")
print("table rows:", len(table) - 2, "term status counts:", counts)
