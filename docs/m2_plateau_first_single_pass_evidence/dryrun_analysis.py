"""dryrun_analysis.py - Phase 2, step 1(d) of the M2 plateau first-single-pass milestone: analysis of the two dry-run
outputs. After docs/m2_plateau_end_strip_evidence/dryrun_analysis.py (a read-only model).

Reads <scratch>/first_contact_audit_dryrun.txt, <scratch>/first_contact_statements_dryrun.txt, the generated
scripts/plateau_first_contact/TheoremStatements.lean, the Phase 1 conformance output of record
<scratch>/conform3_out.txt and the Phase 1 inventory of record <scratch>/inventory_final_out.txt, and reports: every
audited name that does not begin TurmiteLean.Highways.PlateauFirstContact. or
_private.TurmiteLean.Highways.PlateauFirstContact. (foreign names); whether any name of an earlier module
(TurmiteLean.Highways.PlateauSeparation., TurmiteLean.Highways.Plateau.) is audited (it must not be: Name.isPrefixOf
compares components); whether every audit line matches the narrowest pattern (no private prefix); the counts of public
named declarations, generated auxiliary constants (by kind) and private constants; the foundation sets by count; the
comparison of the audited names with the Phase 1 inventory (as sets, and the module of each); and whether the 45
signature blocks of the statements dry run agree with the Phase 1 #check output after normalisation. The record
wording is assembled at run time. Reads files only; writes one new file (refused if it exists); starts no process.
Run: python3 -I dryrun_analysis.py <scratch dir>"""
import os
import re
import sys

S = sys.argv[1]
REPO = "/Users/liamwelsh/Claude/turmite-lean"
OUT = os.path.join(S, "first_contact_dryrun_analysis.txt")
if os.path.exists(OUT):
    sys.exit("REFUSED: " + OUT + " exists")
WORD = "ax" + "ioms"
P = "TurmiteLean.Highways.PlateauFirstContact."
rec_any = re.compile(r"^'([^']+)' (does not depend on any " + WORD + r"|depends on " + WORD + r": \[(.*)\])$")
rec_narrow = re.compile(r"^'TurmiteLean\.Highways\.PlateauFirstContact\.[^ ]+' (does not depend on any "
                        + WORD + r"|depends on " + WORD + r": \[.*\])$")
res = []
fails = []


def ok(c, m):
    res.append(("PASS  " if c else "FAIL  ") + m)
    if not c:
        fails.append(m)


audit = open(os.path.join(S, "first_contact_audit_dryrun.txt"), encoding="utf-8").read().splitlines()
gen = [l[len("#check @"):] for l in open(REPO + "/scripts/plateau_first_contact/TheoremStatements.lean",
                                          encoding="utf-8").read().splitlines() if l.startswith("#check @")]
ok(len(gen) == 45, "the generated statements file names %d public declarations" % len(gen))
ok(all(rec_any.match(l) for l in audit), "every one of the %d audit lines is a well-formed record" % len(audit))
names = [rec_any.match(l).group(1) for l in audit if rec_any.match(l)]
ok(len(names) == len(set(names)), "no audited name occurs twice")
foreign = [n for n in names if not (n.startswith(P) or n.startswith("_private." + P))]
res.append("INFO  foreign names (outside TurmiteLean.Highways.PlateauFirstContact and its private form): %d %s"
           % (len(foreign), foreign))
earlier = [n for n in names if n.startswith("TurmiteLean.Highways.PlateauSeparation.")
           or n.startswith("_private.TurmiteLean.Highways.PlateauSeparation.")
           or n.startswith("TurmiteLean.Highways.Plateau.") or n.startswith("_private.TurmiteLean.Highways.Plateau.")]
ok(not earlier, "no constant of an earlier module (TurmiteLean.Highways.PlateauSeparation., "
   "TurmiteLean.Highways.Plateau.) is audited: %d" % len(earlier))
ok(all(rec_narrow.match(l) for l in audit), "every audit line matches the narrowest pattern (no private prefix) "
   "^'TurmiteLean\\.Highways\\.PlateauFirstContact\\.[^ ]+' (...)$")
private = [n for n in names if n.startswith("_private.")]
public = [n for n in names if n in set(gen)]
aux = [n for n in names if not n.startswith("_private.") and n not in set(gen)]
kinds = {k: [n for n in aux if k in n] for k in ("._proof_", ".match_", ".eq_")}
other = [n for n in aux if not any(k in n for k in kinds)]
ok(set(gen) <= set(names), "every one of the 45 public declarations has a record")
res.append("INFO  records %d = public named declarations %d + generated auxiliary constants %d (._proof_ %d, .match_ %d, "
           ".eq_ %d, other %d) + private %d" % (len(names), len(public), len(aux), len(kinds["._proof_"]),
                                                len(kinds[".match_"]), len(kinds[".eq_"]), len(other), len(private)))
owners = {}
for n in kinds["._proof_"]:
    o = n.split("._proof_")[0][len(P):]
    owners[o] = owners.get(o, 0) + 1
res.append("INFO  ._proof_ constants by the declaration whose proof created them: %s" % dict(sorted(owners.items())))
res.append("INFO  other auxiliary names: %s; private names: %s" % (other, private))
sets = {}
for l in audit:
    m = rec_any.match(l)
    if m:
        k = m.group(3) if m.group(3) is not None else "none"
        sets[k] = sets.get(k, 0) + 1
res.append("INFO  foundation sets by count: %s" % dict(sorted(sets.items())))
std = {"propext", "Classical.choice", "Quot.sound"}
ok(all(set(k.split(", ")) <= std for k in sets if k != "none"), "every foundation set within {propext, "
   "Classical.choice, Quot.sound}")

# the audited names against the Phase 1 inventory of record
inv = []
for line in open(os.path.join(S, "inventory_final_out.txt"), encoding="utf-8"):
    if "INV | " in line:
        parts = [x.strip() for x in line.split("INV | ", 1)[1].split(" | ")]
        inv.append(tuple(parts))
inv_names = [r[0] for r in inv]
ok(len(inv_names) == 61, "the Phase 1 inventory lists %d constants" % len(inv_names))
ok(set(inv_names) == set(names), "the audited names equal the Phase 1 inventory as sets (only in the audit: %s; only in "
   "the inventory: %s)" % (sorted(set(names) - set(inv_names)), sorted(set(inv_names) - set(names))))
by_module = {}
for n, kind, mod in inv:
    by_module[mod.rsplit(".", 1)[1]] = by_module.get(mod.rsplit(".", 1)[1], 0) + 1
res.append("INFO  Phase 1 inventory by defining module: %s" % dict(sorted(by_module.items())))

# the statements dry run against the Phase 1 conformance output of record
st = open(os.path.join(S, "first_contact_statements_dryrun.txt"), encoding="utf-8").read().splitlines()
blocks, order, extra, cur = {}, [], [], None
for line in st:
    m = re.match(r"^@?(" + re.escape(P) + r"\S+) :", line)
    if m and not line.startswith(" "):
        cur = m.group(1)
        assert cur not in blocks
        blocks[cur] = [line]
        order.append(cur)
    elif line.startswith(" ") and cur is not None:
        blocks[cur].append(line)
    else:
        extra.append(line)
        cur = None
ok(not extra, "the statements dry run parses into signature blocks only (%d unparsed lines)" % len(extra))
ok(order == gen, "its %d blocks are the 45 generated names, in order" % len(order))
co = open(os.path.join(S, "conform3_out.txt"), encoding="utf-8").read().split("\n")
cmsgs = []
for line in co:
    if not line:
        continue
    if line.startswith(" ") and cmsgs:
        cmsgs[-1] += "\n" + line
    else:
        cmsgs.append(line)
checks = [m for m in cmsgs if not m.startswith("'")]
QUAL = re.compile(r"\b(?:TurmiteLean|Highways|PlateauFirstContact|PlateauSeparation|Plateau|ZeroTours|AreaClock|"
                  r"GrowthClock|Footprint|Parity)\.")


def norm(text):
    s = re.sub(r"\s+", " ", text).strip()
    s = QUAL.sub("", s)
    return s.lstrip("@")


cdict = {P + m.split(" : ", 1)[0]: norm(m.split(" : ", 1)[1]) for m in checks}
ok(len(cdict) == 45, "Phase 1 conform3_out.txt: %d #check messages" % len(cdict))
diffs = [n for n in gen if norm(" ".join(blocks[n]).split(" : ", 1)[1]) != cdict.get(n)]
ok(not diffs, "every block agrees with the Phase 1 #check output after removing qualifiers and line breaks "
   "(differences: %s)" % diffs)
for n in diffs:
    res.append("INFO  differing block %s:\n      dry run: %s\n      Phase 1: %s"
               % (n, norm(" ".join(blocks[n]).split(" : ", 1)[1]), cdict.get(n)))
res.append("")
res.append("RESULT: %d failure(s)" % len(fails))
with open(OUT, "x", encoding="utf-8") as g:
    g.write("\n".join(res) + "\n")
print("\n".join(res))
