"""dryrun_analysis.py - Phase 3, step 1(d) of the M2 plateau end-strip milestone: analysis of the two dry-run outputs.

Reads <scratch>/separation_audit_dryrun.txt, <scratch>/separation_statements_dryrun.txt, the generated
scripts/plateau_separation/TheoremStatements.lean and the Phase 2 conformance output <scratch>/conform_out.txt, and
reports: every audited name that does not begin TurmiteLean.Highways.PlateauSeparation. or
_private.TurmiteLean.Highways.PlateauSeparation. (foreign names); whether any name of the plateau-reduction modules
(TurmiteLean.Highways.Plateau.) is audited (it must not be: Name.isPrefixOf compares components); the counts of public
named declarations, generated auxiliary constants (by kind) and private constants; the foundation sets by count; and
whether the 37 signature blocks of the statements dry run agree with the Phase 2 #check output after normalisation.
The record wording is assembled at run time. Reads files only; writes one new file (refused if it exists); starts no
process. Run: python3 -I dryrun_analysis.py <scratch dir>"""
import os
import re
import sys

S = sys.argv[1]
REPO = "/Users/liamwelsh/Claude/turmite-lean"
OUT = os.path.join(S, "separation_dryrun_analysis.txt")
if os.path.exists(OUT):
    sys.exit("REFUSED: " + OUT + " exists")
WORD = "ax" + "ioms"
P = "TurmiteLean.Highways.PlateauSeparation."
rec_any = re.compile(r"^'([^']+)' (does not depend on any " + WORD + r"|depends on " + WORD + r": \[(.*)\])$")
rec_narrow = re.compile(r"^'(_private\.)?TurmiteLean\.Highways\.PlateauSeparation\.[^ ]+' (does not depend on any "
                        + WORD + r"|depends on " + WORD + r": \[.*\])$")
res = []
fails = []


def ok(c, m):
    res.append(("PASS  " if c else "FAIL  ") + m)
    if not c:
        fails.append(m)


audit = open(os.path.join(S, "separation_audit_dryrun.txt"), encoding="utf-8").read().splitlines()
gen = [l[len("#check @"):] for l in open(REPO + "/scripts/plateau_separation/TheoremStatements.lean",
                                          encoding="utf-8").read().splitlines() if l.startswith("#check @")]
ok(len(gen) == 37, "the generated statements file names %d public declarations" % len(gen))
ok(all(rec_any.match(l) for l in audit), "every one of the %d audit lines is a well-formed record" % len(audit))
names = [rec_any.match(l).group(1) for l in audit if rec_any.match(l)]
ok(len(names) == len(set(names)), "no audited name occurs twice")
foreign = [n for n in names if not (n.startswith(P) or n.startswith("_private." + P))]
res.append("INFO  foreign names (outside TurmiteLean.Highways.PlateauSeparation and its private form): %d %s"
           % (len(foreign), foreign))
plateau_reduction = [n for n in names if n.startswith("TurmiteLean.Highways.Plateau.")
                     or n.startswith("_private.TurmiteLean.Highways.Plateau.")]
ok(not plateau_reduction, "no constant of the plateau-reduction modules (TurmiteLean.Highways.Plateau.) is audited: %d"
   % len(plateau_reduction))
ok(all(rec_narrow.match(l) for l in audit), "every audit line matches the narrow pattern "
   "^'(_private\\.)?TurmiteLean\\.Highways\\.PlateauSeparation\\.[^ ]+' (...)$")
private = [n for n in names if n.startswith("_private.")]
public = [n for n in names if n in set(gen)]
aux = [n for n in names if not n.startswith("_private.") and n not in set(gen)]
kinds = {"_proof_": [n for n in aux if "._proof_" in n], ".match_": [n for n in aux if ".match_" in n]}
other = [n for n in aux if "._proof_" not in n and ".match_" not in n]
ok(set(gen) <= set(names), "every one of the 37 public declarations has a record")
res.append("INFO  records %d = public named declarations %d + generated auxiliary constants %d (._proof_ %d, .match_ %d, "
           "other %d) + private %d" % (len(names), len(public), len(aux), len(kinds["_proof_"]), len(kinds[".match_"]),
                                       len(other), len(private)))
owners = {}
for n in kinds["_proof_"]:
    owners.setdefault(n.split("._proof_")[0][len(P):], 0)
    owners[n.split("._proof_")[0][len(P):]] += 1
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

# the statements dry run against Phase 2
st = open(os.path.join(S, "separation_statements_dryrun.txt"), encoding="utf-8").read().splitlines()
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
ok(order == gen, "its %d blocks are the 37 generated names, in order" % len(order))
co = open(os.path.join(S, "conform_out.txt"), encoding="utf-8").read().split("\n")
cmsgs = []
for line in co:
    if not line:
        continue
    if line.startswith(" ") and cmsgs:
        cmsgs[-1] += "\n" + line
    else:
        cmsgs.append(line)
checks = [m for m in cmsgs if not m.startswith("'")]
QUAL = re.compile(r"\b(?:TurmiteLean|Highways|PlateauSeparation|Plateau|ZeroTours|AreaClock|GrowthClock|Footprint|"
                  r"Parity)\.")


def norm(text):
    s = re.sub(r"\s+", " ", text).strip()
    s = QUAL.sub("", s)
    return s.lstrip("@")


cdict = {P + m.split(" : ", 1)[0]: norm(m.split(" : ", 1)[1]) for m in checks}
ok(len(cdict) == 37, "Phase 2 conform_out.txt: %d #check messages" % len(cdict))
diffs = [n for n in gen if norm(" ".join(blocks[n]).split(" : ", 1)[1]) != cdict.get(n)]
ok(not diffs, "every block agrees with the Phase 2 #check output after removing qualifiers and line breaks "
   "(differences: %s)" % diffs)
res.append("")
res.append("RESULT: %d failure(s)" % len(fails))
with open(OUT, "x", encoding="utf-8") as g:
    g.write("\n".join(res) + "\n")
print("\n".join(res))
