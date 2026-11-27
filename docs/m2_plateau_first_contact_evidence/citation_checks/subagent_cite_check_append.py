# cite_check_append_v4.py — check the session's pinned clarification v6 (reads named files; writes under A only).
# usage: python3 -I cite_check_append_v3.py PINNED OUT
# Citation checking only; it checks no proof.
import os, re, sys, hashlib

REPO = "/Users/liamwelsh/Claude/turmite-lean"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pfc"
OPEN = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pfc_inputs_open"
NOREPLAY = OPEN + "/lean_files_no_replay.txt"
MAP = {"docs/m2_plateau_first_contact_evidence/codex_review_RESULT.json": OPEN + "/codex_review_RESULT.json"}

pinned, out_path = sys.argv[1], sys.argv[2]
assert os.path.realpath(out_path).startswith(os.path.realpath(A) + os.sep)
noreplay = set(l.strip() for l in open(NOREPLAY, encoding="utf-8") if l.strip())
cache = {}
def lines_of(rel):
    if rel not in cache:
        if rel.startswith("TurmiteLean/"):
            assert "Replay" not in rel and rel in noreplay, rel
        cache[rel] = open(MAP.get(rel, os.path.join(REPO, rel)), encoding="utf-8").read().split("\n")
    return cache[rel]

raw = open(pinned, "rb").read()
text = raw.decode("utf-8")
res, fails = [], 0
def ok(c, m):
    global fails
    if not c:
        fails += 1
    res.append(("PASS  " if c else "FAIL  ") + m)

ok(hashlib.sha256(raw).hexdigest() == "be39004b963defa2251667e1343dcda3b31526f4b8cfe399ccdb50f7eb40adc2" and len(raw) == 7753,
   f"pinned text: {len(raw)} bytes, sha256 as pinned")
ok(text.startswith("\n## ") and text.endswith("\n"), "begins with one empty line and a level-2 heading; ends with a line break")
rb = open(os.path.join(REPO, "docs/m2_plateau_end_strip_report.md"), "rb").read()
ok(len(rb) == 29200 and hashlib.sha256(rb).hexdigest() == "260de3c37a1e8a8b91a6d0c41cbed078d591b242a8fb6cbbbcfbd975fcb11ee0",
   "the report is the baseline version (29,200 bytes, sha256 260de3c3…)")

n = 0
for m in re.finditer(r"\[M2:([^:\]]+):(\d+)(?:-(\d+))?\]", text):
    n += 1
    rel, a, b = m.group(1), int(m.group(2)), int(m.group(3) or m.group(2))
    bs = text[:m.start()]
    if bs.endswith(" "):
        bs = bs[:-1]
    q = None
    if bs.endswith("``"):
        k = bs.rfind("``", 0, len(bs) - 2)
        q = bs[k + 2:len(bs) - 2].strip(" ") if k >= 0 else None
    elif bs.endswith("`"):
        k = bs.rfind("`", 0, len(bs) - 1)
        q = bs[k + 1:len(bs) - 1] if k >= 0 else None
    if q is None:
        ok(False, f"{m.group(0)} has no quotation immediately before it")
        continue
    L = lines_of(rel)
    target = " ".join(x.strip() for x in L[a - 1:b])
    ok(q in target, f"{m.group(0)} {'FULL' if q == target else 'substring'} :: {q[:80]}{'...' if len(q) > 80 else ''}")
res.append(f"INFO  {n} tags")

# numbers against the classification of the hits (third_classified.txt, to be placed unchanged)
cls = open(A + "/third_classified.txt", encoding="utf-8").read()
ok("  TurmiteLean/Highways/PlateauSeparation/EndStrip.lean: [206]" in cls.split("NAME")[0], "prose 'third-last' once, at EndStrip.lean:206")
ok("files 42, lines 129" in cls and "files 21, lines 50" in cls and "GUARDED (not displayed): []" in cls,
   "third_classified.txt: names 129 lines / 42 files; other 50 lines / 21 files; nothing guarded")
for phrase in ["129 lines of 42 files", "50 matching lines, in 21 files", "252 files", "29,200 bytes", "2,412 bytes", "3,795 declarations"]:
    ok(phrase in text, f"the text states: {phrase}")
names_block = cls.split("NAME")[1].split("OTHER")[0]
files = [l.split(":")[0].strip() for l in names_block.split("\n") if l.startswith("  ") and ": [" in l]
scripts = [f for f in files if f.startswith("scripts/")]
evid = [f for f in files if f.startswith("docs/m2_plateau_end_strip_evidence/")]
ok(len(files) == 42 and len(scripts) == 2 and len(evid) == 38 and "docs/m2_plateau_end_strip_report.md" in files
   and "TurmiteLean/Highways/PlateauSeparation/EndStrip.lean" in files,
   f"42 files = this report + EndStrip.lean + {len(scripts)} scripts + {len(evid)} evidence files")
# line references given without a quotation
E = lines_of("TurmiteLean/Highways/PlateauSeparation/EndStrip.lean")
ok(E[199].startswith("theorem third_last_odd_return_mem") and E[201].strip().endswith(":= by"), "EndStrip 200-202: the statement of third_last_odd_return_mem")
ok(E[207].startswith("theorem third_last_odd_return_isolated") and E[208].strip().endswith(":= by"), "EndStrip 208-209: the statement of third_last_odd_return_isolated")
I = lines_of("TurmiteLean/Highways/PlateauSeparation/Infinitude.lean")
ok("tour_H4_mono" in I[98] and "tour_H4_mono" in I[104], "Infinitude 99 and 105 use tour_H4_mono")
ok(I[90].startswith("theorem tour_H4_strict_increase") and I[106].strip() == "" and all("tour_H4_mono" not in I[k] for k in range(56, 90)),
   "lines 99 and 105 lie in the proof of tour_H4_strict_increase (declared at line 91)")
R = lines_of("docs/m2_plateau_end_strip_report.md")
ok("(e) `tour_H4_mono`" in R[103] and "(c) `third_last_odd_return_mem`" in R[103], "report line 104 holds items (c) and (e) of section 6")
ok("Tags:" in R[2], "report line 3 states the tag convention")
J = lines_of("docs/m2_plateau_first_contact_evidence/codex_review_RESULT.json")
ok(J[21].strip().startswith('"wording_findings"') and J[32].strip() == "],", "RESULT lines 22 to 33: the two wording findings")
jr = "\n".join(J)
for w in ["against the actual definitions", "matched", "without error", "error"]:
    ok(w not in jr, f"the record does not contain the words: {w!r}")
hits=open(A+"/third_hits_commit.txt",encoding="utf-8").read()
ok("TOTAL matching lines: 180 in 252 named files" in hits and 1 + 129 + 50 == 180, "all 180 matching lines are classified: 1 prose + 129 names + 50 other")
ok("Apart from this appended section, none of these files is edited." in text and "None of these files is edited." not in text, "M1 applied")
ok("The name `tour_H4_mono` was introduced by commit" in text, "W2 applied")
ok("All matching lines are listed by kind and by file in" in text, "W4 applied")
res.append(f"SUMMARY  {fails} failure(s)")
open(out_path, "w", encoding="utf-8").write("\n".join(res) + "\n")
print("\n".join(r for r in res if not r.startswith("PASS  [M2")))
