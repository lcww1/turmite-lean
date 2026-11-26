# Check the drafted correction section (Phase 1, step 3). Reads named files only; writes one output file
# under A (refuses an existing one). Starts no process. Usage: check_append.py DRAFT OUT
import sys, os, re, hashlib

ROOT = "/Users/liamwelsh/Claude/turmite-lean"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes"
OPEN = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes_inputs_open"
REPORT_REL = "docs/m2_plateau_separation_audit_report.md"
RECORD_REL = "docs/m2_plateau_end_strip_instruction_verbatim.md"
J_PATH = os.path.join(OPEN, "codex_review_RESULT.json")
COMMISSION = os.path.join(OPEN, "commission_pes.txt")
REPORT_SHA = "8c759a394ef3e13fb75bc6c06b81de489d5cb76cf68f4dc006c1edc391f89906"
J_SHA = "3831ce2fe423d37d634949b8ae200c29252d821859bcdfcc8340ab33a848db9f"
COMM_SHA = "b6e14fa858a43cdd58d6675e1fecaa87fca1993f2a04e2cd977a4a01079a5ed9"
CLOSED = ["BlankReplayCandidates.lean", "BlankReplayCorrespondence.lean", "BlankReplayCoverage.lean",
          "BlankReplayObservation.lean", "BlankReplayState.lean", "ReplayTraversal.lean"]

draft_path, out_path = sys.argv[1], sys.argv[2]
out = []
fails = []

def ok(cond, msg):
    out.append(("PASS  " if cond else "FAIL  ") + msg)
    if not cond:
        fails.append(msg)

def rb(path):
    with open(path, "rb") as f:
        return f.read()

def lines_of(data):
    t = data.decode("utf-8")
    ls = t.split("\n")
    if ls and ls[-1] == "":
        ls = ls[:-1]
    return ls

cache = {}
def repo_lines(rel):
    if any(c in rel for c in CLOSED) or "Replay" in rel or rel.startswith("/") or ".." in rel:
        raise SystemExit("refused path in tag: %r" % rel)
    if rel not in cache:
        cache[rel] = lines_of(rb(os.path.join(ROOT, rel)))
    return cache[rel]

# ---- 1. inputs
rep = rb(os.path.join(ROOT, REPORT_REL))
ok(len(rep) == 34059, "report size %d == 34059" % len(rep))
ok(hashlib.sha256(rep).hexdigest() == REPORT_SHA, "report sha256 %s" % hashlib.sha256(rep).hexdigest())
ok(rep.endswith(b"\n") and not rep.endswith(b"\n\n"), "report ends with exactly one LF")
ok(len(lines_of(rep)) == 148, "report has %d lines" % len(lines_of(rep)))
jb = rb(J_PATH)
ok(len(jb) == 2924, "byte copy size %d == 2924" % len(jb))
ok(hashlib.sha256(jb).hexdigest() == J_SHA, "byte copy sha256 %s" % hashlib.sha256(jb).hexdigest())
jl = lines_of(jb)
ok(REPORT_SHA in jl[22], "J line 23 carries the report's sha256: %s" % jl[22].strip())
ok("fa03343ad3e7857ca905dfbb0b0a23345d064240" in jl[1], "J line 2 carries the commit: %s" % jl[1].strip())
comm = rb(COMMISSION)
ok(hashlib.sha256(comm).hexdigest() == COMM_SHA, "commission copy sha256 %s" % hashlib.sha256(comm).hexdigest())
rec = rb(os.path.join(ROOT, RECORD_REL))
rec_lines = rec.decode("utf-8").split("\n")
tail = ("\n".join(rec_lines[6:306]) + "\n").encode("utf-8")
ok(tail == comm, "record lines 7-306 (+LF) are byte-identical to the commission copy (%d bytes)" % len(tail))
ok(rec_lines[4] == "---" and rec_lines[5] == "", "record line 5 is the rule, line 6 empty")
ok(len(rec_lines) == 307 and rec_lines[306] == "", "record has 306 lines and ends with LF")

# ---- 2. draft structure
d = rb(draft_path)
dt = d.decode("utf-8")
ok(d.startswith(b"\n## Review corrections appended on 2026-11-26 (M2 plateau end-strip milestone)\n"),
   "draft starts with one empty line and the heading")
ok(d.endswith(b"\n") and not d.endswith(b"\n\n"), "draft ends with exactly one LF")
ok(b"\r" not in d and b"\t" not in d, "draft has no CR and no TAB")
ok(all(not l.endswith(" ") for l in dt.split("\n")), "draft has no trailing spaces")
out.append("INFO  draft %s: %d bytes, %d LF, sha256 %s" % (draft_path, len(d), d.count(b"\n"),
           hashlib.sha256(d).hexdigest()))

# ---- 3. tagged quotations
TAG = r"\[(M2:[^\]\s]+:\d+|J:\d+)\]"
pat = re.compile(r"(?:“([^”]*)”|`([^`]*)`) ?" + TAG)
n_q = 0
for m in pat.finditer(dt):
    q = m.group(1) if m.group(1) is not None else m.group(2)
    kind = "curly" if m.group(1) is not None else "backtick"
    tag = m.group(3)
    if tag.startswith("J:"):
        n = int(tag[2:])
        src_lines, src = jl, "J"
    else:
        rel, n = tag[3:].rsplit(":", 1)
        n = int(n)
        src_lines, src = repo_lines(rel), rel
    line = src_lines[n - 1] if 0 < n <= len(src_lines) else None
    n_q += 1
    ok(line is not None and q in line, "quote %d (%s) at %s:%d: %s" % (n_q, kind, src, n, q[:90]))
out.append("INFO  tagged quotations checked: %d" % n_q)
# every tag must be immediately preceded by a quotation
bare = []
for m in re.finditer(TAG, dt):
    pre = dt[:m.start()].rstrip(" ")
    if not (pre.endswith("”") or pre.endswith("`")):
        bare.append(m.group(0))
ok(not bare, "no tag without an immediately preceding quotation %s" % bare)
# curly quotations without a tag
untagged = []
for m in re.finditer(r"“([^”]*)”", dt):
    after = dt[m.end():m.end() + 2]
    if not re.match(r" ?\[", dt[m.end():m.end() + 3]):
        untagged.append(m.group(1))
ok(not untagged, "no curly quotation without a tag %s" % untagged)
ok(dt.count("“") == dt.count("”"), "curly quotation marks balanced (%d)" % dt.count("“"))
ok(dt.count("`") % 2 == 0, "backticks balanced (%d)" % dt.count("`"))

# ---- 4. the search lists in the draft equal the scripts' lists; counts from the outputs
PAT_A = ["observ", "no field", "every field", "i + 3", "\u03a0_i", "parity domain", "witness",
         "never", "sequential", "agreement", "agree"]
PAT_B = ["no argument", "argument", "supply", "cannot", "can not", "can't", "impossib", "negation",
         "by construction", "discharg", "handle", "certified", "reachab", "separat", "no reviewed"]
PAT_E = ["no field at i observes", "no field observes", "none at j does", "observes c",
         "outside every field", "no argument from the data", "can supply it",
         "negation of record equality", "no argument"]
para_rep = dt.split("**Where the report makes or depends on the two claims.**")[1].split("\n")[0]
seg_a = para_rep.split("for (a) ")[1].split(", for (b) ")[0]
seg_b = para_rep.split(", for (b) ")[1].split("; 35 lines")[0]
toks_a = re.findall(r"`([^`]*)`", seg_a)
toks_b = re.findall(r"`([^`]*)`", seg_b)
ok(toks_a == PAT_A, "draft's (a) search list equals search_rep.py's PAT_A (%d)" % len(toks_a))
ok(toks_b == PAT_B, "draft's (b) search list equals search_rep.py's PAT_B (%d)" % len(toks_b))
hits = open(os.path.join(A, "search_rep_hits.txt"), encoding="utf-8").read()
ok("lines with at least one hit: 35\n" in hits and "; 35 lines with at least one hit" in para_rep,
   "the count 35 is the search output's")
para_ev = dt.split("**The same sentences in the earlier evidence.**")[1].split("\n")[0]
seg_e = para_ev.split("for the two sentences and for ")[1].split("; paths below")[0]
toks_e = re.findall(r"`([^`]*)`", seg_e)
ok(toks_e == PAT_E, "draft's evidence search list equals search_evidence.py's fragments (%d)" % len(toks_e))
names = [l.strip() for l in open(os.path.join(A, "evidence_files.txt"), encoding="utf-8") if l.strip()]
ok(len(names) == 63 and "the 63 tracked files" in para_ev, "the count 63 is the file list's")
# the evidence lines named without quotation
S69 = "For k \u2265 i + 3 no field at i observes c, and by the shadow none at j does."
S89 = "Its conclusion is the negation of record equality, so no argument from the data can supply it."
E = "docs/m2_plateau_separation_audit_evidence/"
for rel, n, s in [("report_draft_v1.md", 69, S69), ("report_draft_v1.md", 89, S89),
                  ("process/first_versions/report_candidate.md", 69, S69),
                  ("process/first_versions/report_candidate.md", 89, S89),
                  ("process/changes_first_to_second.txt", 57, S89),
                  ("process/changes_first_to_second.txt", 58, S89),
                  ("blind_pass_first_version.md", 55, "For k \u2265 i + 3 no field at i observes c")]:
    ok(s in repo_lines(E + rel)[n - 1], "evidence %s:%d contains %r" % (rel, n, s[:50]))
ok(repo_lines(REPORT_REL)[68].endswith(S69), "report line 69 ends with the sentence of (a)")
ok(S89 in repo_lines(REPORT_REL)[88], "report line 89 contains the sentence of (b)")

# ---- 5. report lines the draft cites by number (for the reader of this check)
out.append("INFO  report lines cited by number, first 110 characters of each:")
for n in [11, 12, 38, 39, 40, 44, 48, 49, 50, 56, 58, 60, 62, 63, 64, 65, 66, 67, 69, 79, 87, 89, 138, 148]:
    out.append("      %3d: %s" % (n, repo_lines(REPORT_REL)[n - 1][:110]))

# ---- 6. commission section 2 (record lines 52-86) against the draft: required elements
R = repo_lines(RECORD_REL)
checklist = [
    (56, "line 69 sentence quoted, does not follow from k >= i+3 alone",
         [S69, "does not follow from the inequality k \u2265 i + 3 alone"]),
    (56, "membership in Pi_i not excluded", ["It has not thereby excluded membership in \u03a0_i."]),
    (58, "qualified by assumed record equality", ["under the assumed equality of the records"]),
    (58, "and by the derived avoidance of the effective parity domain",
         ["the avoidance of the effective parity domain that the classification derives"]),
    (58, "observation table sequential; F1 and later use preceding agreement",
         ["is sequential", "presuppose in addition that F0 agrees", "presuppose that F0 and F1 agree",
          "statements about F1 and later fields use agreement of the preceding fields where required."]),
    (61, "kind 1: sufficient condition locating an observable witness",
         ["(1) A sufficient condition locating an observable witness"]),
    (62, "kind 2: necessary restriction under assumed equal records",
         ["(2) A necessary restriction derived under assumed equal records"]),
    (63, "kind 3: claim that a witness cannot be observable",
         ["(3) A claim that a witness cannot be observable"]),
    (65, "k >= i+3 alone does not prove the last",
         ["the inequality k \u2265 i + 3 alone does not prove one"]),
    (71, "line 89 sentence withdrawn", [S89 + "\u201d [M2:docs/m2_plateau_separation_audit_report.md:89] is withdrawn"]),
    (75, "replacement verbatim",
         ["No reviewed argument derives this conclusion from the available dynamical hypotheses."]),
    (77, "two clarifications",
         ["Equivalence to the desired record inequality does not establish impossibility of a future proof. "
          "Static certified alternatives do not settle actual-history reachability."]),
    (79, "neither correction affects the paper proof of Theorem E",
         ["Neither correction affects the paper proof of Theorem E."]),
    (81, "Codex review in the commission's words",
         ["re-derived the paper argument, including the infinitude sketch, against the repository; checked "
          "preservation and 112 tagged quotations; and ran no compiler, verifier, nanoda or trajectory execution."]),
    (86, "reading distinguished from reproducing",
         ["Reading the record is not reproducing its checks", "neither Claude party reproduced"]),
]
for ln, what, needles in checklist:
    ok(1 <= ln <= len(R) and R[ln - 1].strip() != "", "commission record line %d is non-empty" % ln)
    for nd in needles:
        ok(nd in dt, "commission line %d (%s): draft contains %r" % (ln, what, nd[:70]))
out.append("INFO  commission record lines 52-86 (section 2), for the line-by-line reading:")
for ln in range(52, 87):
    out.append("      %3d: %s" % (ln, R[ln - 1][:150]))

# ---- 7. other content checks
ok("not amended" in dt and "unchanged byte for byte" in dt and "34,059 bytes" in dt and REPORT_SHA in dt,
   "draft states the unchanged prefix, its size and hash, and no amend")
ok("docs/m2_plateau_end_strip_evidence/codex_review_RESULT.json" in dt, "draft names the byte copy's place")
ok("docs/m2_plateau_end_strip_report.md" in dt, "draft names the milestone's report")
ok("Neither Claude party took part in the review." in dt, "draft states that neither Claude party took part")
for w in ["kernel-checked by", "is proved in Lean", "are proved in Lean", "was proved in Lean"]:
    ok(w not in dt, "draft does not contain %r" % w)

# ---- 8. simulated append (in memory only; nothing is written to the repository)
new = rep + d
ok(hashlib.sha256(new[:34059]).hexdigest() == REPORT_SHA, "simulated append: first 34,059 bytes keep the sha256")
out.append("INFO  simulated appended file: %d bytes, %d lines, sha256 %s" % (len(new), new.count(b"\n"),
           hashlib.sha256(new).hexdigest()))

out.append("")
out.append("RESULT: %d failure(s)" % len(fails))
with open(out_path, "x", encoding="utf-8") as g:
    g.write("\n".join(out) + "\n")
print("\n".join(out))
