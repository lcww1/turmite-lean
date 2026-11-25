"""check_correction.py - checks a draft of the review-correction section, by script.

Reads (never writes) the unchanged report, the commission record in the repository, OPEN/commission_pr.txt,
OPEN/brief_pr.md, the draft and the manual check; prints its findings to stdout, which the caller redirects to a NEW
file under the scratch folder. It starts no process.
Run: python3 -I check_correction.py <draft> <manual-check>
"""
import hashlib
import re
import sys

OPEN = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pr_inputs_open"
REPORT = "/Users/liamwelsh/Claude/turmite-lean/docs/m2_growth_clock_integration_report.md"
RECORD = "/Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_reduction_instruction_verbatim.md"
COMMISSION = OPEN + "/commission_pr.txt"
BRIEF = OPEN + "/brief_pr.md"
EXP_SHA = "2332055623cb97806fa2887d6a681be21262f26c063651b5bc8df50be0266bf7"
EXP_BYTES = 47242
EXP_LINES = 287
COMMISSION_SHA = "b96ede29070e1886d2fde01af77a7470a849bcfc575c25adaee8250423200aeb"
HEAD = "d63245ca9a05aa0c9576e9ae7a532f96d553237b"  # displayed by my `git rev-parse HEAD` at 19:52:53 UTC
BRANCH = "lean/m2-plateau-reduction-2026-11-25"  # displayed by my `git rev-parse --abbrev-ref HEAD`
REPLACEMENT_A = "No implication in either direction is established by the reviewed results."
PHRASE_C = "every distinct odd collision pair"

fails = []


def check(ok, msg):
    print(("PASS  " if ok else "FAIL  ") + msg)
    if not ok:
        fails.append(msg)


def load(path):
    raw = open(path, "rb").read()
    text = raw.decode("utf-8")  # raises on invalid UTF-8
    if not text.endswith("\n"):
        raise SystemExit("no final line feed: " + path)
    return raw, text, text[:-1].split("\n")


draft_path, manual_path = sys.argv[1], sys.argv[2]
rep_raw, rep_text, rep = load(REPORT)
rec_raw, rec_text, rec = load(RECORD)
com_raw, com_text, com = load(COMMISSION)
bri_raw, bri_text, bri = load(BRIEF)
dr_raw, dr_text, dr = load(draft_path)
man_raw, man_text, man = load(manual_path)

heads = [(i + 1, ln) for i, ln in enumerate(rep) if ln.startswith("#")]
items = [(i + 1, ln) for i, ln in enumerate(rep) if 15 < i + 1 < 44 and re.match(r"^\d\. \*\*", ln)]


def section_of(n):
    cur = "(before any heading)"
    for hn, h in heads:
        if hn <= n:
            cur = "R%d %s" % (hn, h)
    return cur


def summary_item(n):
    cur = "-"
    if 15 <= n < 44:
        for hn, h in items:
            if hn <= n:
                cur = "R%d %s" % (hn, h[:45])
    return cur


print("== 1. sources")
sha = hashlib.sha256(rep_raw).hexdigest()
check(sha == EXP_SHA, "report sha256 = " + sha)
check(len(rep_raw) == EXP_BYTES, "report bytes = %d" % len(rep_raw))
check(len(rep) == EXP_LINES, "report lines = %d" % len(rep))
check(rep_raw.endswith(b"\n") and not rep_raw.endswith(b"\n\n"), "report ends with exactly one line feed")
check(hashlib.sha256(com_raw).hexdigest() == COMMISSION_SHA, "OPEN/commission_pr.txt sha256 = " + COMMISSION_SHA)
check(COMMISSION_SHA in rec[2], "the record's header (its line 3) states that sha256")
check(len(com) == 272 and len(rec) == 278 and "\n".join(rec[6:]) + "\n" == com_text,
      "record lines 7-278 are byte-identical to OPEN/commission_pr.txt (272 lines): [CM:n] = commission line n-6")

print("== 2. draft structure")
check(dr_raw.startswith(b"\n## "), "draft begins with one empty line and a level-2 heading")
check(dr[0] == "" and dr[1].startswith("## Review corrections"), "heading line: " + dr[1])
check(not dr_raw.endswith(b"\n\n"), "draft ends with exactly one line feed")
check(b"\r" not in dr_raw and b"\t" not in dr_raw, "no carriage return, no tab")
trailing = [i + 1 for i, ln in enumerate(dr) if ln != ln.rstrip()]
check(not trailing, "no trailing whitespace (lines with it: %s)" % trailing)
check(dr_text.count("‘") == 0 and dr_text.count("’") == 0, "no curly single quotation marks or apostrophes")
print("draft: %d lines, %d bytes, sha256 %s" % (len(dr), len(dr_raw), hashlib.sha256(dr_raw).hexdigest()))
combined = rep_raw + dr_raw
check(combined[:EXP_BYTES] == rep_raw and hashlib.sha256(combined[:EXP_BYTES]).hexdigest() == EXP_SHA,
      "simulated append (in memory): the first 47,242 bytes are the report, sha256 unchanged")
print("simulated append (in memory only, nothing written): %d bytes, %d lines, sha256 %s"
      % (len(combined), combined.count(b"\n"), hashlib.sha256(combined).hexdigest()))
print("report line 287 then the first appended lines: %r | %r | %r"
      % (rep[-1], dr[0], dr[1]))

print("== 3. numbers and names in the draft")
for s in ["47,242", EXP_SHA, HEAD, "`d63245ca`", BRANCH, "2026-11-25",
          "docs/m2_plateau_reduction_instruction_verbatim.md", "docs/m2_plateau_reduction_report.md"]:
    check(s in dr_text, "draft contains %r" % s)

print("== 4. quotations (curly quotation marks + tag; R = report line(s), CM = record line)")
QRX = re.compile(r"“([^“”]*)”")
TAG = re.compile(r"\s?\[(R|CM):(\d+)(?:–(\d+))?\]")
n_q = 0
for li, ln in enumerate(dr, start=1):
    if ln.count("“") != ln.count("”"):
        check(False, "D%d: unbalanced curly quotation marks" % li)
    for m in QRX.finditer(ln):
        n_q += 1
        q = m.group(1)
        t = TAG.match(ln, m.end())
        if not t:
            check(False, "D%d: untagged quotation “%s”" % (li, q))
            continue
        kind, a, b = t.group(1), int(t.group(2)), t.group(3)
        if kind == "R":
            if b is None:
                ok = 1 <= a <= len(rep) and q in rep[a - 1]
                label = "[R:%d]" % a
            else:
                b = int(b)
                parts = [rep[a - 1]] + [rep[x - 1].lstrip() for x in range(a + 1, b + 1)]
                joined = " ".join(parts)
                first_end = len(parts[0])
                last_start = len(joined) - len(parts[-1])
                ok = False
                pos = joined.find(q)
                while pos != -1:
                    if pos < first_end and pos + len(q) > last_start:
                        ok = True
                        break
                    pos = joined.find(q, pos + 1)
                label = "[R:%d–%d]" % (a, b)
            check(ok, "D%d: %s in %s; summary item %s | “%s”" % (li, label, section_of(a), summary_item(a), q))
            print("        occurrences of this text inside single report lines: %d"
                  % sum(x.count(q) for x in rep))
        else:
            ok = 7 <= a <= 278 and q in rec[a - 1] and q in com[a - 7]
            check(ok, "D%d: [CM:%d] = commission line %d | “%s”" % (li, a, a - 6, q))
print("quotations found: %d" % n_q)
check(("“" + REPLACEMENT_A + "” [CM:47]") in dr_text,
      "the commission's replacement sentence for (a) is in the draft verbatim, tagged [CM:47]")
check(PHRASE_C in dr_text, "the draft contains %r" % PHRASE_C)

print("== 5. sections of the tagged report lines")
tagged = set(int(x) for x in re.findall(r"\[R:(\d+)", dr_text))
tagged |= set(int(x) for x in re.findall(r"\[R:\d+–(\d+)\]", dr_text))
for n in sorted(tagged):
    print("  R%d: %s | summary item: %s" % (n, section_of(n), summary_item(n)))

print("== 6. line numbers named in the draft's prose")
for li, ln in enumerate(dr, start=1):
    for m in re.finditer(r"\bline (\d+)\b", ln):
        n = int(m.group(1))
        print("  D%d: 'line %d' -> R%d: %s" % (li, n, n, rep[n - 1][:160]))

print("== 7. words to review (stating as proved; Lean; establish; formalise)")
WRX = re.compile(r"prov(e|ed|es|ing|able)|proof|theorem|kernel|\bLean\b|establish|formalis", re.I)
for li, ln in enumerate(dr, start=1):
    for m in WRX.finditer(ln):
        a0, b0 = max(0, m.start() - 70), min(len(ln), m.end() + 50)
        print("  D%d: ...%s..." % (li, ln[a0:b0]))

print("== 8. report features the draft names (each must exist in the report)")
feats = ["[V4]", "`sharp_zero_area`", "theorem equal_visited_returns_index_pos",
         "i % 2 = 1 → j % 2 = 1 → TurmiteLean.Parity.BlankReturnDataEq i j → i = j",
         "*The bridge between the two problems*", "*The weakest missing dynamical statement (native form).*",
         "### Not checked (sections 3 and 4)", "3. Hence, for m ≥ 1", "3. **Weakest missing dynamical statement.**",
         "4. **Determination on R.**", "| 7 | Equal visited sets", "`Z n := zeroWork 1 n`",
         "(sum of `zeroGap` over ranks", "`T 0 = 0`", "`area w t` counts the cells occupied at times `0, …, t`",
         "*The one recommended next theorem: the plateau reduction*", "### 3.2 Route A", "### 3.5 The recommended",
         "## 4. Determination on R", "**B. Footprint clock**", "**C. Crossing clock"]
for s in feats:
    hits = [i + 1 for i, x in enumerate(rep) if s in x]
    check(bool(hits), "report contains %r at lines %s" % (s, hits))

print("== 9. commission lines quoted in the manual check ('C n: text' must equal commission line n exactly)")
nc = 0
for li, ln in enumerate(man, start=1):
    m = re.match(r"^C(\d+)(?: \(context\))?: (.*)$", ln)
    if m:
        nc += 1
        n, txt = int(m.group(1)), m.group(2)
        check(1 <= n <= len(com) and com[n - 1] == txt, "manual line %d: C%d equals commission line %d" % (li, n, n))
print("commission lines checked: %d" % nc)

print("== 10. brief excerpts quoted in the manual check (each must occur in the brief, lines joined by spaces)")
bjoined = " ".join(x.strip() for x in bri)
start = man_text.find("Brief, Phase 1 step 2")
mjoined = " ".join(x.strip() for x in man_text[start:].split("\n"))
nb = 0
for m in re.finditer(r'- "(.+?)" ->', mjoined):
    nb += 1
    check(m.group(1) in bjoined, "brief excerpt %d occurs in the brief: %.70s..." % (nb, m.group(1)))
print("brief excerpts checked: %d" % nb)

print("== 11. manual check, copied from " + manual_path)
print(man_text, end="")
print("== 12. numbered draft (D = draft line)")
for li, ln in enumerate(dr, start=1):
    print("D%02d | %s" % (li, ln))
print("== RESULT: " + ("ALL CHECKS PASS" if not fails else "%d CHECK(S) FAILED" % len(fails)))
for f in fails:
    print("  failed: " + f)
