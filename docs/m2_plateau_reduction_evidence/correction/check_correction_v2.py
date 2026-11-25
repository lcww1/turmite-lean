"""check_correction_v2.py - checks the review-correction section by script; version 2 of check_correction.py (kept).

Change from version 1: the section is now appended, so the report on disk is longer than the committed report. This
version takes the committed report from the FIRST 47,242 bytes of the file on disk (checking their sha256), checks all
[R:n] quotations against that prefix, and checks that the file on disk is exactly that prefix followed by the
section given as the first argument. Everything else is as in version 1.
Reads (never writes) the report, the commission record, OPEN/commission_pr.txt, OPEN/brief_pr.md, the section and
the manual check; prints to stdout. It starts no process.
Run: python3 -I check_correction_v2.py <section> <manual-check>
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
HEAD = "d63245ca9a05aa0c9576e9ae7a532f96d553237b"
BRANCH = "lean/m2-plateau-reduction-2026-11-25"
REPLACEMENT_A = "No implication in either direction is established by the reviewed results."
PHRASE_C = "every distinct odd collision pair"

fails = []


def check(ok, msg):
    print(("PASS  " if ok else "FAIL  ") + msg)
    if not ok:
        fails.append(msg)


def split(raw, path):
    text = raw.decode("utf-8")
    if not text.endswith("\n"):
        raise SystemExit("no final line feed: " + path)
    return text, text[:-1].split("\n")


def load(path):
    raw = open(path, "rb").read()
    text, lines = split(raw, path)
    return raw, text, lines


draft_path, manual_path = sys.argv[1], sys.argv[2]
full_raw = open(REPORT, "rb").read()
rep_raw = full_raw[:EXP_BYTES]
rep_text, rep = split(rep_raw, REPORT + " (first 47,242 bytes)")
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
check(sha == EXP_SHA, "first 47,242 bytes of the report on disk: sha256 = " + sha)
check(len(rep) == EXP_LINES, "those bytes hold %d lines" % len(rep))
check(full_raw == rep_raw + dr_raw,
      "the report on disk (%d bytes, sha256 %s) is exactly the committed prefix followed by the section given"
      % (len(full_raw), hashlib.sha256(full_raw).hexdigest()))
check(hashlib.sha256(com_raw).hexdigest() == COMMISSION_SHA, "OPEN/commission_pr.txt sha256 = " + COMMISSION_SHA)
check(COMMISSION_SHA in rec[2], "the record's header (its line 3) states that sha256")
check(len(com) == 272 and len(rec) == 278 and "\n".join(rec[6:]) + "\n" == com_text,
      "record lines 7-278 are byte-identical to OPEN/commission_pr.txt (272 lines): [CM:n] = commission line n-6")

print("== 2. section structure")
check(dr_raw.startswith(b"\n## "), "section begins with one empty line and a level-2 heading")
check(dr[0] == "" and dr[1].startswith("## Review corrections"), "heading line: " + dr[1])
check(not dr_raw.endswith(b"\n\n"), "section ends with exactly one line feed")
check(b"\r" not in dr_raw and b"\t" not in dr_raw, "no carriage return, no tab")
trailing = [i + 1 for i, ln in enumerate(dr) if ln != ln.rstrip()]
check(not trailing, "no trailing whitespace (lines with it: %s)" % trailing)
check(dr_text.count("‘") == 0 and dr_text.count("’") == 0, "no curly single quotation marks or apostrophes")
print("section: %d lines, %d bytes, sha256 %s" % (len(dr), len(dr_raw), hashlib.sha256(dr_raw).hexdigest()))

print("== 3. numbers and names in the section")
for s in ["47,242", EXP_SHA, HEAD, "`d63245ca`", BRANCH, "2026-11-25",
          "docs/m2_plateau_reduction_instruction_verbatim.md", "docs/m2_plateau_reduction_report.md"]:
    check(s in dr_text, "section contains %r" % s)

print("== 4. quotations (curly quotation marks + tag; R = committed report line(s), CM = record line)")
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
        else:
            ok = 7 <= a <= 278 and q in rec[a - 1] and q in com[a - 7]
            check(ok, "D%d: [CM:%d] = commission line %d | “%s”" % (li, a, a - 6, q))
print("quotations found: %d" % n_q)
check(("“" + REPLACEMENT_A + "” [CM:47]") in dr_text,
      "the commission's replacement sentence for (a) is in the section verbatim, tagged [CM:47]")
check(PHRASE_C in dr_text, "the section contains %r" % PHRASE_C)

print("== 5. line numbers named in the section's prose")
for li, ln in enumerate(dr, start=1):
    for m in re.finditer(r"\bline (\d+)\b", ln):
        n = int(m.group(1))
        print("  D%d: 'line %d' -> R%d: %s" % (li, n, n, rep[n - 1][:160]))

print("== 6. commission lines quoted in the manual check ('C n: text' must equal commission line n exactly)")
nc = 0
for li, ln in enumerate(man, start=1):
    m = re.match(r"^C(\d+)(?: \(context\))?: (.*)$", ln)
    if m:
        nc += 1
        n, txt = int(m.group(1)), m.group(2)
        check(1 <= n <= len(com) and com[n - 1] == txt, "manual line %d: C%d equals commission line %d" % (li, n, n))
print("commission lines checked: %d" % nc)

print("== 7. brief excerpts quoted in the manual check (each must occur in the brief, lines joined by spaces)")
bjoined = " ".join(x.strip() for x in bri)
start = man_text.find("Brief, Phase 1 step 2")
mjoined = " ".join(x.strip() for x in man_text[start:].split("\n"))
nb = 0
for m in re.finditer(r'- "(.+?)" ->', mjoined):
    nb += 1
    check(m.group(1) in bjoined, "brief excerpt %d occurs in the brief: %.70s..." % (nb, m.group(1)))
print("brief excerpts checked: %d" % nb)

print("== 8. section quotations in the manual check (each 'reads: \"…\"' must occur in the section)")
whole = " ".join(x.strip() for x in man_text.split("\n"))
ns = 0
for m in re.finditer(r'reads:? "([^"]+)"', whole):
    ns += 1
    check(m.group(1) in dr_text, "section excerpt %d occurs in the section: %.70s..." % (ns, m.group(1)))
print("section excerpts checked: %d" % ns)

print("== 9. manual check, copied from " + manual_path)
print(man_text, end="")
print("== 10. numbered section (D = section line)")
for li, ln in enumerate(dr, start=1):
    print("D%02d | %s" % (li, ln))
print("== RESULT: " + ("ALL CHECKS PASS" if not fails else "%d CHECK(S) FAILED" % len(fails)))
for f in fails:
    print("  failed: " + f)
