# Phase 2 step 0b: check that the re-pinned v4 is v3 with exactly my three proposed replacements (W1-W3 of
# step0_findings_v2.txt, written out here word for word), each old text occurring once in v3; also parse the session's
# edits_append_2.txt and compare its blocks with mine. Reads named files; writes one new file under A. No process.
import hashlib
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes"
IN2 = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes_inputs_phase2"
IN2B = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes_inputs_phase2b"
R67 = "[M2:docs/m2_plateau_separation_audit_report.md:67]"
MINE = [
    ("but π observes it “if c ∈ Π_i” " + R67 + ", and the inequality does not exclude that membership.",
     "but π observes it “if c ∈ Π_i” " + R67 + ", and no reviewed argument derives c ∉ Π_i from the inequality alone."),
    ("and whose equivalence of the two forms of the implication is the one that (b) keeps;",
     "and whose chain of implications through the inequality of the records, which makes the two forms of the "
     "implication equivalent, also gives the equivalence that (b) keeps;"),
    ("such a bound is an inequality between return times,",
     "such a bound is an upper bound on durations between returns,"),
]
v3 = open(IN2 + "/append_section_v3.md", "rb").read()
v4 = open(IN2B + "/append_section_v4.md", "rb").read()
ed = open(IN2B + "/edits_append_2.txt", "rb").read().decode("utf-8")
out = []
out.append("v3 sha256 %s (%d bytes)" % (hashlib.sha256(v3).hexdigest(), len(v3)))
out.append("v4 sha256 %s (%d bytes, %d LF, starts with LF: %s, ends with LF: %s)" % (
    hashlib.sha256(v4).hexdigest(), len(v4), v4.count(b"\n"), v4.startswith(b"\n"), v4.endswith(b"\n")))
ok_all = hashlib.sha256(v3).hexdigest() == "c53019123b710204e9f75ce01e0ef3374e2f4e7d69ee1abbf5ffc667a554b7ed"
out.append("v3 is the earlier pinned text: %s" % ok_all)
t = v3.decode("utf-8")
for n, (old, new) in enumerate(MINE, start=1):
    c = t.count(old)
    out.append("W%d: old text occurs %d time(s) in v3" % (n, c))
    ok_all = ok_all and c == 1
    t = t.replace(old, new)
res = t.encode("utf-8")
eq = res == v4
ok_all = ok_all and eq
out.append("v3 + my three replacements == v4 byte for byte: %s" % eq)
# the session's blocks (same format as edits_append_1.txt)
blocks = []
rest = ed
while rest.strip():
    if not rest.startswith("<<<OLD\n"):
        out.append("edits_append_2.txt: unexpected format at %r" % rest[:60])
        ok_all = False
        break
    rest = rest[len("<<<OLD\n"):]
    old, rest = rest.split("\n===\n", 1)
    new, rest = rest.split("\n>>>END\n", 1)
    blocks.append((old, new))
out.append("edits_append_2.txt blocks: %d" % len(blocks))
for n, (old, new) in enumerate(blocks, start=1):
    inside = any((old in mo and new in mn and mo.replace(old, new) == mn) or (mo in old and mn in new and old.replace(mo, mn) == new) for mo, mn in MINE)
    out.append("  block %d: old %d chars, new %d chars; consistent with one of my replacements: %s" % (
        n, len(old), len(new), inside))
    out.append("    old: %r" % old[:160])
    out.append("    new: %r" % new[:200])
out.append("RESULT: %s" % ("PASS" if ok_all else "FAIL"))
with open(A + "/step0b_diff_out.txt", "x", encoding="utf-8") as g:
    g.write("\n".join(out) + "\n")
print("\n".join(out))
