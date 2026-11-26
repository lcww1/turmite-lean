# Make append_body_v2.md from append_body_v1.md by exact, once-only wording replacements (listed below).
# Reads one file, writes one new file (refuses an existing one). Starts no process.
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes"
R = "[M2:docs/m2_plateau_separation_audit_report.md:"
REPL = [
    ("and the entries of the other rows except π are “never” " + R + "60]",
     "and the remaining rows other than π have the entries “never” " + R + "60]"),
    ("The conclusion holds with two qualifications:",
     "Its conclusion stands only with two qualifications:"),
    ("(with the table's hypotheses, `BlankReturnDataEq i j`; A.2)",
     "(with the table's hypotheses, this is `BlankReturnDataEq i j`; A.2)"),
    ("which A.5 (O2) obtains, when F0 agrees,",
     "which A.5, O2, obtains, when F0 agrees,"),
    ("the zero sets of the classification (rows 14–16)",
     "the classification and its zero sets (rows 14–16)"),
    ("the collisions that section 5 leaves possible (“What remains possible” " + R + "87])",
     "the description of the collisions that remain possible (section 5, “What remains possible” " + R + "87])"),
    ("its existence decides in neither direction whether the actual history reaches it as a later odd stage with the "
     "same visited set, the reachability that section 4 names as the obstruction;",
     "its existence does not settle, in either direction, whether the actual history reaches it as a later odd stage "
     "with the same visited set — the reachability that section 4 names as the obstruction;"),
]
src = open(A + "/append_body_v1.md", encoding="utf-8").read()
for old, new in REPL:
    c = src.count(old)
    if c != 1:
        raise SystemExit("replacement source found %d times: %r" % (c, old[:60]))
    src = src.replace(old, new)
with open(A + "/append_body_v2.md", "x", encoding="utf-8") as g:
    g.write(src)
print("append_body_v2.md written with %d replacements" % len(REPL))
