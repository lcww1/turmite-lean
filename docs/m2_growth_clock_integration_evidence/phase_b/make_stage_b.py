"""make_stage_b.py -- Phase B step B1.3: build A/ev_stage_b/, laid out by path relative to the evidence directory.
 1. A byte-for-byte copy of the orchestrating session's additions F/add/ (88 files), verified against F/ADD_SHA256SUMS,
    with exactly the listed set of files.
 2. The subagent's own additions (ADDITIONS below); the fixed ones are verified against their expected SHA-256.
 3. Checks over the whole stage: regular files only (no symbolic link), mode 0644 (no executable bit), no name ending
    in .lean .olean .ilean or .ndjson, no .DS_Store, and no path that already exists in the evidence directory.
The stage must not exist before the run. Writes A/ev_stage_b/ and A/ev_stage_b_list.tsv (SHA-256, bytes, path).
Usage: python3 -I make_stage_b.py"""
import hashlib, os, shutil, stat

SP = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad"
A = SP + "/gci"
F = SP + "/gci_final"
REPO = "/Users/liamwelsh/Claude/turmite-lean"
EV = REPO + "/docs/m2_growth_clock_integration_evidence"
STAGE = A + "/ev_stage_b"

ADDITIONS = [  # (path in the evidence directory, source, expected SHA-256 or None)
    ("paper_audit/paper_audit_pass1_blind.md", A + "/paper_audit_blind.md",
     "d031870be12143759ef517a1dc77d682b0d1b510ba73adff6a56539cff5f62a8"),
    ("paper_audit/paper_audit_pass2_text.md", A + "/paper_audit_final.md",
     "4068f37960247a32ecd1d8c4b8067deb208b8f7bd2acc514d5cf8bdbcf768ecd"),
    ("paper_audit/reconciliation_note.md", A + "/reconciliation_note.md",
     "850a0beb7ba916614e72369437e4ca9a7de2cf0fb3bafafb9dfc355083d8da25"),
    ("paper_audit/cite_check.py", A + "/scripts/cite_check.py",
     "4f2d343ab7f30f420226c17579547724d19360d4a362a164d45cf898a5c47749"),
    ("paper_audit/cite_check_out_pass1.txt", A + "/cite_check_out.txt", None),
    ("paper_audit/cite_check_out_pass2.txt", A + "/cite_check_final_out.txt", None),
    ("paper_audit/cite_check_out_reconciliation_note.txt", A + "/cite_check_reconciliation_out.txt", None),
    ("paper_audit/cite_check_out_report.txt", A + "/cite_check_report_out.txt", None),
    ("paper_audit/negative_controls/pass1_before_fix_out.txt", A + "/cite_check_control/out.txt", None),
    ("paper_audit/negative_controls/pass1_out.txt", A + "/cite_check_control/out_final_script.txt", None),
    ("paper_audit/negative_controls/pass2_out.txt", A + "/cite_check_control/out_final_text.txt", None),
    ("paper_audit/negative_controls/report_out.txt", A + "/cite_check_control/out_report.txt", None),
    ("process/subagent_clock.txt", A + "/clock.txt", None),
    ("phase_b/make_failures_b.py", A + "/scripts/make_failures_b.py", None),
    ("phase_b/patch_docs.py", A + "/scripts/patch_docs.py", None),
    ("phase_b/patch_docs_diff.txt", A + "/b1_patch_docs_diff.txt", None),
    ("phase_b/make_stage_b.py", A + "/scripts/make_stage_b.py", None),
    ("phase_b/make_inventory.py", A + "/scripts/make_inventory.py", None),
    ("phase_b/b1_checks.py", A + "/scripts/b1_checks.py", None),
    ("phase_b/brief_note.txt", A + "/phase_b_brief_note.txt", None),
]

def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()

assert not os.path.lexists(STAGE), "stage exists"
listed = {}
for line in open(F + "/ADD_SHA256SUMS", encoding="utf-8"):
    line = line.rstrip("\n")
    if not line:
        continue
    h, rel = line.split("  ", 1)
    assert rel not in listed
    listed[rel] = h
assert len(listed) == 88, len(listed)
on_disk = set()
for root, dirs, names in os.walk(F + "/add"):
    for d in dirs:
        assert not os.path.islink(os.path.join(root, d))
    for n in names:
        p = os.path.join(root, n)
        assert stat.S_ISREG(os.lstat(p).st_mode), p
        on_disk.add(os.path.relpath(p, F + "/add"))
assert on_disk == set(listed), (sorted(on_disk - set(listed)), sorted(set(listed) - on_disk))

plan = [(rel, F + "/add/" + rel, h) for rel, h in sorted(listed.items())] + ADDITIONS
rels = [r for r, _, _ in plan]
assert len(rels) == len(set(rels)), "duplicate destination"
for rel, src, h in plan:
    assert not os.path.lexists(EV + "/" + rel), "collides with an existing evidence path: " + rel
    assert not rel.endswith((".lean", ".olean", ".ilean", ".ndjson")) and os.path.basename(rel) != ".DS_Store", rel
    assert stat.S_ISREG(os.lstat(src).st_mode), src
    if h is not None:
        assert sha(src) == h, "hash mismatch at the source: " + src

os.makedirs(STAGE)
rows = []
for rel, src, h in plan:
    dst = STAGE + "/" + rel
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    shutil.copyfile(src, dst)
    os.chmod(dst, 0o644)
    d = sha(dst)
    assert d == sha(src), "copy differs: " + rel
    if h is not None:
        assert d == h, rel
    rows.append((rel, d, os.path.getsize(dst)))

staged = set()
for root, dirs, names in os.walk(STAGE):
    for n in names:
        p = os.path.join(root, n)
        st = os.lstat(p)
        assert stat.S_ISREG(st.st_mode) and not (st.st_mode & 0o111), p
        staged.add(os.path.relpath(p, STAGE))
assert staged == set(rels), "staged set differs from the plan"
with open(A + "/ev_stage_b_list.tsv", "w", encoding="utf-8") as f:
    for rel, d, size in sorted(rows):
        f.write("%s\t%d\t%s\n" % (d, size, rel))
print("staged: %d files (%d of the session, %d of the subagent), %d bytes; all checks passed"
      % (len(rows), len(listed), len(ADDITIONS), sum(r[2] for r in rows)))
