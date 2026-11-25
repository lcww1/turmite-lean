"""make_staging.py -- Phase A2 step 6: assemble, in A/ev_stage/, the files that are added to the evidence directory
after the verifier PASS (the copy into the repository is one separate `cp`). Every file is written by reading bytes
and writing bytes (so: byte-for-byte copies, mode 0644, no symbolic link, no executable bit); `build_outputs.txt`
joins the nine Phase A build logs, each under a heading; an inert copy of a Lean file is named `<name>.lean.txt`.
The orchestrating session's 31 files are copied from OE and checked against its list
(gci_orch_evidence_STAGED_SHA256SUMS_v2). Refuses to write into an existing stage. Prints one line per file.
Usage: python3 -I make_staging.py"""
import hashlib, os, sys

SP = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad"
A = SP + "/gci"
OE = SP + "/gci_orch_evidence"
SUMS = SP + "/gci_orch_evidence_STAGED_SHA256SUMS_v2"
STAGE = A + "/ev_stage"
assert not os.path.lexists(STAGE), "stage exists already"
os.makedirs(STAGE)
rows = []
def put(rel, data):
    p = os.path.join(STAGE, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    assert not os.path.lexists(p), rel
    fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    with os.fdopen(fd, "wb") as f:
        f.write(data)
    rows.append((rel, len(data), hashlib.sha256(data).hexdigest()))
def copy(src, rel):
    put(rel, open(src, "rb").read())

# top level: runs, verifier edits, rehearsals, inclusion check, highways tooling, declaration map
copy(A + "/verify_parity_output.txt", "verify_parity_output.txt")
copy(A + "/verify_parity_output_run1_failed.txt", "verify_parity_output_run1_failed.txt")
copy(A + "/scripts/edit_verifier.py", "edit_verifier.py")
copy(A + "/edit_verifier_output.txt", "edit_verifier_output.txt")
copy(A + "/scripts/edit_verifier_2.py", "edit_verifier_2.py")
copy(A + "/edit_verifier_2_output.txt", "edit_verifier_2_output.txt")
copy(A + "/verify_parity_sh_diff.txt", "verify_parity_sh_diff.txt")
copy(A + "/scripts/rehearse.py", "rehearse.py")
copy(A + "/refusal_rehearsal_log_run1.txt", "refusal_rehearsal_log_run1.txt")
copy(A + "/scripts/rehearse_2.py", "rehearse_2.py")
copy(A + "/refusal_rehearsal_log.txt", "refusal_rehearsal_log.txt")
copy(A + "/scripts/inclusion_check.py", "inclusion_check.py")
copy(A + "/inclusion_check_output.txt", "inclusion_check_output.txt")
copy(A + "/scripts/inclusion_check_run1.py", "inclusion_check_run1.py")
copy(A + "/inclusion_check_output_run1.txt", "inclusion_check_output_run1.txt")
copy(A + "/scripts/make_highways_scripts.py", "make_highways_scripts.py")
copy(A + "/make_highways_scripts_output.txt", "make_highways_scripts_output.txt")
copy(A + "/scripts/check_highways_scripts.py", "check_highways_scripts.py")
copy(A + "/highways_scripts_check.txt", "highways_scripts_check.txt")
copy(A + "/decl_map.tsv", "declaration_map.tsv")
# phase_a/
for name in ("verbatim_check.txt", "targets_out.txt", "collision_check.txt", "kept_decide_rfl.txt", "deps_closure.txt",
             "per_target.tsv", "analysis.txt", "targets_names.tsv", "build_plan.tsv", "source_blocks.tsv",
             "deps_edges.tsv", "lib_hashes.tsv", "lib_imports.tsv", "lib_decls.tsv", "lib_names.txt",
             "probe_instances_out.txt"):
    copy(A + "/" + name, "phase_a/" + name)
copy(A + "/targets.lean", "phase_a/targets.lean.txt")
copy(A + "/probe_instances.lean", "phase_a/probe_instances.lean.txt")
joined = b""
for m in ("WordWalker", "FourLeftFourRight", "GrowthClock", "AreaClock", "ZeroTours", "TourStarts", "Clock",
          "EdgeClock", "VisitedBridge"):
    joined += ("==== build_%s.txt (nice -n 19 lake build TurmiteLean.Highways.%s)\n" % (m, m)).encode("utf-8")
    joined += open(A + "/build_%s.txt" % m, "rb").read()
put("phase_a/build_outputs.txt", joined)
for name in ("lib_scan.py", "blocks.py", "survey.py", "deps.py", "build_reduced.py", "verbatim_check.py",
             "targets_gen.py", "decl_map.py", "per_target.py"):
    copy(A + "/scripts/" + name, "phase_a/" + name)
# the orchestrating session's files
listed = 0
for line in open(SUMS, encoding="utf-8"):
    h, rel = line.rstrip("\n").split("  ", 1)
    data = open(os.path.join(OE, rel), "rb").read()
    assert hashlib.sha256(data).hexdigest() == h, ("OE hash mismatch", rel)
    put(rel, data)
    listed += 1
assert listed == 31, listed
bad = [r for r, _, _ in rows if r.endswith((".lean", ".olean", ".ilean", ".ndjson"))]
assert not bad, bad
with open(A + "/ev_stage_list.tsv", "w") as f:
    for r in rows:
        f.write("%s\t%d\t%s\n" % r)
print("staged files: %d (of them from OE: %d)" % (len(rows), listed))
for r in rows:
    print("%s\t%d\t%s" % r)
