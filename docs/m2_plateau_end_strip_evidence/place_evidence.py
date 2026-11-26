"""place_evidence.py - Phase 3, steps 6 and 7 of the M2 plateau end-strip milestone: places files into
docs/m2_plateau_end_strip_evidence (created by the verifier run of record, which passed) from the scratch folder.
Each file is placed ONCE: the destination must not exist (opened with mode 'x'), it is written from the source bytes,
given mode 644, and its sha256 is compared with the source's; no destination ends in .lean, .olean, .ilean or .ndjson
(an inert copy of a Lean file is named <name>.lean.txt); no link is made. The subfolders correction/ and phase2/ are
created by batch 1 (refused if they exist). Reads and writes files only; starts no process. Run alone in its command:
python3 -I place_evidence.py <scratch dir> batch1|batch2"""
import hashlib
import os
import sys

S = sys.argv[1]
BATCH = sys.argv[2]
EV = "/Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_end_strip_evidence"
assert os.path.isdir(EV) and not os.path.islink(EV), EV
sc = lambda *p: os.path.join(S, *p)
top1 = [
    ("verify_parity_output.txt", "verify_parity_output.txt"), (sc("ev", "verifier_runs.txt"), "verifier_runs.txt"),
    ("scripts/make_verifier_runs.py", "make_verifier_runs.py"),
    ("scripts/edit_verifier.py", "edit_verifier.py"), ("edit_verifier_output.txt", "edit_verifier_output.txt"),
    ("scripts/rehearse.py", "rehearse.py"), ("refusal_rehearsal_log.txt", "refusal_rehearsal_log.txt"),
    ("rehearse_stdout.txt", "rehearse_stdout.txt"),
    ("scripts/inclusion_check.py", "inclusion_check.py"), ("inclusion_check_output.txt", "inclusion_check_output.txt"),
    ("separation_audit_dryrun.txt", "separation_audit_dryrun.txt"),
    ("separation_audit_dryrun_stderr.txt", "separation_audit_dryrun_stderr.txt"),
    ("separation_statements_dryrun.txt", "separation_statements_dryrun.txt"),
    ("separation_statements_dryrun_stderr.txt", "separation_statements_dryrun_stderr.txt"),
    ("scripts/dryrun_analysis.py", "dryrun_analysis.py"), ("separation_dryrun_analysis.txt", "separation_dryrun_analysis.txt"),
    ("scripts/dryrun_block_vi.py", "dryrun_block_vi.py"), ("dryrun_block_vi_output.txt", "dryrun_block_vi_output.txt"),
    ("scripts/make_stage_files.py", "make_stage_files.py"), ("make_stage_files_output.txt", "make_stage_files_output.txt"),
    ("print_definitions.lean", "print_definitions.lean.txt"), ("print_definitions_out.txt", "print_definitions_out.txt"),
    ("scripts/stage_evidence.py", "stage_evidence.py"), ("stage_evidence_output.txt", "stage_evidence_output.txt"),
    ("scripts/place_evidence.py", "place_evidence.py"),
]
correction = [
    "append_body_v1.md", "append_section_v1.md", "append_body_v2.md", "append_section_v2.md", "compose_section.py",
    "make_body_v2.py", "append_once.py", "check_append.py", "check_append_v2.py", "append_check.txt",
    "append_check_v2.txt", "append_check_v3.txt", "append_check_v4.txt", "search_rep.py", "search_rep_hits.txt",
    "search_evidence.py", "search_evidence_hits.txt", "evidence_files.txt", "show_lines.py", "step0_diff.py",
    "step0_diff_out.txt", "step0_findings.txt", "step0_findings_v2.txt", "step0b_diff.py", "step0b_diff_v2.py",
    "step0b_diff_out.txt",
]
phase2 = [
    "nobuild_check.txt", ("conform.lean", "conform.lean.txt"), "conform_out.txt", "conform_err.txt", "conform_exit.txt",
    "make_conform.py", "check_conform.py", "conform_check.txt", "scan_modules.py", "scan_modules_v2.py", "scan.txt",
    "name_clash.py", "name_clash_out.txt", "lean_files_noreplay.txt",
]
if BATCH == "batch1":
    plan = [(src if os.path.isabs(src) else sc(src), dst) for src, dst in top1]
    plan += [(sc(n), "correction/" + n) for n in correction]
    plan += [(sc("ev", "correction", n), "correction/" + n) for n in ("appended_section_as_appended.md",
                                                                       "append_once_output_transcribed.txt")]
    plan += [(sc(x), "phase2/" + x) if isinstance(x, str) else (sc(x[0]), "phase2/" + x[1]) for x in phase2]
    plan += [(sc("ev", "phase2", "build_outputs.txt"), "phase2/build_outputs.txt")]
    for sub in ("correction", "phase2"):
        os.mkdir(os.path.join(EV, sub))
elif BATCH == "batch2":
    plan = [(sc("ev", "theorem_correspondence.md"), "theorem_correspondence.md"),
            (sc("scripts", "make_theorem_correspondence.py"), "make_theorem_correspondence.py"),
            (sc("ev", "failures_and_reruns.txt"), "failures_and_reruns.txt"),
            (sc("scripts", "make_failures_and_reruns.py"), "make_failures_and_reruns.py")]
else:
    sys.exit("unknown batch")
for src, dst in plan:
    assert not dst.endswith((".lean", ".olean", ".ilean", ".ndjson")), dst
    assert os.path.isfile(src) and not os.path.islink(src), src
dsts = [d for _, d in plan]
assert len(dsts) == len(set(dsts)), "duplicate destination"
for src, dst in plan:
    data = open(src, "rb").read()
    path = os.path.join(EV, dst)
    with open(path, "xb") as f:
        f.write(data)
    os.chmod(path, 0o644)
    back = open(path, "rb").read()
    h, hb = hashlib.sha256(data).hexdigest(), hashlib.sha256(back).hexdigest()
    assert h == hb, (src, dst)
    print("%s  %8d  %s  <- %s" % (hb, len(back), dst, src))
print("placed %d files (%s); every destination's sha256 equals its source's" % (len(plan), BATCH))
