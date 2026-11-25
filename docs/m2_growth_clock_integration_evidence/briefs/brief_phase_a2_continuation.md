# Brief — M2 growth-clock integration: Phase A2, continuation after the stopped run

Your stop was right. The failure is mine: the name pattern that I fixed in step 2(vi) of `IN2/brief_gci_a2.md` was
too narrow. Everything else of that brief stays in force; this file changes only what is said here.

## Cause (established by me; cite these files, do not re-derive)
The kernel audit selects by DEFINING MODULE, as intended. Four constants defined by the new modules carry
`TurmiteLean.Parity` names: auxiliary lemmas that Lean creates on demand, in the module that first needs them, for
definitions of the library (`OE/orchestrator_checks/olean_foreign_names_out.txt`: the module files read as data):
- `TurmiteLean.Parity.exitSide.eq_1` and `TurmiteLean.Parity.step.eq_1` — defined by `TurmiteLean.Highways.WordWalker`;
- `TurmiteLean.Parity.returnTime.congr_simp` and `TurmiteLean.Parity.visitCount.eq_1` — defined by
  `TurmiteLean.Highways.GrowthClock`.
All other 415 constants of the nine modules lie in the namespace `TurmiteLean.Highways`. None of the four occurs in
the committed Parity kernel audit (`docs/m6_stage13_reachability_exclusion_evidence/kernel_axiom_audit.txt`: 0
lines each), so no module of `Parity.All` defines them; and the two roots import together with
`TurmiteLean.Parity.All` without a name clash (`OE/orchestrator_checks/joint_import_out.txt`, exit 0, which also
prints the defining module of each of the four). They are in the M5 build too and identical there
(`OE/term_correspondence/term_status.tsv`). So the audit output of run 1 was right and my check was wrong.

## What changes
- `OE` has grown to 31 files: new list `SP/gci_orch_evidence_STAGED_SHA256SUMS_v2` (it replaces
  `IN2/STAGED_SHA256SUMS`; new files: `orchestrator_checks/{olean_foreign_names.lean.txt,olean_foreign_names_out.txt,
  joint_import.lean.txt,joint_import_out.txt}`, `term_correspondence/{olean_term_status.lean.txt,term_status.tsv}`;
  changed: `term_correspondence/README.md`).
- `term_status.tsv` answers your observation about the truncated name lists: one row per constant (module, name with
  the module part of private names dropped, kind, type status, value status). Use IT for the term-status column of
  the correspondence table (step 8), not `olean_compare_out.txt`.
- One tool call per message includes Edits (your B3). Keep to it.

## Steps (each repository write alone in its command, as before)
R1. Keep run 1: copy `A/verify_parity_output.txt` to `A/verify_parity_output_run1_failed.txt`; then move the failed
    destination out of the repository WHOLE with ONE `mv` (alone):
    `docs/m2_growth_clock_integration_evidence` → `A/failed_run_1/m2_growth_clock_integration_evidence`. Nothing is
    deleted. Record the five files' hashes before and after the move (they must be equal).
R2. Second scripted edit of the verifier, `A/scripts/edit_verifier_2.py`, applied to the file now in place (sha256
    beginning `22821dee`), anchors asserted to occur exactly once, exactly two changes:
    (iv′) in the header comment, the sentence that I gave under (iv) is replaced — its "then" misplaced the stage, as
    you noted — by:
```
# Before the scan it also builds the two roots of the growth-clock modules under TurmiteLean/Highways, compiles
# each of them, and writes their kernel dependency audit (by defining module, private constants included) and
# their signatures as evidence (highways_kernel_axiom_audit.txt, highways_theorem_statements.txt); the scan and
# the audit checks cover them as well.
```
    (vi′) in the embedded Python block, the line
```python
    assert re.match(r"^'(_private\.)?TurmiteLean\.Highways\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$", line), line
```
    is replaced by the two lines
```python
    # names: the Highways namespace, or an auxiliary lemma that Lean created on demand for a library definition
    assert re.match(r"^'(_private\.)?TurmiteLean\.(Highways|Parity)\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$", line), line
```
    Then as in step 2: `sh -n`; place by ONE `cp` (alone); `cmp`; `git diff --numstat -- scripts/verify_parity.sh`;
    and write the CUMULATIVE unified diff against HEAD to `A/verify_parity_sh_diff.txt` — that diff is what goes
    into the evidence and into your hand-back.
R3. Repeat the refusal rehearsal on the replica with the final verifier (copy the final `scripts/verify_parity.sh`
    into the replica; same 93 cases; new log `A/refusal_rehearsal_log.txt`, the first log kept as
    `A/refusal_rehearsal_log_run1.txt`).
R4. Run 2 — the same single command as step 4, alone, under `nice -n 19`, into the same (again absent) destination;
    output to `A/verify_parity_output.txt`. Expected now: the four summary prints of the Python block (237 Lean
    files and 11354 records for Parity; the growth-clock file count and 419 records), `Preserved all 548 baseline
    named signatures and 1198 kernel dependency records.`, the final `lake build`, last line `verify_parity: PASS`.
    If it fails again: STOP as before.
R5. Then steps 5 to 9 of `IN2/brief_gci_a2.md`, with these additions:
    - `EV/verifier_runs.txt` describes BOTH runs: run 1 (times, exit 1, the assertion line, the four names, what had
      passed and what was never reached, where its destination is kept) and run 2; and compares the five verifier
      outputs of run 2 with those of run 1 by hash (I expect them identical).
    - `EV/verify_parity_output_run1_failed.txt` (copy), `EV/edit_verifier_2.py`, and `EV/verify_parity_sh_diff.txt`
      (the cumulative diff); both rehearsal logs.
    - `EV/failures_and_reruns.txt`, my part, add (quoted as given): "The name pattern that the orchestrating session
      fixed in its Phase A2 brief (step 2(vi)) admitted only names in the namespace TurmiteLean.Highways; four
      on-demand auxiliary lemmas of library definitions are defined by the new modules under TurmiteLean.Parity names,
      and verification run 1 stopped on the first of them (exit 1). The session corrected the pattern and the
      misplaced 'then' of its header sentence in a second scripted edit; run 2 is the run of record." and "The
      first run of the session's joint-import check failed on a missing `import Lean` line in its own scratch file
      (the six `#check` lines had already succeeded); corrected and rerun."
    - In the manifest (step 7), section 4 or 6: one paragraph on the four library-named constants (which, where
      defined, why, the three files that show it), so that a reader of `highways_kernel_axiom_audit.txt` is not
      surprised by them.
Hand back as step 9 says, with the cumulative verifier diff and both runs.
