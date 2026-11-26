# Evidence of the M2 plateau end-strip milestone

Report: `docs/m2_plateau_end_strip_report.md`. Commission: `docs/m2_plateau_end_strip_instruction_verbatim.md`. Two parties worked on the milestone, the orchestrating session (Claude Fable 5.2) and its subagent (Claude Opus 5.5); each part below says whose it is. `evidence_inventory.txt`, made last, gives the sha256, the size and the path of every other file here.

## Written by the verifier in the subagent's run of record

- `toolchain.txt`, `theorem_statements.txt`, `kernel_axiom_audit.txt` (Parity), `highways_theorem_statements.txt`, `highways_kernel_axiom_audit.txt` (growth clock), `plateau_theorem_statements.txt`, `plateau_kernel_axiom_audit.txt` (plateau reduction): the seven outputs of the earlier stages, byte-identical to the files of the same names in `docs/m2_plateau_reduction_evidence/`.
- `plateau_separation_theorem_statements.txt`, `plateau_separation_kernel_axiom_audit.txt`: the two outputs of the new, fourth stage.

## The subagent's files

- The run: `verify_parity_output.txt`, `verifier_runs.txt` with `make_verifier_runs.py`.
- The verifier's edit: `edit_verifier.py`, `edit_verifier_output.txt` (with the diff); the script that made the two stage files from the models, `make_stage_files.py`, `make_stage_files_output.txt`; the dry runs made before the edit: `separation_audit_dryrun.txt`, `separation_statements_dryrun.txt` and their empty error outputs, `dryrun_analysis.py`, `separation_dryrun_analysis.txt`, `dryrun_block_vi.py`, `dryrun_block_vi_output.txt`.
- The refusal rehearsal on a scratch copy: `rehearse.py`, `rehearse_stdout.txt`, `refusal_rehearsal_log.txt`.
- The identity checks: `inclusion_check.py`, `inclusion_check_output.txt`.
- `theorem_correspondence.md`: one row per commission item, every elaborated statement, the helpers, the inherited results; its generator `make_theorem_correspondence.py`, the two superseded generators and the scripts that made the later versions from the earlier ones; `print_definitions.lean.txt`, `print_definitions_out.txt`.
- `failures_and_reruns.txt` (both parties, up to the end of the verifier phase; the session's part quoted as the session gave it) with `make_failures_and_reruns.py`; the later failures are in `process/`.
- `stage_evidence.py`, `stage_evidence_output.txt`, `place_evidence.py`, `place_evidence_batch2.py`: how its files were placed here.
- `correction/`: the appended section — its drafts, its quotation checks of each version, its searches of the audit report and of the earlier evidence, its check of the session's edits with its findings, the append script with a transcription of its output, and `appended_section_as_appended.md`, the bytes that were appended.
- `phase2/`: the build outputs of the three modules (joined in one file), its conformance file and output with their check, its scan of the modules, and the scripts and lists it used.

## The session's files

- `README.md`, this file.
- `codex_review_RESULT.json`: a byte copy of the Codex review's record of `fa03343a`, which the appended section and the report cite. The review itself is not reproduced here.
- `correction/orchestrator_edits_1.txt`, `correction/orchestrator_append_section_v3_pinned.md`, `correction/orchestrator_edits_2.txt`: the session's four edits of the subagent's second draft, the third version they gave, and the three replacements that the subagent proposed and the session accepted, which gave the appended fourth version.
- `orchestrator_checks/`: the statements fixed before the work (`targets_fixed.lean.txt`, with the output of their one elaboration), the session's note written before the brief, its conformance file with its generator and output, its citation checker with the outputs for the second, third and fourth versions of the appended section and for the final report, its search tool, and the tools of its audit that are not in `nanoda/scripts/`.
- `nanoda/`: the focused nanoda audit, run by the session; start with `nanoda/README.md`. The export itself is not here; its sha256 is.
- `process/`: the completion record; the commit message; the session's clock log; the briefs; the baseline and check scripts with the output of the check before the final placement; the script audits of the subagent's transcript copies (`orchestrator_transcript_audits.txt`) with the scripts that made them; the first versions of the session's five texts (`first_versions/`) with the list of what changed after the subagent's first reading (`changes_first_to_second.txt`); and, placed by the subagent, its findings on those texts, its logs and its later failures.

Inert copies of Lean files end in `.lean.txt`; no file here ends in `.lean`, `.olean`, `.ilean` or `.ndjson`.
