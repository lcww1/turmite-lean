26,27c26,27
<   review; the record's header quotes that message and three lines of the review. The review file is the author's
<   document outside the repository and is not placed here.
---
>   review; the record's header quotes that message, three lines of the review and one sentence of its section on a
>   known limitation. The review file is the author's document outside the repository and is not placed here.
29,31c29,32
<   modules, the five driver files and the report, ran the builds, the driver's development runs and controls, the one
<   run of the accepted verifier and the driver's run of record. Its files are under `subagent/`, with
<   `verify_parity_output.txt` and `focused_verify_output.txt` beside this README.
---
>   modules, the five driver files and the report, ran the module builds and the repository build, the driver's
>   development runs and controls, the one run of the accepted verifier and the driver's run of record, and made
>   `process/inventory.txt`. Its files are under `subagent/`, with `verify_parity_output.txt` and
>   `focused_verify_output.txt` beside this README.
34,35c35,38
<   against the kept earlier version), ran its own checks (below), placed the verbatim record and created the branch,
<   and wrote this README and the commit message. It proved nothing in Lean and wrote no other repository file.
---
>   against the kept earlier version: `orchestrator_checks/my_diff_*.txt`), ran its own checks (below), placed the
>   verbatim record and created the branch. It proved nothing in Lean and changed no existing repository file; besides
>   the verbatim record, this README and the commit message it made every file under `orchestrator_checks/`, `nanoda/`
>   and `process/` except `process/inventory.txt`.
41,42c44,46
<   accepted verifier into this folder when it did not yet exist (20:54:04 to 20:57:48, exit 0, last line
<   `verify_parity: PASS`); `verify_parity_output.txt` is that run's captured output. All fourteen are byte-identical
---
>   accepted verifier into this folder when it did not yet exist (the subagent's three checks before the run:
>   `subagent/runs_of_record/p3_fresh_1.txt` to `p3_fresh_3.txt`), 20:54:04 to 20:57:48, exit 0, last line
>   `verify_parity: PASS`; `verify_parity_output.txt` is that run's captured output. All fourteen are byte-identical
45,47c49,52
<   (`orchestrator_checks/fourteen_outputs_check_output.txt`; the subagent's own comparison is under `subagent/`). The
<   run's independent inventory check is its line `Independent kernel inventory: 96 plateau terminal-sliding
<   declarations; the delivered identity stream and transcript are the ones this environment requires.`
---
>   (`orchestrator_checks/fourteen_outputs_check_output.txt`; the subagent's own comparison is under
>   `subagent/runs_of_record/`). The run's independent inventory check is its line `Independent kernel inventory: 96
>   plateau terminal-sliding declarations; the delivered identity stream and transcript are the ones this environment
>   requires.`
51,54c56,59
<   with exact kernel identities and dependencies, the table of kinds and defining modules, and the three captured
<   signatures. The audit finds 18 constants, all theorems: the 3 public theorems, 3 private helpers and 12 auxiliaries
<   that Lean generated (`<theorem>._proof_1_k`); `MaskArcs` 11, `SlideFailure` 7; only `propext`, `Classical.choice`
<   and `Quot.sound` occur as dependencies.
---
>   with exact kernel identities and axiom dependencies, the table of kinds and defining modules, and the three
>   captured signatures. The audit finds 18 constants, all theorems: the 3 public theorems, 3 private helpers and 12
>   auxiliaries that Lean generated (`<theorem>._proof_1_k`); `MaskArcs` 11, `SlideFailure` 7; only `propext`,
>   `Classical.choice` and `Quot.sound` occur as axiom dependencies.
60,64c65,70
<   `tracked.sha256`, `archives_tracked.sha256`, `untracked_list_digest.txt`) and the state check after each phase
<   (`check_*_output.txt`); the fixed statements and their conformance (`targets_fixed.lean.txt`,
<   `conform_orch.lean.txt`, `conform_orch_out.txt`, `pp_compare_output.txt`, `signatures_vs_targets_output.txt`); the
<   check of the docstrings' attributions (`where_defined_output.txt`); the session's three samples of the driver's
<   checker (`my_checker_sample*.py` and their outputs) and its own run of the final checker on the run of record
---
>   `tracked.sha256`, `archives_tracked.sha256`, `untracked_list_digest.txt`) and its state checks at launch, after
>   each of the subagent's Phases 1, 2, 2b, 2c, 3, 4 and 5, and before the final placement (`check_*_output.txt`); the
>   fixed statements and their conformance (`targets_fixed.lean.txt`, `conform_orch.lean.txt`,
>   `conform_orch_out.txt`, `pp_compare_output.txt`, `signatures_vs_targets_output.txt`); the check of the
>   docstrings' attributions (`where_defined_output.txt`); the session's three samples of the driver's checker
>   (`my_checker_sample*.py` and their outputs) and its own run of the final checker on the run of record
66,72c72,85
<   `production_run_writes_check_output.txt`); the search for `#eval` and `#reduce` (`no_eval_check_output.txt`); and
<   the count of the session's own commands (`session_commands_check_output.txt`).
< - **`process/`** holds how the work went: the briefs (`briefs/`), the session's messages to the subagent
<   (`messages_to_subagent.txt`), its clock (`orchestrator_clock.txt`), its script audits of the subagent's record
<   with the time lines (`orchestrator_transcript_audits.txt`), its own failure list (`my_failures.txt`), the scripts
<   it used, the commit message (`commit_message.txt`), and `inventory.txt`, the manifest of this folder (sha256, size
<   and path of every other file in it).
---
>   `production_run_writes_check_output.txt`); the mechanical check of the report's quoted blocks
>   (`main_text_check_output.txt`); the search for `#eval` and `#reduce` (`no_eval_check_output.txt`, and its rerun
>   before the placement); and the count of the session's own commands (`session_commands_check_output.txt`).
> - **`process/`** holds how the work went: the briefs with what was handed over at each (`briefs/`), the session's
>   messages to the subagent (`messages_to_subagent.txt`), its clock (`orchestrator_clock.txt`), its script audits of
>   the subagent's record with the time lines, through its Phase 5 (`orchestrator_transcript_audits.txt`; the
>   placement and the commit come after these files were made), its own failure list
>   (`my_failures.txt`), its decisions on the subagent's reading of this README and of the commit message
>   (`session_decisions_on_readings.txt`), the scripts it used, the commit message (`commit_message.txt`), and
>   `inventory.txt`, the manifest of this folder (sha256, size and path of every other file in it), made by the
>   subagent at the placement after every other file was in place.
> - **`subagent/`** holds the subagent's logs (`logs/`) and its files by phase (`phase1/`, `driver_development/`,
>   `controls/`, `runs_of_record/`), and the versions of the report's text with its reading of the session's two
>   texts.
76c89,92
< 1. **The statements are the commissioned ones.** The session wrote the three propositions before the first brief
---
> 1. **Builds.** The subagent built the two modules and ran the repository build (`lake build`: exit 0, "Build
>    completed successfully (35 jobs)."); the accepted verifier's run ends with the same build before PASS. The
>    toolchain is recorded in `toolchain.txt` and `focused/toolchain.txt`.
> 2. **The statements are the commissioned ones.** The session wrote the three propositions before the first brief
78,81c94,97
<    agreed name; the printed types equal the printed targets; and the signatures that the focused driver captured
<    equal the targets after the normalisation that `signatures_vs_targets.py` states. The driver pins those signatures
<    byte for byte to `scripts/plateau_slide_failure/expected_theorem_statements.txt`.
< 2. **The public surface is the three theorems.** The driver's source scan admits no declaration other than
---
>    agreed name; the printed types equal the printed targets, every leading binder explicit; and the signatures that
>    the focused driver captured equal the targets after the normalisation that `signatures_vs_targets.py` states. The
>    driver pins those signatures byte for byte to `scripts/plateau_slide_failure/expected_theorem_statements.txt`.
> 3. **The public surface is the three theorems.** The driver's source scan admits no declaration other than
86,87c102,103
<    record named under a target and a text naming another constant than its identity; these were faults of the
<    session's specification, corrected in two further phases before the runs of record
---
>    record named under a target, a text naming another constant than its identity, and four source-scan cases;
>    these were faults of the session's specification, corrected in two further phases before the runs of record
89,95c105,120
< 3. **Preservation.** The session hashed every tracked file (8,136), the tracked files of the 108 evidence and
<    archive directories under `docs` (7,452) and the author's 1,514 untracked files before the work, and re-hashed
<    all three lists after each phase: unchanged each time. The comparison of the commit's tree with its parent's is
<    made by the session after the commit and reported to the author; it cannot be in this folder.
< 4. **No stage evaluation.** No file ending in `.lean` in the scratch folders of either party, and none of the four
<    new Lean files, holds `#eval` or `#reduce` (`no_eval_check_output.txt`); the tampered module copies of the
<    controls and samples were scanned as text and never compiled.
---
> 4. **Preservation.** The session hashed every tracked file (8,136), the tracked files of the 108 evidence and
>    archive directories under `docs` (7,452, the previous milestone's evidence folder among them) and the author's
>    1,514 untracked files before the work, and re-hashed all three lists at each of its state checks: unchanged each
>    time. The comparison of the commit's tree with its parent's, path by path, is made by the session after the
>    commit and reported to the author; it cannot be in this folder.
> 5. **Turmites and vant-hunts.** The session's script audits count no Bash command of the subagent that names
>    either tree in its Phases 1 to 4; in Phase 5 the audit's pattern matches two commands, both in text only (a log
>    entry describing what the harness displayed, and a search pattern over the subagent's own logs). The session's
>    command check counts no command of its own that names either tree as a path. The desktop app starts both
>    parties' shells in a folder of the Turmites tree; that is the harness's doing.
> 6. **No stage evaluation.** The two modules use no `decide`, `rfl` or `simp`, and their twelve `omega` calls prove
>    arithmetic on indices (the session's reading of the modules; the report, section 7 f). None of the 89 files
>    ending in `.lean` in the two parties' scratch folders for this milestone (the copies of the 185 repository
>    modules in the nanoda snapshot were not searched), and none of the four new Lean files, holds `#eval` or
>    `#reduce` (`no_eval_check_output.txt`); the tampered module copies of the controls and samples were scanned as
>    text and never compiled.
104,106c129,134
< - **The subagent**, by the session's script audits of its record: four messages with two tool calls (two in its
<   first phase, two in the phase that tightened the checker), two commands with relative repository paths, one Edit
<   attempted before a Read; its own logs under `subagent/` list these and its command errors.
---
> - **The subagent**, by the session's script audits of its record through its Phase 5: five messages with two tool
>   calls (two in Phase 1, two in Phase 2b, one in Phase 5), three commands with relative repository paths (two in
>   Phase 1, one in Phase 5; the two runs of record in their usage form were stated exceptions), one Edit attempted
>   before a Read. Its own logs under `subagent/logs/` list these, its command errors and what came later. Its logs
>   record two compaction notices (before its Phase 2 and in its Phase 5); the session's time lines of its record
>   show one compaction record, at 21:34:49 in Phase 5.
112c140,141
< `orchestrator_checks/untracked_list_digest.txt`).
---
> `orchestrator_checks/untracked_list_digest.txt`; the subagent's status and check outputs are placed with those
> names replaced by counts).
