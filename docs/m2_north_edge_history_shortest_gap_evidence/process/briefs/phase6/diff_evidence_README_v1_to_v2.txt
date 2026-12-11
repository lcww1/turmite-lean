32,33c32,33
<   record are unchanged. The session elaborated eight deductions of those corrections as Lean examples in two scratch
<   files (`orchestrator_checks/conform_corrections_orch.lean.txt`, six examples, and
---
>   record are unchanged. The session wrote eight Lean examples for those corrections in two scratch files
>   (`orchestrator_checks/conform_corrections_orch.lean.txt`, six examples, and
35c35
<   of the library states them.
---
>   of the library states what they check.
60,61c60,62
< 2026-12-11 00:05:51, 2026-12-11 00:18:37 and 2026-12-11 00:57:08:
< unchanged each time (`orchestrator_checks/my_frozen_rehashes_output.txt`).
---
> 2026-12-11 00:05:51, 2026-12-11 00:18:37, 2026-12-11 00:57:08, 2026-12-11 01:21:13 and 2026-12-11 01:47:59:
> unchanged each time (the calls: `orchestrator_checks/my_frozen_rehashes_output.txt`; the outputs of those that wrote
> to a file: `orchestrator_checks/frozen_eight_rehash_outputs.txt`).
65c66,78
< Each item names the party and the files that hold the commands, the statuses and the outputs.
---
> Each item names the party and the files that hold the commands, the statuses and the outputs. The subagent's logs give
> its Lean, Lake, verifier and driver commands by form and clock line; its 26 commands that start such a process are
> printed in full, as it submitted them, from the session's copy of its record in
> `orchestrator_checks/subagent_process_command_lines_output.txt` (their starts and ends:
> `orchestrator_checks/subagent_process_commands_output.txt`). The session's own starts of Lean, Lake, the exporter,
> nanoda and the comparison of compiled module files are listed in `orchestrator_checks/my_process_commands_output.txt`
> (11 calls), and `orchestrator_checks/cross_overlap_output.txt` sets them beside the subagent's working windows, each
> from a message of the session to the subagent's last tool call before the next message: none of the 11 calls
> intersects a window, a background run being taken to its completion notice. By the session's listing of its own record
> (`orchestrator_checks/my_closed_modules_and_writes_output.txt`), no Write or Edit call of the session has a path
> inside the repository and no Read call of the session names a closed module; the listing prints the session's Bash
> commands that hold a closed module's name, and those that name a new directory together with a word or sign that can
> write, for the reader to judge.
72c85,86
<    push of the previous milestone's branch; the session made that push at 22:18:42, before this work, so the
---
>    push of the previous milestone's branch; the session made that push at 22:18:42 (the reflog of the remote-tracking
>    branch reads `update by push` at that time), before this work, so the
83,84c97,100
<    final bytes. Each run exit 0; 20 examples accepted; no error, warning or `sorry` line; the two outputs
<    byte-identical. `orchestrator_checks/conform_part2.lean.txt`, `conform_orch_precheck.lean.txt`,
---
>    final bytes. Each of the three runs: exit 0. The pre-check holds eighteen examples and printed nothing; each of the
>    two later runs accepted 20 examples (the eighteen, and the two fixed propositions, each closed by its theorem),
>    with no error, warning or `sorry` line and with byte-identical outputs.
>    `orchestrator_checks/conform_part2.lean.txt`, `conform_orch_precheck.lean.txt`,
140c156
<     00:07:15, hand-back 2026-12-11 00:55:52).** The session's checks of that version by script
---
>     00:07:14, hand-back 2026-12-11 00:55:52).** The session's checks of that version by script
149a166,179
> 14. **The report's second version, the subagent's reading of the session's texts and its second staging tree (the
>     subagent, Phase 5; message 2026-12-11 01:26:20, hand-back 2026-12-11 01:46:51).** The session's checks of the
>     second version by script (`orchestrator_checks/main_text_check_output_v2.txt`, `cite_check_output_v2.txt`,
>     `decl_cite_check_output_v2.txt`) and its findings (`process/briefs/phase6/session_review_of_main_text_v2.txt`);
>     the subagent's 21 findings on the session's four texts and two example files are in its hand-back
>     (`process/subagent_handback_phase5.txt`), and the session's decision on each is in
>     `process/session_decisions_on_readings.txt`; the session's check of the second staging tree:
>     `orchestrator_checks/check_subagent_stage_2_output.txt`.
> 15. **The session's two example files corrected in their comments and elaborated again (the session; one command,
>     2026-12-11 01:52:25 to 01:52:29; each of the two elaborations exit 0, no output).** Three comment passages that
>     the subagent's reading found imprecise; by the session's script the text outside the doc comments is unchanged.
>     `orchestrator_checks/conform_corrections_orch.lean.txt` and `conform_corrections_more_orch.lean.txt` are the
>     corrected files; the versions as first elaborated are `conform_corrections_orch_as_first_elaborated.lean.txt` and
>     `conform_corrections_more_orch_as_first_elaborated.lean.txt`.
171c201,205
<   copies of the map, the manifest and the left-out list of the subagent's last staging tree.
---
>   copies of the map, the manifest and the left-out list of the subagent's last staging tree. The folders
>   `process/briefs/phase5/` and `process/briefs/phase6/` hold the input files of those phases as issued, so some
>   files lie in this folder twice: the two example files as first elaborated (issued with Phase 5) and as corrected
>   (issued with Phase 6) are also in `orchestrator_checks/`, and each version of the session's texts that a phase
>   issued is kept there beside the final one.
177,178c211,213
<   fixed. The nanoda check is the session's own: it is independent of Lean's kernel in implementation and not
<   independent of the session.
---
>   fixed. The nanoda check is the session's own: it is independent of Lean's kernel in implementation; it is not
>   independent of the session, nor of Lean's elaborator and of the exporter, since the export is written from the
>   environment that Lean compiled.
195,199c230,236
<   prescribed cell is paired with its east side in the tile, and so anything that names the east neighbour (the audit
<   cites a step that lies inside the proof of the public `topRight_cell_south_support_side` and applies a private
<   helper; no public statement of the library states the pairing; the header of the first examples file calls it "a
<   private step", which is imprecise: `process/my_failures.txt`, item 12); and whether the remaining necessary
<   conditions are sufficient.
---
>   prescribed cell is paired with its east side in the tile, and so that a half-edge of the east neighbour lies on
>   the curve of the north side (the audit cites a step that lies inside the proof of the public
>   `topRight_cell_south_support_side` and applies a private helper; no public statement of the library states the
>   pairing; two of the examples name the east neighbour, for the corner argument and for its coordinates only); and
>   whether the remaining necessary conditions are sufficient. The comments of the two example files were corrected
>   in three passages after the subagent's reading, their statements and proofs unchanged, and both files were
>   elaborated again; the versions as first elaborated lie beside them (`process/my_failures.txt`, items 12 and 17).
210c247
<   By the session's listing of the subagent's record (`orchestrator_checks/subagent_inherited_reads_output.txt`), 37
---
>   By the session's listing of the subagent's record (`orchestrator_checks/subagent_inherited_reads_output.txt`), 41
212,214c249,254
<   `IntervalVisits.lean`, `Symbols.lean`, `VisitFlux.lean` and `VisitFluxHistory.lean` of `TurmiteLean/Parity/`), and
<   30 of its shell commands name such a file, each in a `grep` search; by the report's section 9 it read inherited
<   sources, some in full, to write its own proofs, not to check them.
---
>   `IntervalVisits.lean`, `Symbols.lean`, `VisitFlux.lean` and `VisitFluxHistory.lean` of `TurmiteLean/Parity/`); by
>   its steps log it read three further files whole, in parts (`Returns.lean` of `TurmiteLean/Parity/`, `SouthSide.lean`
>   of `TurmiteLean/Highways/PlateauSouthSupportSide/` and `VisitCriterion.lean` of
>   `TurmiteLean/Highways/PlateauAllGapSharing/`); 31 of its shell commands name such a file, 30 in a `grep` search and
>   one in the text of a log entry; by the report's section 9 it read inherited sources, some in full, to write its own
>   proofs, not to check them.
240c280
< - The session's own list: `process/my_failures.txt` (14 items, in order). Its design decisions are
---
> - The session's own list: `process/my_failures.txt` (17 items, in order). Its design decisions are
