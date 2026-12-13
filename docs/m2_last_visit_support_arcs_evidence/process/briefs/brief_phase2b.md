# Phase 2b: one correction of two descriptive comments in the driver, then the freeze

From the orchestrating session. Your hand-back 2 is received. Rules 1 to 16 of the first brief stay in force
(absolute paths; one tool call per message; commands begin `cd <worktree> && `; no access to the original checkout,
Turmites, vant-hunts or the six closed modules; nothing staged, no commit; no `#eval`, no `#reduce`; a run that may
exceed two minutes is a background run with its output redirected by the command). Your scratch folder stays
`/private/tmp/claude-501/s/287161708042/scratchpad/lvs/` (called A below). This phase's inputs are in
`/private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_phase2b/` (called P below; read-only).

## 1. What I checked after hand-back 2 (all 2026-12-13 GMT)

- My script audits of a copy of your record, for the calls after my Phase 2 message: 48 tool calls, 21 of them
  commands; 0 messages with more than one tool call; 0 commands without the leading `cd`, 0 with a second `cd`;
  0 commands naming a repository path in relative form; 1 error-flagged result (the command of 01:01:15, as you
  reported); 0 calls naming the original checkout, Turmites or vant-hunts. Your count of five log texts with bare
  file names is yours: my script does not count those.
- Compaction: you report that the harness showed you a compaction note at the start of Phase 2. My script finds no
  compaction mark in the copy of your record. I cannot settle this from the record; the report will give both
  statements, each under its party.
- State at 01:10:31: HEAD `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471` on the new branch, three status lines, 0
  staged, 0 tracked modified. Every digest, line count and byte count that your hand-back gives for the two modules
  and the five driver files equals what I measured.
- Step 0b: my diff of `SupportArcs.lean` against the bytes of hand-back 1 shows your two hunks and nothing else.
- Your two questions. (i) The build-log differences (two Lake job numbers; `267:0` against `268:0`) are not a STOP
  condition: you were right to go on. (ii) C23: W9 stays as the accepted model has it; that it accepts a public
  generated constant under a target is a limit of the driver and will be said in the report. My own inventory (on
  the bytes of hand-back 1) counted 15 declared private, 14 generated private and 4 public constants: no public
  generated constant.
- The driver against the model, after undoing the renames: every remaining hunk that my comparison displayed is a
  count word (two to four), the tuple or list of target names, the description sentence, the added `#check` lines,
  the header, the "taken unchanged from" line of `KernelAudit.lean`, or the new expected statements. The 56 rows
  of your results file: 45 with the exit status and rule I had fixed, 5 that the brief let pass either way
  (the four C17 scans and C18), 6 added by you; none differs from what was required.

## 2. The correction (my wording, my failure)

The sentence that my Phase 2 brief prescribed for the driver's header and for line 4 of `TheoremStatements.lean`
describes the fourth theorem badly. It puts it under "for the top-right footprint cell c", although the theorem has
no cell c in its hypotheses; and it names the gap `v = u + rho + 3` without naming the hypothesis
`FirstSinglePass u v rho`. A reader would take the theorem to be stronger than it is.

The corrected texts are in P:

- `driver_header_lines_2_to_11_NEW.txt` (10 lines): replaces lines 2 to 10 of
  `scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh` (the 9 lines of
  `driver_header_lines_2_to_10_OLD.txt`). Line 1 and the line `#` after the header stay.
- `statements_line_4_NEW.txt` (1 line): replaces line 4 of
  `scripts/plateau_last_visit_support_arcs/TheoremStatements.lean`
  (the line of `statements_line_4_OLD.txt`).

**Step 0 (before any edit): read my new wording as an adversary.** Compare each clause with the four statements in
`scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt`: is any clause stronger than, weaker than
or different from the statement it describes; is a hypothesis missing; do "lines 124 to 137", "section 3" and "the
commission of this milestone" name the right sources? If you have a remark of fact or of wording, make NO edit:
hand back `STOPPED: wording remark` with the remark. A remark on wording stops this step exactly as an error of fact
does.

**Step 1.** Copy the two files as they are now into A (`pre_2b_` before each name). Check that lines 2 to 10 of the
shell file and line 4 of the Lean file equal the two OLD files byte for byte (a script; if not, STOP). Then make the
two replacements, each with the bytes of its NEW file (no retyping; a script that asserts the old lines and writes
the new ones is right). Nothing else in the two files changes; `KernelAudit.lean`, `check_outputs.py`,
`expected_theorem_statements.txt` and the two modules are not touched.

**Step 2.** Show: `diff` of each file against its `pre_2b_` copy (expect one hunk each); the new line, byte and
sha256 figures of the two files; the unchanged sha256 of the other three driver files and of the two modules.

**Step 3.** The checker's scan on the genuine files (as C13): expect exit 0 and the pass line.

**Step 4.** Development run 2: the shell driver into the fresh destination `A/dev_evidence_2`, its standard output
and error captured to `A/dev_run_2.txt`. Expect exit 0 and the PASS line. Then compare the five outputs with those
of `A/dev_evidence_1` byte for byte (the comments are not part of any output: expect five of five equal; if one
differs, STOP and say which).

**Step 5.** C15 and C16 again, now on the corrected shell driver and `A/dev_evidence_2`: a rerun into the same
destination, and the destination `A/dev_evidence_2/nested`; expect exit 2 and the two refusal lines, nothing on
standard output, the destination's listing (names, sizes, digests) identical before and after. Append the two rows
to a NEW file `A/controls/results_2b.txt` in the shape of your results file; do not change `results.txt`.

The other 54 control rows are not rerun: they exercise `check_outputs.py` on prepared inputs, and neither that
program, nor `KernelAudit.lean`, nor the expected statements file changes in this phase. That is my decision; say
so if you see a reason against it.

**Step 6.** State check as at the end of Phase 2 (HEAD, branch, unfiltered status, `diff --stat`, staged names,
the `shasum -c` of the baseline list with its two counts, the digests of the seven new source files, the listing of
the new driver folder). From then on the two modules and the five driver files are FROZEN.

## 3. Hand-back 2b (as text, through your hand-back call)

First line exactly `PHASE 2B COMPLETE: two descriptive comments corrected; development run 2 passed; nothing under
docs; nothing staged` (on one line) or `STOPPED: <reason>`. Then: your reading of step 0 (what you compared with
what); the two diffs; the figures of step 2; the results of steps 3 to 6 with times from your clock; failures,
reruns and breaches of this phase with counts (messages with more than one tool call; commands with a second `cd`;
relative paths), each from your own listing; any context compaction; what you did not do.
