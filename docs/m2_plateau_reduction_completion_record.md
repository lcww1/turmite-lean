# M2 plateau reduction — completion record

Written by the orchestrating session (Claude Fable 5.2). Times are GMT on 25 November 2026 unless a date is given;
each is taken from a clock reading, a file stamp or a session record that the session displayed. This record is
part of the milestone's one commit and therefore cannot name it; it ends before the staging.

## 1. Parties

- **The author** (Liam Welsh) commissioned the milestone by a pasted text (session-record stamp 19:31:58.946Z;
  verbatim in `docs/m2_plateau_reduction_instruction_verbatim.md`) and, after the orchestrating session had
  reported its narrow reading of one sentence of section 4C, sent a typed clarification (stamp 19:59:25.073Z),
  quoted in section 4 below and kept in `process/author_clarification_verbatim.md`.
- **The orchestrating session** (Claude Fable 5.2) recorded the commission, took the inventories, created the
  branch, fixed the target statements, briefed the subagent, re-checked every hand-back with its own commands, made
  two wording edits to the appended section, ran the focused nanoda audit, and wrote the report and this record.
- **One subagent** (Claude Opus 5.5 at maximum effort; the same subagent throughout) drafted and appended the
  correction section, wrote and proved the three Lean modules, built the verifier stage, made the verifier run of
  record, the evidence files and the theorem correspondence table, and checked the session's texts.
- **Not a party:** the independent Codex review from which the three corrections come. Neither Claude party took
  part in it or has seen its material; what this milestone says of it is the author's statement in the commission.

## 2. Course of the work

| Time | Event |
|---|---|
| 19:31:58 | Commission received. |
| 19:34:40 | First command of the session (read-only): HEAD `d63245ca…`, the expected HEAD; the author's 17 untracked entries (1,514 files) and nothing else; toolchain pinned. |
| 19:35:48–19:35:56 | Baseline hash lists: 5,850 tracked files; 5,214 tracked files of the 98 directories under `docs`; 1,514 untracked files. |
| 19:36:00 | Branch `lean/m2-plateau-reduction-2026-11-25` created (alone in its command). |
| 19:37:22 | Verbatim record composed; placed by the next command. |
| 19:44:24–19:44:28 | The session's 35 fixed propositions elaborate against the baseline (nothing proved). |
| 19:49 | Subagent started on Phase 1 (a draft of the correction section in scratch; no repository change). |
| 19:59:25 | The author's clarification. |
| 20:17–20:22 | Hand-back 1; the session's review; four edits by the session (third version); go-ahead sent 20:22:27. |
| 20:27:04 | The subagent, having checked the third version, appends it (57,661 bytes; prefix intact). |
| 20:41–20:47 | The three modules placed and compiled (Geometry at its second attempt). |
| 20:53–20:57 | Hand-back 2; the session's review: modules read in full; own conformance run 20:56:56–20:57:00. |
| 20:57 | Two wording edits by the session to the appended, uncommitted section (fourth version, as placed: 57,755 bytes; prefix intact). |
| 20:58:17–21:01:36 | Focused nanoda audit by the session, steps 1–7 (subagent idle). |
| 21:02:19 | Phase 3 brief sent. |
| 21:16:57–21:20:09 | The verifier run of record (stamps of its output file; the subagent's clock readings around it: 21:16:44 and 21:20:52): PASS. |
| 21:21:17 | The subagent's inclusion check fails on a fault of the check itself; a corrected check passes at 21:22:39; the subagent then stops as briefed (21:23:05). |
| 21:24:06–21:24:45 | The session's review; its audit step 8 and the build comparison (subagent idle). |
| 21:25:37 | Go-ahead for the rest of Phase 3: the subagent's evidence files, `theorem_correspondence.md` and its state check (after 21:58:44); its context was compacted by the harness after 21:44:51. |
| 22:04:37 | The session's review of Hand-back 3. |
| 22:08–22:34 | Phase 4: the subagent reads the session's first versions of the report, this record, the commit message and the audit README on scratch copies: 10 material and 23 wording findings; no repository change. |
| 22:37:27 | The session's state check before the final files are placed (`process/check_before_final_placement_output.txt`); the findings applied (second versions). |
| 22:41–22:48 | The subagent's last reading, of the session's additions: four material and six wording findings; it stops, nothing placed; the session corrects them (third version of this record). |

The last steps — the subagent's check of the second versions, the placement of the final files, the inventory, the
session's check before the staging, the staging and the commit — follow this record; what they add is in
`failures_and_reruns_addendum.txt` and in the session's hand-back to the author.

## 3. What each check is, and is not

| Check | Run by | What it establishes | What it does not |
|---|---|---|---|
| Lean 4.34.1 compiles the three modules (`lake build`, and `lake env lean` of each, in the verifier run) | subagent | every declaration of the modules is accepted by the Lean kernel | nothing about statements being the right ones |
| Conformance, the subagent's run: `example : <fixed proposition> := @name` for the 35 targets; their elaborated types printed and compared textually with the session's fixed output | subagent | the theorems of the agreed names have exactly the propositions fixed before the work, up to definitional equality | it does not compare the definitions |
| Conformance, the session's run: the same 35 examples; `rfl` for the 7 definitions | session | the same, and the seven definitions are definitionally equal to the fixed text | — |
| The session's reading of the three modules | session | no hypothesis beyond the fixed statements; no evaluation beyond the initial state and rank zero | it is a reading, not a mechanical check |
| Scan of the three modules (`phase2/scan.txt`) | subagent | no forbidden word and no `set_option`; every `decide`, `rfl`, `simp` and `omega` listed with its line and what it proves; those at a numeral index are the initial state, rank zero or the first hit of rank one | a pattern scan with annotations, not a proof check |
| Repository verifier, run of record | subagent | PASS; scan for proof placeholders; kernel dependency audits by defining module; the earlier outputs byte-identical to the previous evidence (compared by both parties) | it is the repository's own check, run by a party to the work |
| Focused nanoda audit | session | an independent checker (nanoda) accepts the 3,685 declarations of a fresh export: the 106 new constants and their dependencies | not an independent audit: the session ran it; executable behaviour is not audited |
| Lake build against the audit's fresh build (module data) | session | the 106 constants are the same terms in both builds | it re-checks no proof |
| Quotation checks of the appended section | subagent (its script) and session (its own script) | every tagged quotation stands at the cited line of the committed report or of the verbatim record | not the truth of the corrections themselves, which both parties read |
| The independent Codex review of the previous integration | neither Claude party | — | known only through the author's statement in the commission; nothing of it was seen, repeated beyond that statement, or reproduced |

## 4. Decisions of the orchestrating session beyond the letter of the commission

1. **Section 4C.** The commission's sentence "It must assert no collision exists" can be read two ways. The session
   read it narrowly — the corollary asserts neither that a collision exists nor that none exists — and said so to
   the author, who then wrote (typed, 19:59:25): "The corollary must be conditional only: given distinct odd returns
   satisfying BlankReturnDataEq, prove that they lie in one zero gap with the stated duration bound. It must
   establish neither the existence nor the absence of such a collision, and must neither prove nor refute
   determination on R." The statement fixed before that message needed no change.
2. **The statements were fixed by the session before the work**, as 35 propositions with names
   (`orchestrator_checks/targets_fixed.lean.txt`), and checked to elaborate (nothing proved). Beyond the
   commission's list they contain `zeroGap_eq` and `presenting_length`; the three cases and the zero-gap warning
   that 4B asks for are packaged as six case lemmas, and the tracking of constants that section 6 asks for as six
   explicit-constant lemmas. The reductions 6A–6C are stated for every
   exponent, which is stronger than commissioned; the session judged the stronger form the honest one, since the
   proofs use no such hypothesis.
3. **A subdirectory and a third verifier stage.** The modules are in `TurmiteLean/Highways/Plateau/`, not beside
   the growth-clock modules, so that the growth-clock stage of the verifier — which takes its declarations from
   `TurmiteLean/Highways/*.lean` — and its two outputs stay byte-identical. The new stage has its own scripts
   (`scripts/plateau/`) and outputs.
4. **Imports.** `Geometry.lean` imports the library modules `EqualVisitedDuration` and `ReturnDataBridge`. The
   import closure of the new modules has 167 modules (`nanoda/`) and, through `EqualVisitedDuration`, passes through
   one closed module, `ReplayTraversal`; nobody opened it; builds and the audit compile it as they compile every
   module.
5. **An observation not appended.** The subagent found that the committed report's line 178 concludes `V_a = V_b`
   without `a ≤ b`, left it out of its draft as not one of the three corrections
   (`correction/correction_check_v1.txt`) and reported it; the session kept it out of the appended section (three
   corrections, attributed to the Codex review) and put it into the new report, section 1. Whether to append it is
   the author's decision.
6. **Two wording edits after the append.** The subagent's check before the append had judged two sentences of the
   session's third version inexact in wording but not material, and appended. The session then corrected both
   sentences in the uncommitted section (20:57:14 and 20:57:17, one edit each); the subagent read the result
   afterwards (Phase 3, step 0b) and found both sentences supported. The section in the commit is this fourth
   version; every version is in `correction/`.
7. **The nanoda audit was run by the session**, with the reviewed binaries executed in place and pinned against the
   committed manifests, as in the previous milestone. A step 8 (the split by defining module) and a comparison of
   the two builds were added by the session.
8. **A default `lake build`** after the modules compiled (the repository instructions ask for it); it rebuilt
   nothing.
9. **An error in the previous milestone's evidence is disclosed, not repaired**: the split "805 / 2,544" of its
   nanoda README is 806 / 2,543 (report, section 5).
10. **Nothing of the Codex review is asserted** beyond the author's statement of it.
11. **The commit message's Attribution line** is the author's standing formula for these milestones ("Written by a
    Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable 5.2
    session."). The subagent's reading found it too broad for this commit, in which the report, this record, the
    message, the verbatim records and the session's own evidence are the session's, and proposed a longer line.
    The session kept the standing formula and states the division in the message's body and in section 1 above.
    This is the one finding of that reading which was not applied as proposed.

## 5. Failures, reruns and breaches, by party

The subagent's own logs, quoted in full, and the session's list up to the Phase 3 brief are in
`failures_and_reruns.txt`; later items are in `failures_and_reruns_addendum.txt`. In short:

**The orchestrating session.**
- Three results flagged by the harness as errors, none affecting the repository: a grep loop whose last file had
  no match (19:38:46); a `wc` that met a directory (19:49:26); an assertion in the first parser of its
  conformance generator (20:22:55), rewritten and rerun.
- Clock-log slips, each corrected by a later entry: a count written from memory (37 for 35); a time written from
  memory ("21:26" for a message sent at 21:25:37).
- Two sentences it had edited into the appended section were inexact in wording (decision 6).
- A parenthesis of its Phase 3 brief ("the baseline 548 / 1,198") did not say which files that baseline is compared
  with; the subagent's first inclusion check compared the wrong ones and failed.
- In the previous milestone: the miscounted split of decision 9.
- Its first versions of the report, this record, the commit message and the audit README had 10 material and 23
  wording faults, found by the subagent's reading on scratch copies before anything was placed
  (`process/review_of_session_texts.txt`). The material ones: two event times taken from the wrong clock reading
  (the append; the verifier run); "the whole library" for the Codex audit of `d16bdf03`, which checked 18,350
  declarations and left its 93 `._unsafe_rec` helpers unchecked; a file cited that did not exist yet; `rfl`
  comparisons attributed to the subagent's conformance run; "both parties' checks" for a folder that holds the
  subagent's only; the commit message's division of work without the session's four edits before the append; and
  its Attribution line (decision 11). All were applied as proposed except two: finding 28, whose proposed text
  depended on a run that had not happened, was applied by citing the session's run of 22:37:27; and the last.
- The subagent's last reading, of the session's additions to the second versions (22:41–22:48), found four more
  material faults and six wording points (`process/step0_findings_phase5.txt`): three wrong counts — two in the
  session's clock log (the subagent's repository writes in two stretches: 6 and 46, not 4 and 45) and one that the
  session had copied from the subagent's log (above) — and a gap in the session's audit listing that its file did
  not disclose. It stopped; nothing had been placed; all were corrected (third version of this record, a new clock
  entry, a header line in the audits file) before the placement.
- No command of the session was refused by the harness.

**The subagent.**
- Breaches of the brief's conduct rules, none affecting a repository file. Rule "one tool call per message": B1
  (two Reads, 19:53:47–48), B2 (two Reads, 20:27:22), B3 (a shell command and a Read, 20:42:30), B4 (two `mkdir`,
  issued 21:36:43–44 by the session's record; both directories are stamped 21:36:46). B1, B2 and B3 were found by
  the session's transcript audit and were not in the subagent's hand-backs; B2 and B3 came after it had logged B1;
  B4 it reported itself. Rule "no other top-level `cd`": B5, one command that began with a second `cd` into its
  scratch folder (21:53:13), found by the session's audit and not in its hand-back. Rule "no deletion or overwrite
  in scratch": B6, one in-place edit of its own findings file (22:33), reported by itself. Three slips against the rule that quotations and figures come from displayed outputs (20:11:35,
  20:17:11, 20:26:04), in its own scratch files and logs, each corrected by itself; and one false line in its log
  ("no further breach in Phase 2"), corrected at 21:03:50 after the session's audit.
- Failed or repeated commands: the first compilation of `Geometry.lean` (one unsolved goal and two unused-variable
  warnings; second attempt clean); its conformance generator (a format-string error; rewritten); its inclusion
  check (above; it stopped as briefed); the first runs of its table generator and of its failures-file generator
  (faults found on its own review; second versions placed); later items — its state check's exit 1 on an extra
  check of its own, which flagged the session's verbatim record (explained, nothing at fault), a failed display
  script and a false negative of a quotation check in Phase 4 — are in the addendum.
- Its context was compacted by the harness after 21:44:51; before writing a figure into its hand-back it displayed
  it again — from the placed files, its scratch logs or a fresh read-only command.
- It corrected three statements of its own Hand-back 3 in its log (22:30:36): the sentence just mentioned; that the
  `rsync` of the replica and its rehearsal script's use of `sh` were "not deviations" (both depart from its first
  brief's rules and were prescribed by the Phase 3 brief and its model script); and four read-only git commands of
  its step 8 outside the letter of its rule 4, not reported before — `branch --show-current`, which is not in the
  rule's list, and three listed commands run with `-c core.quotePath=false` (its log first said two of these;
  corrected at 22:44:56).
- No command of the subagent was refused by the harness.

**Harness displays.** With its first message, and again after the compaction, the harness showed the subagent the
notes of another project, an index of the session's notes, another repository's git status and an attribution
reminder; it logged them and acted on none. The harness displays of the kind shown to the session are disclosed in
the header of the verbatim record.

## 6. Preservation

Checked by the session's script (`process/check_script.sh.txt`, mode `pre`) against the hash lists taken at 19:35,
in its run of 22:37:27 before the final files were placed (`process/check_before_final_placement_output.txt`): of
the 5,850 tracked files, 5,848 are unchanged; the other two are the authorised changes
(`docs/m2_growth_clock_integration_report.md`, whose first 47,242 bytes are the committed file, and
`scripts/verify_parity.sh`); the 5,214 tracked files of the 98 directories under `docs` and the author's 1,514
untracked files are unchanged; nothing is staged before the staging step; no entry of `Turmites` or `vant-hunts` is
newer than the marker set before the subagent started (a metadata count; nothing in them was opened); toolchain,
Lake manifest, `TurmiteLean.lean`, `Parity/All.lean`, the nine growth-clock modules and `scripts/highways/` are
unchanged. At that run new files lay only under `TurmiteLean/Highways/Plateau/`, `scripts/plateau/` and
`docs/m2_plateau_reduction_evidence/`, besides the verbatim record in `docs/` (58 files); the report and this record
are placed after it. The same script is
run again after the final files are placed and before the staging, and once more on the commit; those results
cannot be part of the commit they check and are in the session's hand-back to the author.

## 7. What was not done

- The open polynomial bound was not attempted; no predicate of section 6 is proved or refuted.
- No stage evaluation, trajectory search, simulation, enumeration, Golly run, empirical measurement or ledger
  regeneration; no `#eval` or `#reduce`; no concrete positive-index calculation in a proof, probe or control.
- No M5 contact, no network use, no toolchain or dependency change, no change to an existing module, definition or
  theorem statement.
- No push, no tag, no amended commit, no change of the default branch.
- The tour-count and return-index forms (PE) and (ML) were left out, as commissioned.
