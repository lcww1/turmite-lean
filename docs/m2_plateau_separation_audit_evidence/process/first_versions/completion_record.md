# M2 plateau-separation audit — completion record

Written by the orchestrating session (Claude Fable 5.2). Times are GMT; the commission arrived on 25 November 2026
and the work ran past midnight into 26 November. Each time is a clock reading, a file stamp or a stamp of the
session's own record. This record is part of the milestone's one commit and cannot name it; it ends before the
placement of the last files.

## 1. Parties

- **The author** (Liam Welsh) commissioned the milestone by a pasted text (session-record stamp 2026-11-25
  23:36:11.697Z; verbatim in `docs/m2_plateau_separation_audit_instruction_verbatim.md`).
- **The orchestrating session** (Claude Fable 5.2) recorded the commission, took the inventories, created the
  branch, read the Codex review's `RESULT.json`, wrote its own note on the mathematics before briefing, audited the
  subagent's blind pass, edited the two appended sections and the report, and wrote this record.
- **One subagent** (Claude Opus 5.5 at maximum effort; new for this milestone and the same throughout) drafted the
  two appended sections and appended the session's edited versions, made the blind paper pass, the reconciliation
  and the report draft, and read the session's texts; after this record it places the new files and, on the
  session's go-ahead, stages and commits.
- **Not a party:** the independent Codex review of `f0f5a9ca`. Neither Claude party took part in it. What this
  milestone says of it is the commission's words and the fields of its `RESULT.json`, which was read; none of its
  checks was reproduced.

## 2. Course of the work

| Time | Event |
|---|---|
| 25 Nov 23:36:11 | Commission received. |
| 23:36:59 | First command of the session (read-only): HEAD `f0f5a9ca…`, the expected baseline; the author's 17 untracked entries (1,514 files) and nothing else; nothing staged. |
| 23:37:14–23:37:22 | Baseline hash lists: 6,034 tracked files; 5,389 tracked files of the 99 directories under `docs`; 1,514 untracked files. |
| 23:37:28 | Branch `docs/m2-plateau-separation-audit-2026-11-25` created (alone in its command). |
| 23:37:58 | Verbatim record composed (the clock reading in its header); placed at 23:38:01 (file stamp). It was made with the two scripts kept in the previous milestone's evidence (`docs/m2_plateau_reduction_evidence/process/extract_commission.py` and `compose_verbatim.py`), which are not duplicated here. |
| by 23:42:49 | The session reads the review's `RESULT.json` (nothing else in that folder), writes its own note (`orchestrator_note_before_brief.md`, file stamp 23:41:53) and the brief (file stamp 23:42:49). |
| 23:43:00 | Subagent started on Phase 1: drafts of the two appended sections and its blind paper pass, in scratch. |
| 26 Nov 00:18:17 | The blind pass frozen (`blind_pass_frozen.md`; a first version, superseded before freezing, is kept beside it). |
| 00:22:25 | The session's audit of Phase 1: transcript by script, its own citation check (82 quotations, no failure), the pass read in full, A.3, A.6 and A.7 checked on paper. |
| 00:25:55 | Go-ahead for Phase 2; the session's note opened to the subagent. |
| 00:29:12 | Reconciliation note written by the subagent. |
| 00:30:40, 00:30:58 | The two appends (file stamps): 57,755 to 68,728 bytes and 22,822 to 31,658 bytes, the earlier bytes exact prefixes. |
| 00:33:32 | Report draft written by the subagent. |
| 00:34:53 | The session's audit of Phase 2; its three edits to the report. |

The last steps — the subagent's reading of the session's texts, the placement of the new files, the inventory, the
session's check of the final tree, the staging and the commit — follow this record; what they add is in
`process/failures_and_reruns.txt` and in the session's hand-back to the author.

## 3. What each check is, and is not

| Check | By | What it establishes | What it does not |
|---|---|---|---|
| Byte-prefix and hash checks of the two reports; hash lists of all tracked and untracked files | both | append-only changes; nothing else changed | — |
| Citation checks (two scripts, one written by each party) | both | every tagged quotation stands at the cited line of the cited file | not the truth of the paper arguments built on them |
| The session's reading of the blind pass; its paper check of A.3, A.6, A.7; its reading, in the sources, of the statements of `visitCount_toggleOn`, `lapSymbols_toggleOn`, `gammaCell_lap_confined` and the three `changeMask` lemmas | session | the new argument (parity of a run, shadow, Theorem E) is sound on paper as far as the session can see | it is a reading: nothing was checked by Lean; the reduction (A.1, A.2) is also in the session's own note; A.4, A.5 and A.8 were read, not re-derived |
| The blind protocol | both | the subagent's verdict was reached without the session's note; the note was written without the pass | it does not make the two parties independent reviewers of each other's later text |
| The Codex review of `f0f5a9ca` | neither Claude party | — | read (one JSON file), not reproduced |
| Lean, Lake, the repository verifier, nanoda | nobody, in this milestone | — | nothing was compiled, built, verified or audited; every "kernel-checked" label rests on earlier milestones |

## 4. Decisions of the orchestrating session beyond the letter of the commission

1. **Where correction (c) stands.** The commission's (c) begins "In the growth-clock report's appendix". That
   report had no appendix; the section appended by this milestone is taken as it. Both parts of (c) — the corrected
   partition and the record of the Codex review — stand there; the section appended to the plateau report points to
   it and quotes the one field that concerns (b).
2. **The record of the Codex review** uses the commission's sentences and then lists the fields of `RESULT.json`
   against each clause, saying where no field states a clause ("independently", "successfully", the name of the
   review file). The JSON's field `documentation_findings` names corrections (a) and (b); the appended sections do
   not attribute them to the review, because the commission does not.
3. **A paper remark added to correction (a):** by `discovery_tour_even` the singleton case does not occur for
   m ≥ 1. It is this audit's remark, marked as such; no Lean file changes.
4. **`ZeroWorkBound 0`.** The subagent's paper argument that it too is false was kept out of the appended
   correction (the commission names `TimeAreaBound 0` only) and stands in the report's appendix as a remark.
5. **The blind protocol** (the subagent's pass first; the session's note sealed until that pass was frozen and
   audited), and its outcome: the session's note had neither the parity of a run's ends nor Theorem E, and had a
   weaker bound on the witness's lap; the verdict is the subagent's, with which the session concurs.
6. **No access to the reference trees.** Earlier milestones counted file metadata in `Turmites` and `vant-hunts`;
   this commission says "Do not access", so the session's preservation script makes no check inside them.
7. **One file of the review folder was read**, `RESULT.json`, by the session; the subagent read a byte copy, kept
   in the evidence. Nothing else there was opened.
8. **This record lives in the evidence folder**, since the commission names two documents under `docs` (the
   instruction record and the report) and allows small evidence files.
9. **The branch name** carries the commission's date, 2026-11-25; the appends and the commit fall on the 26th.
10. **The commit message's Attribution line** is the author's standing formula; the division of work is stated in
    the message's body and in section 1.

## 5. Failures, reruns and breaches, by party

**The orchestrating session.** One result of the session was flagged as an error by the harness up to this record:
a scratch command of several lines (26 Nov, stamped 00:47:20 in the session's record) in which the session's own
edit script refused an edit block that did not match the README's wording, after which the next two lines failed
for a file and a folder that had not been written; it wrote one scratch edit file and nothing else, and was redone
in separate commands. No command of the session was refused. Its note, written before the pass, gave the witness's
lap as at least i+2 (the pass: i+3) and called "consecutive odd returns never collide" possibly new (it is the
earlier K10): superseded in the reconciliation, not errors of the report. Its edits to the appended sections and to the report were read by the
subagent before placement (the appended sections before the appends; the report's three edits and this record in
the last phase).

**The subagent.** B1: five scratch files with names containing "reports", against its brief's naming rule (found
and reported by itself; left unrenamed). B2: one command with a second `cd` into its scratch folder (26 Nov,
clock reading 31; reported by itself). F1: the first version of its citation script stopped on a placeholder tag;
second version used. The first version of its blind pass had a garbled count line and two placeholder quotations;
it wrote a second version, which is the frozen one. In the reconciliation it found one inexact statement of its
frozen pass (that doubly passed origin-curve cells "keep their parity unrecorded": true of the stored fields, not
of what the data determine for an actual return); the report carries the corrected statement and the frozen file is
unchanged. The session's script audits of its transcript found nothing that it had not reported in these two
phases (`process/orchestrator_transcript_audits.txt`).

**Harness.** No command of either party was refused. With its first message the harness showed the subagent the
notes of another project, an index of the session's notes, another repository's git status, an attribution
reminder and an environment block naming the `vant-hunts` folder as an additional working directory (H1 in
`process/subagent_conduct.txt`; H2 and H3 there are a notice of the date change and a note that one of its own
logs had changed on disk); it logged them and acted on none. The displays to the session at the commission are
disclosed in the verbatim record. After it the harness showed the session: repeated notices that the author had
not heard from it, each answered by one line of status to the author; a notice of the date change; an attribution
reminder naming one co-author line (the author's standing formula, with two, is kept); and, after a compaction of
its context, two of the subagent's scratch drafts again and lists of tools, agents and skills. The session's
context was compacted once in this milestone, at 00:40:14 on 26 November (the stamp of the summary record in its
session record); it continued from the harness's summary, its clock log and the files on disk, and re-ran its
transcript audits, its state check and its citation checks afterwards (00:40:37 to 00:42:07), so the figures of
those checks in this record come from outputs displayed after the compaction.

## 6. Preservation

Checked by the session's script (`process/check_script.sh.txt`, mode `pre`) against the hash lists taken at 23:37,
in its run before the last files were placed (`process/check_before_final_placement_output.txt`): of the 6,034
tracked files, 6,032 are unchanged; the other two are the authorised appends, each with its earlier bytes as an
exact prefix; the 5,389 tracked files of the 99 directories under `docs` and the author's 1,514 untracked files are
unchanged; no Lean source, script or build file differs from the baseline; nothing is staged. The same script is
run again after the placement and on the commit; those results are in the hand-back to the author.

## 7. What was not done

- No Lean implementation, compilation, verification run, nanoda rerun, `#eval` or `#reduce`.
- No construction or evaluation of a concrete stage; no replay, simulation, enumeration, solver search or
  measurement.
- The proposed Lean theorem `end_strip_records_ne` was not begun.
- No access to the `Turmites` or `vant-hunts` trees, no M5 contact, no fetch, no GitHub change, no push, no tag, no
  amended commit, no change of the default branch.
- No edit of a Lean source, of the archived README, or of any existing evidence file.
