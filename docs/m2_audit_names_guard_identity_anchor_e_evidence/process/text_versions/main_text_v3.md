# M2: audit-name validation, guard identity and the anchor E correction

Branch `lean/m2-audit-names-guard-identity-anchor-e-2026-11-28` from `6a1e91bf344d31377b2092c60f1bfd6af513984b`;
toolchain `leanprover/lean4:v4.34.1`. Evidence paths are relative to `docs/m2_audit_names_guard_identity_anchor_e_evidence/`.

## Summary

The terminal-sliding audit validation of `6a1e91bf` rejected two legitimate records that Lean prints, a public name
outside the stage namespace and a private escaped name holding a space. Both rejections are reproduced; the repaired
validation accepts both and still rejects malformed, duplicate, missing and forbidden records. The destination guard
refused fresh case-distinct siblings on a case-sensitive volume (reproduced on a disk image); the repaired guard
follows name equivalence in `docs/`. Every control expectation was met in both file-system modes. The one production
run passed; its thirteen outputs are byte-identical to those of `6a1e91bf` (36 signatures, 96 records). B5 and B7 of
the previous report are corrected by four exact replacements after three readings by the subagent; every tagged
quotation of the edited report stands at its cited line.

## 1 The record names

Reproduced at `6a1e91bf`, each on its own, on a real stage inventory of an isolated copy fed to the baseline's
final check block (`regression/audit/audit_controls_log.txt`). B-pub (only `PaperReview.ordinaryName`,
public, outside the stage namespace, proved by an ordinarily named private theorem): exit 1, `V2: not a constant of
the stage as Lean prints it`, quoting `'PaperReview.ordinaryName' does not depend on any axioms`. B-priv (only the
private `«review anchor»`, used by a public theorem of the namespace): exit 1, `V1: not one complete audit record`,
quoting `'_private.TurmiteLean.Highways.PlateauTerminalSliding.Terminal.0.TurmiteLean.Highways.PlateauTerminalSliding.«review anchor»' does not depend on any axioms`.
For both fixtures in one inventory, Lean printed exactly those two records, observed before the pattern was written
(`regression/first_version/observe/audit_controls_log.txt`), and none for `review_foreign`, an imported theorem
defined outside the stage but named inside its namespace.

The repair N (`verifier_diff.txt`): the inventory alone decides which constants are audited; the ownership test by
spelling is gone. (V1) a line is one complete record: a quote, the name, a quote, one space, a status, nothing else;
(V2) the name, read in full, is the record's identity: any characters, white space only inside an escaped identifier
(`(?:\u00ab[^\u00bb]*\u00bb|[^\s\u00ab])+`, as the script writes it); (V3) only `propext`, `Classical.choice` and
`Quot.sound` in a payload, each once, no empty item, no bracket; (V4) no name twice; (V5) the 28 required targets.
The other five stages and the output format are unchanged.

Controls on the final script, 66 expectations met, 0 not met:
- R-both, a full run in the copy (206.9 s): `verify_parity: PASS`; 98 records, the 96 of `6a1e91bf` in order plus
  the two above, each once; 37 statement blocks, the 36 plus `PaperReview.ordinaryName : True`; the other eleven
  outputs byte-identical.
- B-pub, B-priv: the repaired block accepts both inventories (98 records each).
- R-ordinary: the previous milestone's fixtures (98 records; 100 with `._proof_1` and `._proof_2` under the
  private name) accepted.
- R-forbidden, a full run (203.6 s): exit 1, no PASS, V3 quoting `'PaperReview.ordinaryName' depends on axioms:
  [review_forbidden_dependency]`; with that record removed, V3 rejects the `«review anchor»` record.
- R-labelled, 14 labelled copies of the genuine R-both audit (trailing text, a cut record, white space outside an
  escape, repeated and malformed payload items, an empty line, duplicates, a removed target, an empty file): each
  rejected, quoting the line or naming the target.
- N1b, an axiom in a stage module: "Unproved project declaration".

## 2 The destination guard

Reproduced: on a case-sensitive volume `6a1e91bf` refuses fresh case-distinct siblings of reserved names (cases b to
e below, column CS).

The rule I (`verifier_diff.txt`) comes after the unchanged checks (the 80 reservations by spelling, present or absent;
R1 to R3; existing destinations). With F the component of the resolved destination beneath `docs/`, a reserved
`docs/N` spelled differently reserves `docs/F` and everything beneath it when F and N would name the same entry of
`docs/`. If either exists, the file system decides (`lstat`: the same device and inode). If neither exists, one
lookup of an existing entry of `docs/` with its ASCII letters in the other case shows whether `docs/` folds case; if
it folds, F and N are equivalent when they agree after NFD and `casefold`, otherwise they differ; a `docs/` without
such an entry counts as folding. Only lookups are made.

Mode CI: the scratch volume (`/System/Volumes/Data`; `diskutil`: "APFS"); in the replica, the upper-case lookup of
`docs/m2_plateau_terminal_sliding_evidence` found the same entry. Mode CS: a 64 MB disk image (`diskutil`:
"Case-sensitive APFS"); the lookup found no entry (`regression/guard_ci/filesystem.txt`,
`regression/guard_cs/filesystem.txt`, `regression/guard_cs/hdiutil_log.txt`).

| Case (beneath `docs/`) | CI | CS |
|---|---|---|
| a `m6_collision_paper_scratch_archive`, present: root, child, `a/b` | R→R | R→R |
| b `M6_COLLISION_PAPER_SCRATCH_ARCHIVE`, the reservation present: root, child, `a/b` | R→R | R→A |
| c lower case, the reservation absent: root, child, `a/b` | R→R | R→R |
| c upper case, the reservation absent: root, child, `a/b` | R→R | R→A |
| d an ordinary upper-case directory beside it: root (an existing destination); child, `a/b` | R→R | R→R; R→A |
| e `PARITY_CERTIFICATE_EVIDENCE`, the reservation present or absent: root, child | R→R | R→A |
| e a first run into it; then its child, `a/b` | R→R | R→A; R→R (R2, R3) |

In row d the root is refused by both versions in both modes as an existing destination, not as a reservation; in CI,
d's second directory could not be made: the lookup found the reserved one. Cases f (an unlisted completed archive,
its aliases, dot segments), g, h, the previous matrix g01 to g16 and j met their expectations in both modes. Per
mode: 516 verifier runs, 278 expectations met, 0 not met; the same cases in both modes
(`regression/compare_modes.txt`); between the versions, 7 cases differ in CI, all refused by both with a new message,
and 22 in CS, 20 of them R→A. The runs on the first version gave the same results field for field
(`regression/compare_runs_v1_v2.txt`).

## 3 The correction of B5 and B7

B5 and B7 of `docs/m2_verifier_repair_terminal_contact_report.md` said that K passes no anchor cell at u and that
the anchor route is closed; for anchor E this was shown for the selected witness only, not for an arbitrary decision
cell. The subagent read the session's text three times (`report_edit/`): the proposed text, with 2 MATERIAL and 6
WORDING findings (`review_of_proposed_B5_B7.txt`); the final text, with 1 MATERIAL and 1 WORDING
(`review_of_final_B5_B7.txt`); and its second version, with none (`review_of_final_B5_B7_v2.txt`). The session
adopted every finding. The four exact replacements begin "The audit finds nothing that carries the bit back…", "K
passes no cell of Γ_u, Γ_{u+1}, Π_u…", "It is not established: admissibility excludes…" and "The most promising
route is an anchor on K at u."; they change lines 129, 137 and 139 and keep the record discrepancy at u + 2, the
exclusions of anchors (B1) to (B3) and (C), the first unsupported implication and B8's verdicts.
`report_edit/apply_rep_edit.py` applied them to a copy (each OLD once; 171 lines; sha256
`f446b2934d7d6e56cdec6765204ee7a3d725f8a71062b54a635139dcf05d7a3c`; `report_edit/rep_edit.diff`), placed by one `cp`
between the clock readings 19:03:03 and 19:03:26 UTC (numstat 3 3). The citation check of the whole edited report
(`report_edit/citation_check_whole_v2_output.txt`) found all 70 tagged quotations at their cited lines: 51 of Lean
sources, 4 of an earlier report, 15 of the previous commission. The previous report's Summary, A2, A3 and A6 still
describe the guard and the validation of `6a1e91bf`; they are not edited, as the commission limits the edit to B5
and B7.

## 4 The production run

The final script (`verifier_diff.txt`: 62 lines added, 16 removed) was placed by one `cp` (between the clock readings
18:45:43 and 18:46:00 UTC) and run once, `nice -n 19`, after the reading 18:46:09; its completion notice reported exit
status 0 before the reading 18:49:56. The run wrote the fresh `docs/m2_audit_names_guard_identity_anchor_e_evidence/`
and ended `verify_parity: PASS` (`verify_parity_output.txt`: 1,181 lines, 258 "Compiled" lines, none containing
"warning" or "error"). By `after_run_checks.py` (`after_run_checks_output.txt`, 25 of 25 checks): the folder holds
exactly the thirteen standard outputs, each byte-identical (`cmp` and sha256) to its namesake in
`docs/m2_verifier_repair_terminal_contact_evidence/` of `6a1e91bf`; counted from the files, the terminal-sliding pair
holds 36 signature blocks and 96 records, none beginning `_private.`; the run's output is byte-identical to that
milestone's `verify_parity_output.txt`. Afterwards every tracked file but the verifier matched the baseline list
(7,113 of 7,114) and nothing was staged.

## 5 Limits

- N: the name pattern refuses a `«` that opens no escape; Lean prints one only for a name component it cannot
  escape (one holding `»`).
- I: "can only over-protect" assumes that the file system folds no more than NFD and `casefold`; checked for ASCII
  only (the reserved names are lower-case ASCII). No control case reaches the refusal branch of the lookup test: R1
  or the existing-destination check refuses first, so the lookup test decided only acceptances. The case probe is
  reached only when a reserved directory is absent (the session found all 80 present).
- Every check that the commission names could be run; none was impossible. The case-sensitive mode ran on a
  disposable disk image, not on the work volume, which is case-insensitive. The digest check of the author's 1,514
  untracked files is the session's (`orchestrator_checks/check_before_final_placement_output.txt`,
  `orchestrator_checks/untracked_list_digest.txt`).

## 6 Provenance

Who decided and wrote what. The session (Claude Fable 5.2): the briefs, the specifications N and I, the proposed
B5/B7 text and two versions of the final one, and every decision on the findings; its script audits of the subagent's
record after each phase, its reading of the diff and of this text, its own read-only comparison of the thirteen
outputs and of the placed verifier; the evidence folder's README and the commit message. The session's own writes
into the repository, as the snapshot of its clock records them (`process/`, entry 1): the creation of the branch and
the placement of the commission's record, one command each. The subagent (Claude Opus 5.5): the script lines of both
versions, the control scripts, every run (the controls and the one production run), its three readings of the B5/B7
text and its reading of the session's two texts, the placement of the verifier and of the edited report (one `cp`
each) and this text. This list ends where this text was frozen: later acts are not in it, among them the subagent's
second reading of the session's two texts, its placement of this text, its placement of the evidence files and its
one commit (the last two are named in the evidence folder's README).

Failures, by party, up to the freezing of this text; the fuller list of both parties, generated at the placement of
the evidence files, is `process/failures_and_reruns.txt`. The subagent's, dated by its log entries
(`process/subagent/`): 18:09:09 UTC, the escapes it typed in the first version's name pattern were stored as the
guillemet characters; 18:19:48, a time not from an output in a draft, replaced before freezing; 18:21:14, a
miscounted log entry, corrected by an appended one; 18:21:56, a command output that the harness persisted under
`~/.claude` (not opened); looks at a background run's console in eight commands (18:41:27 to 18:44:34) and a
25-second sleep in a foreground command (ending 18:45:13), a polling its brief rules out (logged 18:45:29); 18:47:25,
that log entry's computed start time and wrong count, corrected by an appended one; 18:49:00, a count of map lines
written without an output; 19:02:52, the first whole-report citation check printed an inexact offset for the
commission's lines (its second version prints the exact one); 19:09:27, a wrong `grep` expression in a check of this
text's second version (a corrected check of record was made next); 19:10:32, a command that failed on shell quoting
before it ran anything (nothing written; rerun); 19:38:07, a pattern that the shell's `grep` rejected, in a check of
the script that built this text (rerun with python); its Phase 1 wording for T-7, withdrawn as F-1. The session's, as
it states them: its last list, appended unchanged after the subagent's part of `process/failures_and_reruns.txt`,
under a heading that marks it as the session's.

Not claimed. No theorem was added or changed; no Lean source, definition or theorem statement changed; Part B of the
previous report stays a paper audit; whether a collision exists stays open.
