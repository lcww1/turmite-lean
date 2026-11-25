# M2 growth-clock integration — completion record

Commission: `docs/m2_growth_clock_integration_instruction_verbatim.md` (received 2026-11-24 22:00:30 GMT).
Report: `docs/m2_growth_clock_integration_report.md`. Evidence: `docs/m2_growth_clock_integration_evidence/`
(relative paths below). This record is part of the one local commit of the milestone, so it cannot name that
commit; times are GMT, from the clock logs of the two parties (`process/`).

## 1. Parties and division of work

- **The orchestrating session** (Claude Fable 5.2, on the M2): recorded the commission and took the baseline hash
  lists; created the branch; collected the M5 sources over read-only SSH and established their provenance; fixed
  the design (which modules whole, which reduced, which omitted; the four `VisitedBridge` statements); wrote the
  briefs; re-checked every hand-back with its own commands; compared the M5 and M2 builds term by term; ran the
  focused nanoda audit; wrote its own sealed view of the paper audit before the subagent's pass; drafted sections
  1, 2 and 5 of the report and this record; assembled the report by script; and, after the author's explicit
  authorisation of 25 November (section 5, item (f)), placed the last three corrections and made the commit.
- **One subagent** (Claude Opus 5.5, maximum effort), in five commissioned phases: A (dependency analysis and the
  declaration map; the nine modules placed and compiled; the bridge theorems proved); A2 (the three files under
  `scripts/highways`, the scripted verifier edit, the refusal rehearsal, the verification runs, the evidence
  files, the manifest and the correspondence table); D pass 1 (its blind paper audit); D pass 2 (reconciliation and
  the audit text of the report's sections 3 and 4); B (final placement and checks, in three rounds; it stopped at
  the harness's refusal described in section 5, item (f), and neither staged nor committed).
- **Not parties to this milestone:** the Codex sessions that produced the M5 growth work, the cross-host review
  and the nanoda audit of `d16bdf03`. Their work is the source material and the inherited audit; nothing of it
  was rerun here except as stated in section 3.

## 2. Course of the work

- 22:02–22:04 baseline hashed (5,613 tracked files; 97 directories under `docs` with 4,992 tracked files; the
  author's 1,514 untracked files); branch created from `97a25569` at 22:02:50; verbatim record placed before any
  implementation.
- 22:06–22:35 M5 collection: two identical inventories of the eight named packages (22:08:06 and 22:16:03; 17,258
  files each); 475 source and document files fetched from 19 packages. The M5's library base is the M2's own tree
  at `3faac026`, an ancestor of the baseline.
- 22:21–22:54 Phase A. 22:55–23:13 review; at 23:10 the session fetched the M5's eight compiled modules and
  compared them with the M2 build (23:11).
- 23:22–00:00 Phase A2: verification run 1 (23:33–23:37) failed on a check that the session's brief had specified
  too narrowly; the subagent stopped, the session found the cause, run 2 (23:46–23:50) is the run of record.
- 00:01–00:05 (25 November) the focused nanoda audit, by the session, while the subagent read for its paper audit.
- 00:01–00:48 Phase D pass 1 (blind); 00:53–01:06 pass 2 (reconciliation). Then assembly.
- 01:13–01:44 Phase B, by the subagent: placement and checks (first round); placement of the first corrections
  to the session's text (second round); at 01:44:43, at the first write of its third round, the harness refused
  its replacement of the report. 01:48 the session asked the author; 06:20 the author's explicit authorisation;
  06:22 the three corrections placed by the session; then the logs, the citation checks and the inventory
  refreshed, the final checks repeated, and the commit made by the session.

## 3. What each check is, and is not

| check | by | what it establishes | what it does not |
|---|---|---|---|
| Pinned Lean 4.34.1: Phase A builds; verifier run 2 (`verify_parity_output.txt`) | subagent | the nine modules compile and every constant they define passes Lean's kernel with no axiom beyond `propext`, `Classical.choice`, `Quot.sound`; the Parity library's 6,602 signatures and 11,354 kernel records are unchanged | — |
| Source comparison (`phase_a/verbatim_check.txt`; `orchestrator_checks/verbatim_check_orch_out.txt`) | both, separately | kept text is byte-identical to the fetched M5 sources | — |
| Context checks (`phase_a/collision_check.txt`; `orchestrator_checks/context_check_out.txt`, `closure_check_out.txt`) | both, separately | no omitted declaration, instance or command can change how the kept text elaborates | a syntactic argument, not a proof |
| Term comparison (`term_correspondence/`) | session | the M5-compiled and M2-compiled modules define the same kernel terms for all 413 shared constants | it re-checks no proof; the M5 objects were not kernel-checked on the M2 |
| Conformance files (`orchestrator_checks/conform_out.txt`, `conform2_out.txt`), joint import (`joint_import_out.txt`) | session | the commissioned formulas and the fixed bridge statements are what the theorems state; the new roots import together with `Parity.All` | — |
| Focused nanoda audit (`nanoda/`) | session | 3,766 declarations — the 417 safe constants of the new modules with their complete dependencies — checked by nanoda with no errors, from a fresh build | NOT independent of the integration; two `._unsafe_rec` helpers and executable behaviour are outside it |
| Nanoda audit of `d16bdf03` (`docs/m6_nanoda_audit_record.md`) | a Codex session, earlier | inherited | it does not cover the nine new modules; neither Claude party reproduced its proof checks |
| Paper audit (report sections 3, 4; `paper_audit/`) | subagent, blind first; then reconciled with the session's sealed notes | a source-linked reading of the M5 packages and of the M2 statements; every quotation mechanically checked against its tagged line by two independent scripts | every inference marked as paper inference is unchecked by Lean; literal modules and data files of the M5 were not fetched |

## 4. Decisions of the orchestrating session that go beyond the letter of the commission

Reported here so that they can be judged, not presented as authorised in terms:
1. **No `Footprint` module.** The commission's list of starting modules does not name it, and no commissioned
   result uses a declaration of `Footprint.lean`; `Triple` and `DebtGrowth` (the latter in a package outside the
   commission's list) are likewise not integrated. `Clock.necessary` and `Clock.quadratic_iff` therefore stay on
   the M5.
2. **Packages read beyond the eight named.** `LLRR-triple-test-20261120` (it holds `DebtGrowth.lean`, which
   `Clock.lean` imports) and ten further packages whose Lean files the dyadic packages' own pinned-input lists
   name; they were needed to read the exact statements of the joint-dyadic route. Read-only, for the paper audit.
3. **The M5's compiled modules.** Eight `.olean` files were fetched (four are pinned by the clock package's own
   input list) for the term comparison. They are build products, not sources; they were read as data, are not
   integrated and are not committed.
4. **The reviewed audit's tools.** The focused nanoda audit executed the reviewed lean4export and nanoda binaries
   and the reviewed comparator in place from the author's review directory, read-only, pinned against the
   manifests committed in this repository; the reviewed scripts were read as models and not run.
5. **Additions to the verifier beyond the build and audit stage:** two more protected archives
   (`docs/m6_stage13_reachability_exclusion_evidence`, `docs/m6_nanoda_audit_record_evidence`), a scan of the new
   sources for `#eval` and `#reduce`, and a check that nine named theorems are present in the growth-clock audit.
6. **A control beyond the reviewed ones** in the nanoda audit (one real record mutated), a joint-import check, and
   the constant-by-constant comparison of the repository build with the audit's fresh build.
7. **The paper audit's recommendation** was changed in reconciliation, at the session's proposal and after the
   subagent's test of it, from "no next theorem; narrowed gap" to the formal plateau reduction with the same
   narrowed gap as its open inequality (`paper_audit/reconciliation_note.md`).

## 5. Failures, reruns and breaches, by party

The full record is `failures_and_reruns.txt`. In summary:
- **Orchestrating session.** (a) The name pattern it fixed for the growth-clock kernel audit admitted only
  `TurmiteLean.Highways` names; four on-demand auxiliary lemmas of library definitions are defined by the new
  modules under `TurmiteLean.Parity` names, and verification run 1 stopped on the first (exit 1). Corrected by a
  second scripted edit; the five verifier outputs of run 1 and run 2 are byte-identical. (b) Its first SSH call
  failed before the address was resolved; one remote git inspection failed on a shell-variable form; one fetch ran
  with an empty file list after a script error (nothing was transferred); three scratch scripts failed on first
  run (a field name, a missing import line, missing arguments). (c) Slips in its clock log and in one sealed note
  (a wrong statement about the LLRR rotor), each corrected before use. (d) One ad-hoc check of the subagent's
  commands misread the stored form of the transcript and was corrected from the submitted form. (e) In Phase B the
  subagent's review of the assembled text found sentences of the session's that were inexact: the report's
  summary and the draft commit message gave the second open premise of the joint-dyadic route the wrong role and
  stated a paper inference (the collision pair's different rotor fields) without that mark; section 2 called
  `confined_prefix` "the one unconditional time bound in sight"; this record misclassified one of the subagent's
  log entries and omitted another; a note on the M6 data named an M7 interface that was not used; and the
  commission tags of section 3 could not be resolved inside the repository. A second round found three smaller
  points in the corrections themselves (the source of that paper inference; two phrases of this paragraph; the
  marking of the corrections in the assembly script). All were corrected before the commit; each correction to
  the report is named in a comment of `paper_audit/assemble_report.py`. (f) **Two different refusals** occurred
  while corrected files were being placed; they are of different kinds. *First, an ordinary file-permission error
  of the operating system* (01:36:45; the subagent's F9): its `cp` of the second version of the report over the
  placed first version failed with "Permission denied", because the placed file had mode 0444: the session had
  made its own copy of the file read-only, and `cp` keeps the source's mode for a new file. Nothing was changed;
  the subagent made the two placed documents writable (`chmod u+w`, each alone in its command) and repeated the
  copy. No permission setting of the
  harness was involved. *Second, a rejection by the harness's permission check* (01:44:43; the subagent's H9):
  its `cp` of the third version of the report over the placed second version was not executed, with the reason
  "Destructive or Unwanted Actions". The destination was writable; this was not a file-permission error. The
  subagent did not retry, tried no other way and made no further repository write. The session did not place the
  file itself, changed no permission setting and did not ask the subagent to try again; it asked the author by a
  question dialog (01:48:13), which the author dismissed (01:58:24), and it stopped. *Resolution:* at 06:20:11
  the author explicitly authorised the three reviewed corrections, naming each third version by its SHA-256
  (`process/author_authorisation_verbatim.md`). The session confirmed that the three files had those hashes and
  that the three destinations still held the reviewed second versions, kept the superseded versions as review
  evidence (`superseded_versions/`), and placed the three corrections itself, one `cp` each (06:22:29, 06:22:33,
  06:22:37); none was refused. It then made this update of the record (the third version, which the author had
  authorised by hash, is kept in `superseded_versions/`; `process/make_record_v4.py` shows that nothing else
  changed), refreshed the logs, the citation checks and the evidence inventory, repeated the final checks without
  rerunning Lean or nanoda, staged the explicit paths and made the commit. The subagent took no part in the
  placement of the corrections, the staging or the commit; in its last round it prepared its own log and
  citation-check files in its scratch directory only, and the session placed them. That last reading by the
  subagent found five inexact phrases in this update and in the draft commit message and one omission (its own
  B6); the session corrected them before the commit, and these last corrections were not read again by the
  subagent. `failures_and_reruns.txt` does not mention them, nor one harmless failed part of a command of the
  session in this last phase (an option that this system's `cat` does not have).
- **Subagent.** Breaches of the brief's conduct rules, all without effect on any repository file: B1, B4, B5 (a
  second or stray `cd`), B2 (one message with three Read calls, found by the session's audit and not reported in
  the Phase A hand-back), B3 (one message with two Edit calls), B6 (twelve of its scratch files in Phase B carried
  a name that the brief's rule on scratch names excludes; found and reported by the subagent itself).
  Failures of its own tools, each fixed and rerun: F1 (a
  dependency script), F3 (its inclusion script), F4, F5, F7 and F8 (a search pattern, its citation checker's line
  arithmetic, a shell arithmetic error, a counting script). F6 is a guessed time in one of its log entries,
  corrected at once; F9 is a copy refused by a read-only file, repeated after a `chmod`; one of its entries on a
  harness display (H8) was mistaken and withdrawn by it. F2 is verification run 1.
- **Not done by either party:** no command ran with `Turmites` or `vant-hunts` as its working directory, and no
  file of either tree was opened, written or listed by name (the session's state check counted, with
  `find -newer`, the entries of the two trees modified since a marker — metadata only — and found none); nothing
  was written on the M5 and no job was started there (`provenance/remote_commands.txt`); no toolchain or
  dependency was changed; no `#eval` or `#reduce` of any walk, no simulator, no stage evaluation and no search
  was run; nothing was pushed, tagged or amended. The Lean programs that were run with `lean --run` or `run_cmd`
  (the kernel audits, the inventory, the comparator, the session's comparisons of compiled modules) are
  metaprograms that read compiled declarations; none evaluates a walk.

## 6. Preservation

Check by the session at 01:09 on 25 November, before the final evidence additions, the report and this record
were placed: HEAD `97a25569` on the milestone branch; nothing staged; of the 5,613 baseline tracked files 5,612
unchanged and one modified as authorised (`scripts/verify_parity.sh`); the 4,992 tracked files of the 97
directories under `docs` unchanged; the author's 1,514 untracked files unchanged; no entry of `Turmites` or
`vant-hunts` newer than the marker set before the subagent started; toolchain file and Lake manifest unchanged; 89
local branches, 4 tags, no stash. The same check is repeated before staging and after the commit and reported to
the author in the hand-back.

## 7. What was not done

- The recommended next theorem was not begun; no Lean proof of any paper inference of sections 3 and 4 exists.
- No stage evaluation, trajectory search, simulator or Golly run, empirical benchmark, ledger regeneration or
  Addendum 4 work.
- The sparse-scale equivalences, the debt and credit-carry machinery and the dyadic machinery of the M5 were read
  and not integrated.
- Nothing was merged from the M5 branch; nothing was pushed; the default branch on GitHub is unchanged.
