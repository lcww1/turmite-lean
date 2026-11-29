# M2: kernel declaration identities and the empty-directory guard of the verifier

Evidence paths below are relative to `docs/m2_kernel_identities_empty_directory_guard_evidence/`.

## Summary
This milestone repairs two defects of `scripts/verify_parity.sh` at `06fc1f00`. The terminal-sliding audit took
declaration names from the display transcript: genuine names printing a line feed, a U+2028 or a raw `»` and a space
were rejected, distinct names printing alike conflated. The inventory now also writes a stream of `Lean.Name`
identities, which the verifier checks with the transcript's bytes. The destination guard took a `docs/` without a
lettered entry as case-folding, refusing a fresh case-distinct sibling on a case-sensitive volume; it now establishes
the case mode and, where it cannot, refuses fold-equal spellings. Every control met its expectations; the one
production run passed, its thirteen historical outputs byte-identical to `06fc1f00`'s, its stream holding 96 distinct
identities.

## 1 Kernel identities
Figures: `regression/audit/logs/`.

### The defect, reproduced at `06fc1f00`
Three genuine declarations in an isolated copy (components root first):

| Declaration | Components | Parent's check (its own labels) |
|---|---|---|
| private theorem, quoted name with a line feed | `_private`, `TurmiteLean`, `Highways`, `PlateauTerminalSliding`, `Terminal`, the number 0, `TurmiteLean`, `Highways`, `PlateauTerminalSliding`, `review line` U+000A `feed` | V1 |
| the same with U+2028 | as above, last `review line` U+2028 `separator` | V1 |
| theorem added by a fixture metaprogram | `TurmiteLean`, `Highways`, `PlateauTerminalSliding`, one string: `review`, U+00BB, a space, `anchor` | V2 |

The parent printed each such character raw; its final check block rejected the first two with `V1: not one complete
audit record` (`splitlines` cuts at both characters) and the third with `V2: not a name as Lean prints it`. It exited
1 each time, at stage level (that block, extracted byte for byte) and at its entry point (one full run each), never
printing `verify_parity: PASS`. Names printing alike were conflated: on the genuine stage-level output with every good
fixture (`20261129T001029Z_stageall.txt`; written by the repaired inventory) the parent's block stopped, exit 1, at
`V4: name in two records: "'TurmiteLean.Highways.PlateauTerminalSliding.review.mark.x✝' does not depend on any
axioms"`.

### The repair
`scripts/plateau_terminal_sliding/KernelAudit.lean` keeps its selection, abort and order (by `Name.toString`, now with
`Name.lt` between names that print alike) and also writes each logged text, with the identities, to a stream at the
path in `TURMITE_LEAN_KERNEL_IDENTITIES`: `plateau_terminal_sliding_kernel_identities.txt`, a fourteenth file. A name
is its number of components followed, root first, by `/s:` and the lower-case hexadecimal of a string component's
UTF-8 bytes or `/n:` and a numeric component's decimal, so no character of a name can reach a separator. A record is
`D i NAME d DEP_1 … DEP_d TEXT`, its text in the same hexadecimal, between a header stating N and a trailer stating
N, the sum of the d and the sum of the text bytes.

The verifier reads both files as bytes, taking no name from display text:

- V1: the stream is well formed and complete (framing, grammar, UTF-8, N ≥ 1, totals);
- V2: the declaration identities are pairwise different;
- V3: every dependency is one of `propext`, `Classical.choice`, `Quot.sound`, none twice in a record;
- V4: each of the 28 required targets is a record's four-component identity;
- V5: the transcript is, byte for byte, the records' texts, each followed by one LF;
- V6: each text's status is the one that its dependency identities determine.

The session's specification K leaves out the commission's simplest option, a check inside the traversal, as the
subagent's check of the design recommended (`process/subagent/spec_check_v2.txt`, S-1): damaged evidence needs the
second channel anyway, the allowlist and targets would exist in two languages, and no genuine run could reach V3 and
V4. The choice is the author's to judge.

### The controls (final versions)
- Each declaration once: every good fixture in one full run, passed: 112 distinct identities, exactly those selected
  by defining module (the 96 production records unchanged).
- Same display: three pairs print alike yet are two identities each (`review.twin»` / `review`, `twin»`;
  `review.mark`, `x✝` / `review`, `mark`, `x✝`; `reviewHidden`, the number or the string 7, `y✝`).
- Numeric against string: `reviewDigits` with `n:7` and with `s:37`, two identities; all 350 fixture-run names
  re-encode to their own text.
- Reused: an ordinary private theorem; generated `_proof_1` and `_proof_2`; the public `PaperReview.ordinaryName`
  (in a target module, outside the stage's namespace), proved by the private line-feed theorem; `review_foreign`,
  outside the target modules, absent.
- Forbidden dependency: the axiom `review_forbidden_dependency`, in a fixture module outside the target modules,
  proves the line-feed theorem and stands in exactly two records: V3 at record 0 (`PaperReview.ordinaryName`), exit
  1; that record removed from both files, V3 at the line-feed theorem.
- Target-module axiom: the traversal aborts with `Unproved project declaration:
  TurmiteLean.Highways.PlateauTerminalSliding.review_stage_axiom` in the evidence transcript; exit 1, no stream.
- Missing target (renamed in the copy): `V4: required target missing from the audit:
  TurmiteLean.Highways.PlateauTerminalSliding.terminal_sliding`, exit 1.
- Duplicate and damaged evidence, 42 labelled copies of genuine output, each rejected with exit 1: V5 13
  (transcript damages; a record removed with totals adjusted), V1 20 (framing, grammar, encoding, counts, presence),
  V2 2 (a declaration twice), V3 4 (dependencies), V6 2 (status), V4 1 (a target). Of the five damaged production
  transcripts the parent's block accepted four.

## 2 The destination guard
Figures: `regression/guard/`.

### The defect, reproduced
On a disposable case-sensitive APFS image, the reservation absent and `docs/` genuinely empty, then holding only
`20261128/`, the parent refused `docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE` and its new child: they "would name the
same entry of docs/ as the reserved archive name docs/m6_collision_paper_scratch_archive", since `docs_folds()`
counts a `docs/` without a lettered entry as folding.

### The rule
For F, the destination's component beneath `docs/`, and a reserved name N spelled differently, when neither
`docs/F` nor `docs/N` exists the case mode of `docs/` decides. E1: on Darwin, `pathconf` of the
resolved `docs/` with `_PC_CASE_SENSITIVE` (or 11): above 0 case-sensitive, 0 case-insensitive, anything else not
established. E2: otherwise the lookup of the first lettered entry with its letters' case swapped; no such entry
leaves the mode unknown. E3: case-sensitive, different names; case-insensitive, the same entry exactly when they
agree after canonical decomposition and Unicode case folding; unknown, that comparison refuses ("could not be
established"). All else, including the known-mode message, is the parent's.

Here Python 3.13.12 lacks `PC_CASE_SENSITIVE` among the 20 keys of `os.pathconf_names`, so the guard passes 11,
`_PC_CASE_SENSITIVE` in `sys/unistd.h`; the session's queries answered 1 on its case-sensitive image and 0 on
the other (`orchestrator_checks/pathconf_key_check_output.txt`, `my_guard_spot_output_v2.txt`); the subagent's
controls recorded no answer. No query creates anything, and the guard's program (lines 129 to 278 of
`scripts/verify_parity.sh`) ends before its `mkdir -p` (line 281).

### Outcomes (parent → repaired; R refused, A accepted)
| Destination (root, new child) | CS, `docs/` empty or `20261128/` only | CI, the same |
|---|---|---|
| `docs/m6_collision_paper_scratch_archive` | R → R | R → R |
| `docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE` | R → A | R → R |
| `docs/parity_certificate_evidence` | R → R | R → R |
| `docs/PARITY_CERTIFICATE_EVIDENCE` | R → A | R → R |
| an unrelated fresh destination | A → A | A → A |

The control script made both images (`hdiutil create -size 64m`, attached `-nobrowse`, detached at the end);
`diskutil info` printed `File System Personality:   Case-sensitive APFS` and `File System Personality:   APFS`.
Before every run it listed `docs/` and looked up an entry outside it with its letter case swapped: the image's own
mode before each of the 669 and 665 runs. A refusal counted only with exit 2, nothing on standard output, standard
error ending "Nothing was built or written.", an empty shim log and the replica's whole tree unchanged; an acceptance
only with exit 97 from the `lake build` shim, the shim log exactly `lean --version`, `lake --version`, `lake build`,
and new entries exactly the destination's chain holding `toolchain.txt`.

Totals: case-sensitive, 669 runs, 390 expectations met, 0 not met; case-insensitive, 665 runs, 386 met, 0 not met.
Retained (per mode, `process/subagent/guard_group_counts_r2.txt`): the previous milestone's 258 cases (516 runs) and
19 preserved-handling cases give the same outcome and standard error in both versions; the 258 hold the 80 exact
reservations, each as root and with a child (g08-root, g08-child), the archive rules R1, same directory (11 cases,
case-insensitive image only), R2, an `_evidence` name, and R3, a held `toolchain.txt` (g09, g10, f, g03 to g06),
existing destinations (g02, g11e to g11g), dangling links (g06f, g11h), confinement under `docs/` (g11a to g11d) and
20 lifecycle steps.

SIMULATED: with a `python3` shim first on `PATH` making `pathconf` raise, return −1, or `sys.platform` read `linux`,
the repaired script refused the upper-case spelling on an empty or digit-only `docs/` in both modes ("could not be
established") and accepted an unrelated destination; with one lettered entry the lookup decided as the real mode (27
runs per mode, all as expected).

## 3 The production run
Figures: `verify_parity_output.txt`, `after_run_checks_output.txt`. The repaired verifier ran once, from 00:41:36 to
00:45:12 UTC on 2026-11-29, into this folder, which did not exist before (placement check, 00:41:12 UTC:
`process/subagent/phase2_placement_check.txt`) and which it created: exit 0, last line `verify_parity: PASS`; its
output is byte-identical to the previous milestone's. The folder holds exactly fourteen files. Each of the thirteen
historical outputs (the toolchain record, the six signature/audit pairs) is byte-identical, by `cmp` and sha256, to
its namesake in `docs/m2_audit_names_guard_identity_anchor_e_evidence/` as committed at `06fc1f00` and in the working
tree. `plateau_terminal_sliding_theorem_statements.txt` holds 36 signature blocks. The 96 was counted from the stream
by that script's own decoder: N = 96, 96 distinct identities, the trailer `end 96 232 11663` true, the 28 targets as
four-component identities, the transcript exactly the records' texts; the stream is byte-identical to the
stage-level stream of the same sources. The session's read-only checks agree (`orchestrator_checks/`):
`thirteen_outputs_check_output.txt` (01:15:24 GMT; by its own decoder 96 distinct identities, 36 of four components,
60 of five, none numeric or private), `production_run_writes_check_output.txt` (01:15:32 GMT; by modification time,
outside `.git`, the run wrote only these fourteen files and the six statement files, none under `.lake`) and
`my_stream_check_output.txt` (01:20:14 GMT; the fixture run, 112 distinct identities).

## 4 Preservation
`after_run_checks.py` recomputed the 7,332 entries of the tracked-file list taken before this milestone: 7,330
equal, the two others the placed scripts (`shasum -a 256 -c` agrees: `process/subagent/after_run_shasum_check.txt`).
Six tracked `TheoremStatements.lean` under `scripts/` (not `scripts/TheoremStatements.lean`) carry modification times
from 00:44:20 to 00:45:06 UTC, within the run, content unchanged. The status held the author's 17 entries of the
start, the commission's record (placed by the session), the two placed scripts modified and this folder untracked;
nothing was staged.

The session's state check after the run (`orchestrator_checks/check_after_phase2_output.txt`, 01:15:08 GMT,
read-only) re-hashed the three lists of `orchestrator_checks/baseline_out.txt`, taken at `06fc1f00` before the branch
(22:28:19 to 22:28:28 GMT on 2026-11-28): the tracked files as above; all 6,653 tracked files of the 106
evidence and archive directories under `docs/` as listed, no status entry beneath them; each of the author's 1,514
untracked files as listed, the list's digest `e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c` as at
the start and in the previous milestone; toolchain and Lake files unchanged; 98 branches, 4 tags, no upstream, no
stash. Its checks at the launch (22:29:56 GMT) and after Phase 1 (23:51:23 GMT) agree, by its account. Not covered
here: its check before the final placement, which follows this text (`README.md`).

## 5 Limits and unverified claims
- S-2: V6 ties a text's status to its dependency identities, not its quoted name to the declaration; a byte changed
  inside a display name in both files alike would pass.
- S-3: a non-target record removed from both files, indices and totals adjusted, would pass: the verifier has no
  independent count (the 96 is checked here, against `06fc1f00`).
- S-8: on a case-insensitive `docs/` the comparison is the parent's, said to over-protect only; it was not checked
  against APFS's own folding tables.
- S-10: the fallback reads any failed case-swapped lookup as case-sensitive; within one directory that needs a race.
- S-11: the fallback and the unknown mode cannot be reached by a real APFS volume on this host: SIMULATED only.
- S-12: a target-module axiom stops the traversal; its reason stands only in the evidence transcript, and the
  verifier exits 1 with an empty standard error, as at `06fc1f00`.
- Not run: another host, file system, Python (here 3.13.12) or Lean (here the pinned v4.34.1).

## 6 Provenance
The author issued the commission; the specifications K and E are the orchestrating session's (Claude Fable 5.2).
The subagent (Claude Opus 5.5) checked them first (`process/subagent/spec_check_v2.txt`: no finding unsound), wrote
every changed line of both files and every control script, and made every control run and the production run.
Writes into the repository: the session created the branch (22:28:35 GMT on 2026-11-28) and placed the commission's
record (22:29:14 GMT), by its account; by the subagent's logs, its only such commands were the two placements (one
`cp` each) and the run. The session read both diffs, audited the subagent's record by script after each phase
(`process/orchestrator_transcript_audits.txt`), made the checks of sections 3 and 4 and a 40-run guard sample on its
two images, on the first version (23:55 GMT) and the placed verifier (01:19:50 GMT, 0 mismatches:
`orchestrator_checks/my_guard_spot_output_v2.txt`), and decided the two wording changes and the three full parent
runs. This text covers the work up to its freezing; the evidence files' placement and the one commit follow
(`README.md`).

Failures, by party (UTC). The subagent's (`process/failures_and_reruns.txt`): F-1 (22:50:27 on 2026-11-28, a
`grep -c` exit that stopped a chain; rerun), F-2 (23:12:45, a miscount; superseded) and F-3 (00:03:53 on 2026-11-29, a
vacuous half of a check; redone); F-4 (00:26:16), a misstatement in a frozen check file; B-1 (23:46:35) and B-4
(during the last full run), typed escapes stored as characters, corrected; B-2 (00:07:19) and B-5, three and two Edit
calls in one message; B-3 (between 00:26:23 and 00:30:01), an `echo` during a background run. By the session's
reading of the record, B-5's calls carry 00:42:00 and 00:42:03, during the run, the context compaction (C-1)
00:47:03, after it; no Bash command lies between the launch and 00:49:02. The session's, quoted from its list: both
defects "came from the session's own decisions in the previous one"; its first brief "required every full verifier
run in the FOREGROUND", which the harness moves to the background after 180 s; it allowed the parent reproductions
"through the parent's own final check block (extracted byte for byte)"; its audit script carried the previous
milestone's scratch prefix ("No consequence") and counted reads of the pinned Lean's sources as "lake/lean runs",
looked at only at 01:27 GMT; "One error-flagged result (01:21:48 GMT on 2026-11-29)" ("No consequence"); "The limit
was the session's and too tight"; its time-line script "printed no row for the harness's completion notices" ("No
consequence").

Not claimed: the repair of anything but these two defects; any property of the research sources beyond the audit and
the signatures that the verifier writes; that the fallback and the unknown mode were seen on a real volume.
