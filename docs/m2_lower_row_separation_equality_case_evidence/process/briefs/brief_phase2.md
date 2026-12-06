# Brief — M2: lower-row separation — Phase 2 (the focused driver and its controls)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/lrs_inputs_open/brief_lrs.md`) stays in force: its paths (`REPO`, `SP`, `A`, `OPEN`, `B`) and its rules 1 to 16
apply to every tool call of this phase, with the changes stated here. This brief is `P2/brief_lrs_phase2.md`, where
`P2` = `SP/lrs_inputs_phase2` (read-only). The commission (`OPEN/commission_lrs.txt`) wins over every brief; tell me
where they differ. Nothing here authorises a push, a tag, an amend, a change of an existing file, a run of
`scripts/verify_parity.sh`, of `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` or of
`scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh`, a file under `docs/`, staging, a commit, or any
network use. ONE tool call per message, as before. The paper text of Phase 1b rests: nothing of it is touched in this
phase.

## 1. What stands
- **Phase 1b is received.** `A/paper_v1.md` (246 lines, 3,463 words, sha256
  `6c60e3335200a8fde69c8975aac39ad444e354c03359f0677773dd05a8d3b2b8`) rests while you work on this phase; I read it
  meanwhile and answer your seven points with my reading in a later phase. Two of them now, so that nothing hangs:
  point 6 — your reading of my constraint is right (it is aimed at the same-side question; that the lower member of a
  mirror pair does not share is the kernel-checked separation); point 7 — your own module is yours to read. My script
  audit of your record from my send stamp counts 83 tool calls (Bash 32, Edit 29, Read 17, Write 4 and your hand-back
  call), ONE message with more than one tool call (five Edit calls on your scratch template; the audit dates it
  12:45:22) — your B3 —, no error-flagged result, no `lake` or `lean` command word, no git mutation, no network
  command, no command without the leading `cd` or with a second one, no repository path in relative form, no Read
  under my folders or of a closed module. Your B2 (the quote checker read the commission's record, a file of Phase 1's
  list and not of Phase 1b's) stands as you report it. ONE tool call per message: count before you send.
- **The module is FROZEN**: `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean`, 164 lines, 12,445
  bytes, sha256 `b22d39e34bb106c2319cf2d593f03914e8ced3af2d47efeabc820d6be6d857df` (re-displayed by me at 12:48 GMT).
  Do not edit it. If you now see a reason to change it, STOP and say so (my independent check has run on these
  bytes).
- State by my check at 12:48:44 GMT: 19 status entries (the author's 17, the record, the new directory), nothing
  staged, no tracked file changed, all 9,510 tracked and 8,797 archive files of the baseline lists unchanged, the
  author-owned untracked list unchanged by count and digest.
- My independent check (the pinned exporter and nanoda on a fresh serial build of an isolated snapshot of these
  bytes, 12:18:33 to 12:21:21 GMT, while you wrote text) passed with its controls: 3,310 declarations checked with no
  errors. Its inventory by defining module finds 5 constants in the module, all theorems: your 2 public theorems,
  your 2 private helpers and the 1 auxiliary `topRight_cell_not_connected_lower_support._proof_1_1`. I tell you so
  that you can recognise a disagreement: if your driver's inventory differs from this, do not adjust anything to
  match — report the difference.

## 2. The task of this phase
The commission: "Follow the focused procedure of docs/m2_top_right_cell_first_contact_report.md. Inventory all new
kernel declarations by defining module and exact kernel identity, including private and generated names. Reconcile
export roots with an independently obtained inventory. Check axiom dependencies against propext, Classical.choice and
Quot.sound. Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts." and "Identify the
independent evidence for the new theorem separately."

You write the focused driver for the new module as FIVE NEW FILES in ONE NEW directory
`REPO/scripts/plateau_lower_row_separation/`, run it into scratch destinations and test it with controls in scratch.
The driver of the previous Lean milestone, `REPO/scripts/plateau_top_right_cell/` (five files), is the MODEL: the new
driver is that driver for another module with TWO public theorems instead of one, and NOTHING ELSE about it changes.
You do not run the model (its run of record is a later phase), you create nothing under `docs/`, you change no
existing file. (My reading of the commission's list of additions — "a fresh sibling Lean module, the verbatim
commission, one report and focused verification evidence under new paths" — is that the driver which produces the
focused evidence belongs to that evidence's new paths, as in the two earlier Lean milestones; I report this reading
to the author as my decision.)

### Additional reading allowed in this phase (rule 8 extended; read-only)
- The five files of `REPO/scripts/plateau_top_right_cell/`, in full: `KernelAudit.lean` (81 lines),
  `TheoremStatements.lean` (5), `check_outputs.py` (527), `expected_theorem_statements.txt` (43),
  `verify_plateau_top_right_cell.sh` (510).
- Of `REPO/scripts/plateau_slide_failure/` (the model's own model, a driver with THREE targets and TWO modules): the
  files `check_outputs.py` and `verify_plateau_slide_failure.sh`, ONLY to take over, word for word, its PLURAL forms
  of the sentences that the model has in the singular (see (c)).
- `REPO/docs/m2_top_right_cell_first_contact_report.md`, its section 6 only (lines 273 to 390: "the focused
  procedure").
Nothing else under `scripts/`, nothing else under `docs/` beyond rule 8. No search over the Lean sources is needed.

### D4 The five files (exact names) and the ONLY permitted differences from the model
| new file | its model |
|---|---|
| `KernelAudit.lean` | `KernelAudit.lean` |
| `TheoremStatements.lean` | `TheoremStatements.lean` |
| `check_outputs.py` | `check_outputs.py` |
| `expected_theorem_statements.txt` | `expected_theorem_statements.txt` (content: see D5) |
| `verify_plateau_lower_row_separation.sh` | `verify_plateau_top_right_cell.sh` |

Make the four program files from the model's BYTES by a script of yours (`A/make_driver.py`) that applies exact
textual replacements, each with the number of times it must apply asserted, and writes each new file once. The
permitted differences, all of them:
- (a) the names: `PlateauTopRightCell` → `PlateauLowerRowSeparation`; `plateau_top_right_cell` →
  `plateau_lower_row_separation` (the tag of the stream and of the table, the output file names
  `plateau_lower_row_separation_kernel_identities.txt`, `..._kernel_axiom_audit.txt`,
  `..._kernel_declarations.txt`, `..._theorem_statements.txt`, the folder, the script name, the refusal and PASS
  prefixes `verify_plateau_lower_row_separation: ...`); the words `top-right-cell` → `lower-row-separation` in
  messages (so: `Proof-source scan passed for M plateau lower-row-separation Lean modules and D driver files.`);
- (b) the module: the ONE module `FirstContact` becomes the ONE module `TopRightCell` (the import, the explicit
  `lake build TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell`, the per-module summary line
  `Declarations by defining module: TopRightCell n1.`). Apply (a) before (b) or assert that neither replacement can
  touch the other's text: the module's file name `TopRightCell` is not the old directory name `PlateauTopRightCell`;
- (c) the targets: the ONE target short name becomes the TWO names `topRight_cell_not_connected_lower_support` and
  `singlePass_support_side`, in this order (the scan's rule (ii), W4, W9 (a), W10 with exactly TWO signature blocks,
  W11); the success lines and every sentence of a comment or docstring that counts the targets go from the singular
  to the plural, in the wording that `scripts/plateau_slide_failure/` uses for its three, with the number two:
  `2 public theorems`, `Signatures captured for 2 public theorems; they equal the expected statements byte for
  byte.`, "no public theorem other than the two targets", "exactly two signature blocks";
- (d) the descriptive text of the header comments and docstrings that names the milestone, the module and the source
  of the mathematics: "the M2 milestone of 2026-12-06", the module
  `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell`, "the lower-row separation of Section 3 of
  `docs/m2_top_right_first_contact_shared_base_curve_audit.md`"; where the model says a helper or passage is "taken
  unchanged from" an earlier driver, say that it is taken unchanged from `scripts/plateau_top_right_cell/`;
- (e) D5 below (`TheoremStatements.lean`: two signatures).
The destination guard of the shell script (its embedded Python program, the list of reserved names, the classes and
their order), the grammar of the stream and of the table, the three encoding helpers, the checks W1 to W11, the scan
lists and rules (i) to (iii), the exit statuses and the order of the script's steps are NOT touched. If something
else has to differ for the driver to be correct for one module and two targets, do not decide alone: STOP-class
(below). New files are created ONCE, mode 644, no executable bit.

For my review produce `A/driver_diff.txt`: for each of the four program files, `diff -u` of the model against the
new file (a plain `diff -u <model> <new>`, absolute paths; its exit status 1 is expected), and a table
`A/driver_replacements.txt` of every replacement your script applied: file, old text, new text, count, which of (a)
to (e) it is.

### D5 The signatures
`TheoremStatements.lean` imports the module and prints the TWO signatures, each as `set_option pp.proofs true in` on
one line and `#check @TurmiteLean.Highways.PlateauLowerRowSeparation.<name>` on the next, in the order of (c), under
ONE comment line in the model's form. `expected_theorem_statements.txt` is the output of
`nice -n 19 lake env lean /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_lower_row_separation/TheoremStatements.lean`,
byte for byte, written by a command's redirection into `A` and then copied ONCE into the new folder: it is produced
by Lean, never typed. Report it verbatim. (I compare it with my fixed targets myself.)

### Steps
0. Preflight, read-only: `date -u`; HEAD (`487ffcd1...`), branch; the status per rule 4 of the first brief
   (19 lines; nothing staged); `shasum -a 256` of the module (the digest of section 1; if it differs:
   STOP); `python3 --version`. Log the clock.
1. Read the five model files in full and the two named files of the model's model for (c). Write
   `A/make_driver.py`, run it, produce the signatures and the expected file (D5), then `A/driver_diff.txt` and
   `A/driver_replacements.txt`.
2. Development run: `EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/lrs/dev_evidence_1 nice -n 19 sh
   /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh`,
   the command itself redirecting standard output and standard error into `A/dev_run_1.txt`, with the exit status
   and `date -u` appended by the same command line; BACKGROUND option if it may exceed two minutes (rule 9). Inside
   the driver's own files repository-relative paths are right (the script runs from the repository root, as its
   model does); YOUR command that starts it begins with the one `cd` of rule 1 and names the script and the
   destination by absolute paths. A failed run gets a new destination name (`dev_evidence_2`, ...): log each in
   `A/failures.txt`. Keep every run's output.
3. From the final successful development run report the INVENTORY: N, P, A; the count per defining module; and the
   complete list of declarations (index, kind, module, name as the transcript prints it, dependencies).
4. Controls, all in scratch under `A/controls/` on COPIES (a development destination is never modified). Each
   control is one invocation; for each, record the command, the exit status and the first line of the diagnostic in
   `A/controls/results.txt`. Required (name them C1 to C17; add what you think is missing):
   - C1 the genuine copy passes `check`;
   - C2 one hex digit of one record's text changed in the stream (W5 or W1);
   - C3 one dependency of one record replaced by the identity of the constant that Lean uses for an unfinished
     proof, text and totals made consistent (W3);
   - C4 ONE target's record removed from the stream, the transcript and the table together, indices and totals made
     consistent (W4) — once for EACH of the two targets (two invocations);
   - C5 a record added, consistently in all three files, for a third public name
     `TurmiteLean.Highways.PlateauLowerRowSeparation.extra_public` (W9);
   - C6 a record added consistently for a name outside the namespace, `TurmiteLean.Parity.extra_outside` (W9);
   - C7 one table row's module changed to `TurmiteLean.Highways.PlateauTopRightCell.FirstContact` (W8);
   - C8 one table row's kind changed to `opaque` (W9);
   - C9 the table's row order swapped for two rows (W7);
   - C10 the signatures file with ONE of its two blocks removed (once for each), and separately with a third block
     appended, and separately with the two blocks in the opposite order (W10; four invocations);
   - C11 the signatures file with ONE byte changed inside the first block, and separately inside the second (W11),
     and separately the checker run from a scratch copy of the driver folder whose
     `expected_theorem_statements.txt` is missing (W11; a copy of the folder under `A/controls/`, never the folder
     in the repository);
   - C12 `MODULE_SOURCE_DIR` pointing at a scratch directory that holds a second file `Extra.lean` beside a copy of
     the module (W8, the converse);
   - C13 `scan` on the genuine module (as module) and the two driver files (as drivers) passes;
   - C14 `scan` on six scratch copies of `TopRightCell.lean` (given as modules), each with one inserted line: a
     comment containing the bare word that rule 10 of the first brief lists first; a tactic line `native_decide`; a
     line `set_option maxHeartbeats 400000 in`; a line `def extra : Nat := 0`; a third public theorem
     `theorem extra_public : True := True.intro`; a line `@[simp] private theorem extra_attr : True := True.intro`
     — each must fail; and a seventh copy with a DOCSTRING line that begins with the word `instance` and nothing
     else changed — it must pass;
   - C15 the shell script run a second time with the SAME destination as a successful development run: status 2,
     class `exists`, nothing changed in that destination (compare a listing with sizes and digests before and
     after), no Lean or Lake process started (the output shows none of the later steps' lines);
   - C16 the shell script with a destination INSIDE a successful development destination
     (`.../dev_evidence_1/nested`): status 2, class `marker`, nothing created;
   - C17 `scan` on a scratch copy of the module in which ONE of the two public theorems is made `private` (the scan
     itself may pass: report what it does) and `check` on a development copy from which that theorem's signature
     block is absent — say which check catches a module that declares only one of the two targets.
   No control names a destination under `REPO/docs` (nothing of this phase touches `docs/`; the guard's `archive`
   and `reserved` classes are the model's unchanged code). A control that does not fail as required is a finding:
   report it; do NOT change the checker or the guard to make it pass (they are the model's) unless the fault is in
   one of your replacements (a) to (e) — then fix the replacement, log it, rerun ALL controls.
5. State check, read-only: the status per rule 4 (expected one line more than in step 0:
   `?? scripts/plateau_lower_row_separation/`); `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks
   diff --stat` empty; nothing staged; `shasum -a 256 -c` of `B/tracked.sha256` as in Phase 1 (9,510 lines ending
   `: OK`, 0 others); the module's digest again; a listing of `scripts/plateau_lower_row_separation/` with lines,
   bytes, modes and sha256; listings of `scripts/plateau_top_right_cell/` and `scripts/plateau_slide_failure/`
   (five names each, unchanged).

### STOP conditions of this phase (first line `STOPPED: ...`)
Rule 12 (a harness refusal: stop at once, no retry in any form). The module's digest differs. The inventory shows a
record that W9 cannot classify (do not widen W9: report the record). The driver cannot be correct with the permitted
differences (a) to (e) alone (say which further difference, where and why; propose). Anything would require changing
an existing file.

## Hand-back 2 (your final message; concise, by item)
First line `PHASE 2 COMPLETE: focused driver written; controls run; nothing under docs; nothing staged` or
`STOPPED: ...`. Then: the five files (lines, bytes, sha256, mode); the number of replacements per file and per class
(a) to (e), and every difference you made that is not plainly one of them; the expected statements file verbatim;
the development runs (how many, which passed, times, the final run's complete standard output verbatim if it is
short); the five outputs of the final development run (bytes, sha256); the inventory of step 3 in full; the controls
as a table (control, what was changed, exit status, first diagnostic line, as required or not); the state check;
what the driver does NOT establish, in your own words; every failure, rerun, breach and harness display with its
clock reading — count your messages with more than one tool call, your commands with a relative repository path and
your commands with a second `cd` before you write a number; whether your context was compacted; what you did NOT do.
