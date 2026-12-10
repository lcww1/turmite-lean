# Brief — M2: all-gap visit criterion and public next-lap sharing — Phase 2 (the focused driver and its controls)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/agv_inputs_open/brief_agv.md`) stays in force: its paths (`REPO`, `SP`, `A`, `OPEN`, `B`) and its rules 1 to 16
apply to every tool call of this phase, with the changes stated here. This brief is `P2/brief_agv_phase2.md`, where
`P2` = `SP/agv_inputs_phase2` (read-only). The commission (`OPEN/commission_agv.txt`) wins over every brief; tell me
where they differ. Nothing here authorises a push, a tag, an amend, a change of an existing file, a run of
`scripts/verify_parity.sh` or of one of the five inherited focused drivers
(`scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`,
`scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh`,
`scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh`,
`scripts/plateau_south_support_side/verify_plateau_south_support_side.sh`,
`scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh`), a file under `docs/`,
staging, a commit, or any network use. ONE tool call per message, as before.

## 1. What stands
- **Phase 1 is received.** Your hand-back (record stamp 23:22:11 GMT) reports both modules compiled and three logged breaches of yours (one message with two Edit calls; one `cat` of `lean-toolchain`; log lines with bare file names). My script audit of a copy of your record finds 102 tool calls, 50 Bash commands each with the one leading `cd` and no other, ONE message with two tool calls, no git write and no network command. In this phase count the tool calls of every message before you send it. I read both modules in full and have no objection: the docstrings' citations of the paper audit (its lines 53 to 65, item (ii) of its section 0, its line 49) and of `ShortestGap.lean` agree with those lines as I displayed them, and the 34 and 43 inherited names of the two `Inherited` paragraphs are declared in the files of the modules named (a script check of mine).
- **The two modules are FROZEN** (digests re-displayed by me at 23:28:09 GMT):
  `TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean`, 206 lines, 15137 bytes, sha256
  `283c75cb26af91adf9703ed5a2b5b683f9dc6f278564e3f6dee041aa4edcc0c7`;
  `TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean`, 227 lines, 16632 bytes, sha256
  `5719caa3bcc4b8ae010013ee03883c5f695f437940a8e92c74a13c804e125e30`.
  Do not edit them. If you now see a reason to change one, STOP and say so (my independent check has run on these
  bytes).
- State by my check at 23:22:36 GMT: 19 status entries (the author's 17, the record, the new module
  directory), nothing staged, no tracked file changed, all 11,095 tracked and 10,354 archive files of the baseline
  lists unchanged, the author-owned untracked list unchanged by count and digest.
- My independent check (the pinned exporter and nanoda on a fresh serial build of an isolated snapshot of these
  bytes, 23:24:37 to 23:27:15 GMT, while you ran nothing) passed with its controls: 3518 declarations checked
  with no errors. Its inventory by defining module finds 14 constants in the two modules, all theorems:
  5 in `VisitCriterion` (the public `topRight_cell_shares_iff_visit`, the private `arcEntry_label_eq`, `changeMask_of_sides_ne` and `witness_of_visit`, and the generated `witness_of_visit._proof_1_1`) and 9 in `NextLapSharing` (the public `topRight_cell_shares_of_onGamma_succ`, six private helpers, and the generated `component_tile_agree._proof_1_1` and `component_tile_agree._proof_1_2`); by kernel name, kind and defining module these 14 are the 14 `CONST` lines of your `inventory_out_2.txt`, and they are the export's 14 roots; the read-back matched 3518 records; the controls ended with the statuses 0 (valid), 101 (ill-typed) and 1 (forbidden dependency), and the two proof-body mutations, one per public theorem, were each rejected with status 101. I tell you so that you can recognise a disagreement: if your driver's inventory differs from this,
  do not adjust anything to match — report the difference.
- My own conformance file (written without sight of yours) was run on the frozen bytes (23:24:06 GMT): exit
  status 0, 222 output lines, no line with error, warning or sorry; its 14 contract examples and the two fixed propositions closed by `@<name>` are accepted, and the four printed types (two per theorem) equal the printed targets. (Its first run, at 23:23:46 GMT, failed through a missing import of MINE in the file; corrected, nothing of yours involved.).

## 2. The task of this phase
The commission: "Add the fresh proof module or modules, the verbatim commission, one report and focused evidence." and
"Inventory all new proof-module constants, including private and generated declarations, by exact kernel identity, kind and defining module. Reconcile the focused evidence and export roots with an independent inventory from the compiled environment." and
"Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts."

You write the focused driver for the two new modules as FIVE NEW FILES in ONE NEW directory
`REPO/scripts/plateau_all_gap_sharing/`, run it into scratch destinations and test it with controls in scratch. The
driver of the previous Lean milestone, `REPO/scripts/plateau_first_contact_visit_count/` (five files), is the MODEL:
the new driver is that driver for two modules as before, with TWO public theorems instead of eight (one in
`VisitCriterion`, one in `NextLapSharing`), and NOTHING ELSE about it changes. You do not run the model (its run of
record is a later phase), you create nothing under `docs/`, you change no existing file. (My reading of the
commission's `focused evidence` is that the driver which produces it is among the milestone's additions under a new
path of `scripts/`, as each of the five inherited focused drivers has its own folder there; I report this reading to
the author as my decision.)

### Additional reading allowed in this phase (rule 8 extended; read-only)
- The five files of `REPO/scripts/plateau_first_contact_visit_count/`, in full: `KernelAudit.lean` (82 lines),
  `TheoremStatements.lean` (20), `check_outputs.py` (533), `expected_theorem_statements.txt` (225),
  `verify_plateau_first_contact_visit_count.sh` (515).
Nothing else under `scripts/`, nothing else under `docs/` beyond rule 8. No search over the Lean sources is needed.

### D4 The five files (exact names) and the ONLY permitted differences from the model
| new file | its model |
|---|---|
| `KernelAudit.lean` | `KernelAudit.lean` |
| `TheoremStatements.lean` | `TheoremStatements.lean` |
| `check_outputs.py` | `check_outputs.py` |
| `expected_theorem_statements.txt` | `expected_theorem_statements.txt` (content: see D5) |
| `verify_plateau_all_gap_sharing.sh` | `verify_plateau_first_contact_visit_count.sh` |

Make the four program files from the model's BYTES by a script of yours (`A/make_driver.py`) that applies exact
textual replacements, each with the number of times it must apply asserted, and writes each new file once. The
permitted differences, all of them:
- (a) the names: `PlateauFirstContactVisitCount` → `PlateauAllGapSharing`; `plateau_first_contact_visit_count` →
  `plateau_all_gap_sharing` (the tag of the stream and of the table, the output file names
  `plateau_all_gap_sharing_kernel_identities.txt`, `..._kernel_axiom_audit.txt`, `..._kernel_declarations.txt`,
  `..._theorem_statements.txt`, the folder, the script name, the refusal and PASS prefixes
  `verify_plateau_all_gap_sharing: ...`); the words `first-contact-visit-count` → `all-gap-sharing` in messages (so:
  `Proof-source scan passed for M plateau all-gap-sharing Lean modules and D driver files.`);
- (b) the modules: `VisitCount` → `VisitCriterion` and `ShortestGap` → `NextLapSharing`: in `KernelAudit.lean` and
  `TheoremStatements.lean` the import lines (`VisitCriterion` first, then `NextLapSharing`); in `check_outputs.py`
  the summary line of the docstring that names the modules (the code prints the modules sorted: `NextLapSharing`
  before `VisitCriterion`); in the shell script the header and the ONE `lake build` command that names the two
  modules (the model's line 493), which becomes `lake build TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion
  TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing` on one line. The loop of the shell script that compiles
  every `*.lean` file of the module directory in sorted order (the model's line 496) is the model's unchanged code;
- (c) the targets: the EIGHT target short names become these TWO, in this order (the order of D2 of the first
  brief): `topRight_cell_shares_iff_visit`, `topRight_cell_shares_of_onGamma_succ` — in `check_outputs.py` the tuple
  `TARGET_NAMES` and the sentences of the docstring that state the number or the names of the targets (the scan's
  rule (ii), the sentence after rule (iii), W4, W10, the success lines that state the number of public theorems);
  in the shell script the sentences of its header that state the number or the names. By my reading of the model's
  predecessor the checker's CODE takes every count from `TARGET_NAMES`: check that for THIS model, and tell me every
  place where the code itself holds the number eight for the targets;
- (d) the descriptive text of the header comments and docstrings that names the milestone, the modules and the
  source of the mathematics: `the M2 milestone of 2026-12-09 on the all-gap visit criterion`, the modules
  `TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion` and `.NextLapSharing`, `which prove, at every
  admissible gap, that a first-contact cell shares the base curve of the south side of the top-right footprint cell
  exactly when the lap u + rho visits a cell of that curve (the criterion of section 4 of
  docs/m2_larger_gap_first_contact_shared_curve_audit.md), and that it does so if that south side lies on the origin
  curve of the lap u + rho + 1` (keep a file ASCII where the model's file is ASCII); where the model says a helper
  or passage is `taken unchanged from` an earlier driver, say that it is taken unchanged from
  `scripts/plateau_first_contact_visit_count/`;
- (e) D5 below (`TheoremStatements.lean`: the two signatures).
The destination guard of the shell script (its embedded Python program, the list of reserved names, the classes and
their order), the grammar of the stream and of the table, the three encoding helpers, the checks W1 to W11, the scan
lists and rules (i) to (iii), the exit statuses and the order of the script's steps are NOT touched. If something
else has to differ for the driver to be correct for two modules and two targets, do not decide alone: STOP-class
(below). New files are created ONCE, mode 644, no executable bit.

For my review produce `A/driver_diff.txt`: for each of the four program files, `diff -u` of the model against the
new file (a plain `diff -u <model> <new>`, absolute paths; its exit status 1 is expected), and a table
`A/driver_replacements.txt` of every replacement your script applied: file, old text, new text, count, which of (a)
to (e) it is.

### D5 The signatures
`TheoremStatements.lean` imports the two modules and prints the TWO signatures, each as `set_option pp.proofs true
in` on one line and `#check @TurmiteLean.Highways.PlateauAllGapSharing.<name>` on the next, in the order of (c),
under ONE comment line in the model's form. `expected_theorem_statements.txt` is the output of
`nice -n 19 lake env lean /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_all_gap_sharing/TheoremStatements.lean`,
byte for byte, written by a command's redirection into `A` and then copied ONCE into the new folder: it is produced
by Lean, never typed. Report it verbatim. (I compare it with my fixed targets myself.)

### Steps
0. Preflight, read-only: `date -u`; HEAD (`0a9680af...`), branch; the status per rule 4 of the first brief
   (19 lines; nothing staged); `shasum -a 256` of the two modules (the digests of section 1; if one differs:
   STOP); `python3 --version`. Log the clock.
1. Read the five model files in full. Write `A/make_driver.py`, run it, produce the signatures and the expected
   file (D5), then `A/driver_diff.txt` and `A/driver_replacements.txt`.
2. Development run:
   `EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/agv/dev_evidence_1 nice -n 19 sh /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh`,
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
   `A/controls/results.txt`. Required (name them C1 to C18; add what you think is missing):
   - C1 the genuine copy passes `check`;
   - C2 one hex digit of one record's text changed in the stream (W5 or W1);
   - C3 one dependency of one record replaced by the identity of the constant that Lean uses for an unfinished
     proof, text and totals made consistent (W3);
   - C4 ONE target's record removed from the stream, the transcript and the table together, indices and totals made
     consistent (W4) — once for EACH of the two targets (two invocations);
   - C5 a record added, consistently in all three files, for a third public name
     `TurmiteLean.Highways.PlateauAllGapSharing.extra_public` (W9);
   - C6 a record added consistently for a name outside the namespace, `TurmiteLean.Parity.extra_outside` (W9);
   - C7 one table row's module changed to `TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` (W8);
   - C8 one table row's kind changed to `opaque` (W9);
   - C9 the table's row order swapped for two rows (W7);
   - C10 the signatures file with ONE of its two blocks removed (once for each: two invocations), and separately
     with a third block appended, and separately with the two blocks in the opposite order (W10);
   - C11 the signatures file with ONE byte changed inside a block, once for each of the two blocks (W11), and
     separately the checker run from a scratch copy of the driver folder whose `expected_theorem_statements.txt`
     is missing (W11; a copy of the folder under `A/controls/`, never the folder in the repository);
   - C12 `MODULE_SOURCE_DIR` pointing at a scratch directory that holds a third file `Extra.lean` beside copies of
     the two modules (W8, the converse), and separately at a scratch directory that holds a copy of ONE of the two
     modules only (W8; once for each module: two invocations);
   - C13 `scan` on the two genuine modules (as modules) and the two driver files (as drivers) passes;
   - C14 `scan` on six scratch copies of `VisitCriterion.lean` (given as modules, each beside an unchanged copy of
     `NextLapSharing.lean`), each with one inserted line: a comment containing the bare word that rule 10 of the
     first brief lists first; a tactic line `native_decide`; a line `set_option maxHeartbeats 400000 in`; a line
     `def extra : Nat := 0`; a third public theorem `theorem extra_public : True := True.intro`; a line
     `@[simp] private theorem extra_attr : True := True.intro` — each must fail; a seventh copy with a DOCSTRING
     line that begins with the word `instance` and nothing else changed — it must pass; and the third-public-theorem
     insertion once more in a copy of `NextLapSharing.lean` beside an unchanged `VisitCriterion.lean` — it must fail;
   - C15 the shell script run a second time with the SAME destination as a successful development run: status 2,
     class `exists`, nothing changed in that destination (compare a listing with sizes and digests before and
     after), no Lean or Lake process started (the output shows none of the later steps' lines);
   - C16 the shell script with a destination INSIDE a successful development destination
     (`.../dev_evidence_1/nested`): status 2, class `marker`, nothing created;
   - C17 a module set that declares only ONE of the two targets publicly, in THREE parts, each once for each
     target: (scan) `scan` on a scratch copy of the module in which the public theorem is made `private` (the scan
     itself may pass: report what it does); (signatures) `check` on a development copy that keeps the ORIGINAL
     stream, transcript and table and from which that theorem's signature block is absent (W10 expected);
     (inventory) `check` on a development copy whose stream, transcript and table are REWRITTEN CONSISTENTLY by
     your script so that the target's record carries a private name of the same module instead of the public
     identity (text, indices and totals consistent; the kind and the dependencies unchanged), with the signatures
     file UNCHANGED — report which check rejects it first and its diagnostic line (my expectation, from the
     checker's order W1 to W11: W4, the required-target check; do not adjust anything to meet the expectation). Say
     plainly that the (inventory) part is a constructed copy, not an inventory regenerated by Lean from a changed
     module;
   - C18 `scan` on a scratch copy of `VisitCriterion.lean` to which a public theorem with the target short name of
     the OTHER module is added (`theorem topRight_cell_shares_of_onGamma_succ : True := True.intro`): report what
     the scan does (its rule (ii) allows either target name in either file) and say in your own words what, in the
     driver or in Lean, excludes two modules that both declare one target name.
   No control names a destination under `REPO/docs` (nothing of this phase touches `docs/`; the guard's `archive`
   and `reserved` classes are the model's unchanged code). A control that does not fail as required is a finding:
   tell me; do NOT change the checker or the guard to make it pass (they are the model's) unless the fault is in
   one of your replacements (a) to (e) — then fix the replacement, log it, rerun ALL controls.
5. State check, read-only: the status per rule 4 (expected one line more than in step 0:
   `?? scripts/plateau_all_gap_sharing/`); `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks
   diff --stat` empty; nothing staged; `shasum -a 256 -c` of `B/tracked.sha256` as in Phase 1 (11,095 lines ending
   `: OK`, 0 others); the two modules' digests again; a listing of `scripts/plateau_all_gap_sharing/` with lines,
   bytes, modes and sha256; listings of `scripts/plateau_first_contact_visit_count/`,
   `scripts/plateau_south_support_side/`, `scripts/plateau_lower_row_separation/`,
   `scripts/plateau_top_right_cell/` and `scripts/plateau_slide_failure/` (five names each, unchanged).

### STOP conditions of this phase (first line `STOPPED: ...`)
Rule 12 (a harness refusal: stop at once, no retry in any form). A module's digest differs. The inventory shows a
record that W9 cannot classify (do not widen W9: tell me the record). The driver cannot be correct with the
permitted differences (a) to (e) alone (say which further difference, where and why; propose). Anything would
require changing an existing file.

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
