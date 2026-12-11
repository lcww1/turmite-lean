# Brief — M2: the north-edge history criterion at the shortest strict gap — Phase 2 (the focused driver and its controls)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/neh_inputs_open/brief_neh.md`) stays in force: its paths (`REPO`, `SP`, `A`, `OPEN`, `B`) and its rules 1 to 16
apply to every tool call of this phase, with the changes stated here. This brief is `P2/brief_neh_phase2.md`, where
`P2` = `SP/neh_inputs_phase2` (read-only). The commission (`OPEN/commission_neh.txt`) wins over every brief; tell me
where they differ. Nothing here authorises a push, a tag, an amend, a change of an existing file, a run of
`scripts/verify_parity.sh` or of one of the six inherited focused drivers
(`scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`,
`scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh`,
`scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh`,
`scripts/plateau_south_support_side/verify_plateau_south_support_side.sh`,
`scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh`,
`scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh`), a file under `docs/`, staging, a commit, or
any network use. ONE tool call per message, as before.

## 1. What stands
- **Phase 1 is received.** Your hand-back 1 (first line `PHASE 1 COMPLETE: both modules compiled; nothing staged`) and your hand-back 1b (first line `PHASE 1B COMPLETE: documentation edits applied; both modules rebuilt; nothing staged`) arrived. My script audits of copies of your record agree with the counts you gave for the two phases (messages with more than one tool call: 1 and 0; commands with a relative repository path: 0 and 0; commands with a second `cd`: 0 and 0). The copies hold no compaction mark; your hand-back 1b reports a compaction notice of the harness, which I take by your account.
- **The two modules are FROZEN** (digests re-displayed by me at 23:20:52 GMT):
  `TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean`, 231 lines, 17,817 bytes, sha256
  `ab44878d8723b9aed7785dbc9b7fae5da19ced347bd71132e98da795773d74c2`;
  `TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean`, 256 lines, 20,137 bytes, sha256
  `705758a9a36db6fd446dc14b26f4502a9de2bae8f1feee93b108a0b28e5db0b6`.
  Do not edit them. If you now see a reason to change one, STOP and say so (my independent check has run on these
  bytes).
- State by my check at 23:15:44 GMT: 19 status entries (the author's 17, the record, the new module
  directory), nothing staged, no tracked file changed, all 11,732 tracked and 10,980 archive files of the baseline
  lists unchanged, the author-owned untracked list unchanged by count and digest.
- My independent check (the pinned exporter and nanoda on a fresh serial build of an isolated snapshot of these
  bytes, 23:16:35 to 23:19:15 GMT, while you ran nothing) passed with its controls: 3,698 declarations checked
  with no errors. Its inventory by defining module finds 18 constants in the two modules, all theorems:
  10 in `ColumnHistory` and 8 in `GapThreeCriterion`; 16 of the 18 carry a private name and 2 are the two public theorems. I tell you so that you can recognise a disagreement: if your driver's inventory differs from this,
  do not adjust anything to match — report the difference.
- My own conformance file (written without sight of yours) was run on the frozen bytes (23:15:58 to 23:16:02 GMT): exit
  status 0, no error and no warning; the four printed types (each theorem with and without `pp.proofs`) equal the printed targets; its output is byte-identical to its output on the bytes of your hand-back 1.

## 2. The task of this phase
The commission: "Add the new proof sources, verbatim commission, one report and focused verification material in one additions-only local commit." and
"Inventory every new proof-module constant, including private and generated declarations, by exact kernel identity, kind and defining module. Compare with an independent inventory of the compiled environment." and
"Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts."

You write the focused driver for the two new modules as FIVE NEW FILES in ONE NEW directory
`REPO/scripts/plateau_north_edge_history/`, run it into scratch destinations and test it with controls in scratch.
The driver of the previous Lean milestone, `REPO/scripts/plateau_all_gap_sharing/` (five files), is the MODEL: the
new driver is that driver, for two modules and TWO public theorems as before (one in `ColumnHistory`, one in
`GapThreeCriterion`), and NOTHING ELSE about it changes. You do not run the model (its run of record is a later
phase), you create nothing under `docs/`, you change no existing file. (My reading of the commission's
`focused verification material` is that the driver which produces it is among the milestone's additions under a new
path of `scripts/`, as each of the six inherited focused drivers has its own folder there; I report this reading to
the author as my decision.)

### Additional reading allowed in this phase (rule 8 extended; read-only)
- The five files of `REPO/scripts/plateau_all_gap_sharing/`, in full: `KernelAudit.lean` (82 lines),
  `TheoremStatements.lean` (8), `check_outputs.py` (527), `expected_theorem_statements.txt` (86),
  `verify_plateau_all_gap_sharing.sh` (513).
Nothing else under `scripts/`, nothing else under `docs/` beyond rule 8. No search over the Lean sources is needed.

### D4 The five files (exact names) and the ONLY permitted differences from the model
| new file | its model |
|---|---|
| `KernelAudit.lean` | `KernelAudit.lean` |
| `TheoremStatements.lean` | `TheoremStatements.lean` |
| `check_outputs.py` | `check_outputs.py` |
| `expected_theorem_statements.txt` | `expected_theorem_statements.txt` (content: see D5) |
| `verify_plateau_north_edge_history.sh` | `verify_plateau_all_gap_sharing.sh` |

Make the four program files from the model's BYTES by a script of yours (`A/make_driver.py`) that applies exact
textual replacements, each with the number of times it must apply asserted, and writes each new file once. The
permitted differences, all of them:
- (a) the names: `PlateauAllGapSharing` → `PlateauNorthEdgeHistory` (so the local name `inPlateauAllGapSharing` of
  `KernelAudit.lean` becomes `inPlateauNorthEdgeHistory`); `plateau_all_gap_sharing` → `plateau_north_edge_history`
  (the tag of the stream and of the table, the output file names
  `plateau_north_edge_history_kernel_identities.txt`, `..._kernel_axiom_audit.txt`, `..._kernel_declarations.txt`,
  `..._theorem_statements.txt`, the folder, the script name, the refusal and PASS prefixes
  `verify_plateau_north_edge_history: ...`); the words `all-gap-sharing` → `north-edge-history` in messages (so:
  `Proof-source scan passed for M plateau north-edge-history Lean modules and D driver files.`);
- (b) the modules: `VisitCriterion` → `ColumnHistory` and `NextLapSharing` → `GapThreeCriterion`: in
  `KernelAudit.lean` and `TheoremStatements.lean` the import lines (`ColumnHistory` first, then
  `GapThreeCriterion`); in `check_outputs.py` the summary line of the docstring that names the modules (the code
  prints the modules sorted: `ColumnHistory` before `GapThreeCriterion`, where the model's docstring has
  `NextLapSharing n1, VisitCriterion n2`); in the shell script the header and the ONE `lake build` command that
  names the two modules (the model's line 491), which becomes `lake build
  TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory
  TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion` on one line. The loop of the shell script that
  compiles every `*.lean` file of the module directory in sorted order (the model's lines 494 to 499) is the
  model's code with the directory name of (a) and no other change;
- (c) the targets: the model's TWO target short names become these TWO, in this order (the order of D2 of the first
  brief): `topRight_cell_even_and_south_history_eq_north_history`,
  `topRight_cell_visit_iff_north_history_odd_of_gap_three` — in `check_outputs.py` the tuple `TARGET_NAMES` (the
  model's line 98) and the sentences of the docstring that name the targets (W4, the model's line 53); in the shell
  script the sentence of its header that names them (the model's line 108). The number of targets does not change.
  By my reading of the model's predecessors the checker's CODE takes every count from `TARGET_NAMES`: check that
  for THIS model, and tell me every place where the code itself holds the number two for the targets;
- (d) the descriptive text of the header comments and docstrings that names the milestone, the modules and the
  source of the mathematics: `the M2 milestone of 2026-12-10 on the north-edge history criterion at the shortest
  strict gap`, the modules `TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory` and `.GapThreeCriterion`,
  `which prove, for the top-right footprint cell c of a pair of odd returns u < v with equal blank return data,
  that the symbol of c at the return u is even and that the history labels at the return u of the south side of c
  and of the south side of its north neighbour are equal, and, at the gap v = u + rho + 3, that the lap u + rho
  visits a cell of the base curve of the south side of c exactly when the history label at the return u of the
  south side of the north neighbour of c is 1 (the statements (F1) and (F2) of section 6 of
  docs/m2_strict_gap_visit_forcing_audit.md)` (keep a file ASCII where the model's file is ASCII); where the model
  says a helper or passage is `taken unchanged from` an earlier driver (the model's `KernelAudit.lean`, line 8),
  say that it is taken unchanged from `scripts/plateau_all_gap_sharing/`;
- (e) D5 below (`TheoremStatements.lean`: the two signatures, and its ONE comment line, which describes the two
  theorems in the words of (d)).
The destination guard of the shell script (its embedded Python program, the list of reserved names, the classes and
their order), the grammar of the stream and of the table, the three encoding helpers, the checks W1 to W11, the scan
lists and rules (i) to (iii), the exit statuses and the order of the script's steps are NOT touched. If something
else has to differ for the driver to be correct for these two modules and two targets, do not decide alone:
STOP-class (below). New files are created ONCE, mode 644, no executable bit.

For my review produce `A/driver_diff.txt`: for each of the four program files, `diff -u` of the model against the
new file (a plain `diff -u <model> <new>`, absolute paths; its exit status 1 is expected), and a table
`A/driver_replacements.txt` of every replacement your script applied: file, old text, new text, count, which of (a)
to (e) it is.

### D5 The signatures
`TheoremStatements.lean` imports the two modules and prints the TWO signatures, each as `set_option pp.proofs true
in` on one line and `#check @TurmiteLean.Highways.PlateauNorthEdgeHistory.<name>` on the next, in the order of (c),
under ONE comment line in the model's form. `expected_theorem_statements.txt` is the output of
`nice -n 19 lake env lean /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_north_edge_history/TheoremStatements.lean`,
byte for byte, written by a command's redirection into `A` and then copied ONCE into the new folder: it is produced
by Lean, never typed. Report it verbatim. (I compare it with my fixed targets myself.)

### Steps
0. Preflight, read-only: `date -u`; HEAD (`0145710d...`), branch; the status per rule 4 of the first brief
   (19 lines; nothing staged); `shasum -a 256` of the two modules (the digests of section 1; if one differs:
   STOP); `python3 --version`. Log the clock.
1. Read the five model files in full. Write `A/make_driver.py`, run it, produce the signatures and the expected
   file (D5), then `A/driver_diff.txt` and `A/driver_replacements.txt`.
2. Development run:
   `EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/neh/dev_evidence_1 nice -n 19 sh /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh`,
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
     `TurmiteLean.Highways.PlateauNorthEdgeHistory.extra_public` (W9);
   - C6 a record added consistently for a name outside the namespace, `TurmiteLean.Parity.extra_outside` (W9);
   - C7 one table row's module changed to `TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing` (W8);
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
   - C14 `scan` on six scratch copies of `ColumnHistory.lean` (given as modules, each beside an unchanged copy of
     `GapThreeCriterion.lean`), each with one inserted line: a comment containing the bare word that rule 10 of the
     first brief lists first; a tactic line `native_decide`; a line `set_option maxHeartbeats 400000 in`; a line
     `def extra : Nat := 0`; a third public theorem `theorem extra_public : True := True.intro`; a line
     `@[simp] private theorem extra_attr : True := True.intro` — each must fail; a seventh copy with a DOCSTRING
     line that begins with the word `instance` and nothing else changed — it must pass; and the
     third-public-theorem insertion once more in a copy of `GapThreeCriterion.lean` beside an unchanged
     `ColumnHistory.lean` — it must fail;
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
   - C18 `scan` on a scratch copy of `ColumnHistory.lean` to which a public theorem with the target short name of
     the OTHER module is added (`theorem topRight_cell_visit_iff_north_history_odd_of_gap_three : True :=
     True.intro`): report what the scan does (its rule (ii) allows either target name in either file) and say in
     your own words what, in the driver or in Lean, excludes two modules that both declare one target name.
   No control names a destination under `REPO/docs` (nothing of this phase touches `docs/`; the guard's `archive`
   and `reserved` classes are the model's unchanged code). A control that does not fail as required is a finding:
   tell me; do NOT change the checker or the guard to make it pass (they are the model's) unless the fault is in
   one of your replacements (a) to (e) — then fix the replacement, log it, rerun ALL controls.
5. State check, read-only: the status per rule 4 (expected one line more than in step 0:
   `?? scripts/plateau_north_edge_history/`); `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks
   diff --stat` empty; nothing staged; `shasum -a 256 -c` of `B/tracked.sha256` as in Phase 1 (11,732 lines ending
   `: OK`, 0 others); the two modules' digests again; a listing of `scripts/plateau_north_edge_history/` with
   lines, bytes, modes and sha256; listings of `scripts/plateau_all_gap_sharing/`,
   `scripts/plateau_first_contact_visit_count/`, `scripts/plateau_south_support_side/`,
   `scripts/plateau_lower_row_separation/`, `scripts/plateau_top_right_cell/` and `scripts/plateau_slide_failure/`
   (five names each, unchanged).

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
