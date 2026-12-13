# Brief — M2: last visit to the top-right cell and exclusion of two support arcs — Phase 2 (the focused driver and its controls)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/lvs_inputs_open/brief_lvs.md`) stays in force: its paths (`WT`, `ORIG`, `SP`, `A`, `OPEN`, `B`) and its rules 1
to 16 apply to every tool call of this phase, with the changes stated here. This brief is
`P2/brief_lvs_phase2.md`, where `P2` = `SP/lvs_inputs_phase2` (read-only). The commission
(`OPEN/commission_lvs.txt`) wins over every brief; tell me where they differ. Nothing here authorises a push, a tag,
an amend, a change of an existing file, a run of `scripts/verify_parity.sh` or of one of the seven inherited focused
drivers (`scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`,
`scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh`,
`scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh`,
`scripts/plateau_south_support_side/verify_plateau_south_support_side.sh`,
`scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh`,
`scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh`,
`scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh`), a file under `docs/`, staging, a commit,
or any network use. ONE tool call per message, as before. `ORIG` stays untouchable for you.

## 1. What stands
- **Phase 1 is received.** Your hand-back 1 (first line `PHASE 1 COMPLETE: both modules compiled; nothing staged`)
  arrived. My script audits of a copy of your record agree with your counts of messages with more than one tool call
  (2) and of commands with a second `cd` (0); they find no compaction mark, no tool input naming `ORIG`, Turmites,
  vant-hunts, `.codex` outside the worktree or `.claude`, no network command and no git mutation. ONE DIFFERENCE: my
  audit of relative repository paths flags one command, the one that made the new directory and placed
  `LastVisit.lean` (00:23:06 GMT on 2026-12-13). Its file operations use absolute paths, but the LOG TEXT it
  appends names your scratch file and the new module directory in relative form, which rule 1 covers; your
  hand-back says `none`. Count such a text from now on; nothing else follows from it. Your `possible breach 3`
  (two scripts of yours read the audit file to compare its lines with the module): I read rule 3 as allowing it (a
  read-only text comparison); it is not a breach.
- **Both modules were read in full by me.** My script checks of their documentation: the quotation `Check this
  argument.` occurs once in the commission; the cited lines of `ColumnHistory.lean` (208 to 216), `Parity/Lap.lean`
  (153 and 70), `Parity/Symbols.lean` (84) and `ShortestGap.lean` (259) hold what the modules say; every declaration
  named as inherited has a declaration line in the library file it is attributed to (41 names in `LastVisit.lean`,
  35 in `SupportArcs.lean`); the signature of A (module lines 267 to 280, without ` := by`) equals the audit's
  lines 124 to 137 line for line; your two re-proved private helpers equal the originals, statement and proof, line
  for line (11 and 37 lines; a script comparison, where your hand-back says you compared by eye). ONE CITATION IS
  WRONG: see D3b. An error of MINE: D2 of the first brief said `the audit's lines 125 to 137`; the statement begins
  at line 124, as rule 8 of that brief and your module say.
- **The two modules as handed back** (my display at 00:45:08 GMT on 2026-12-13):
  `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean`, 295 lines, 22,644 bytes, sha256
  `c049bbe4db88ad0778b0199a0bea2bc3422e2339517ec0d0900db92f9c51436c`;
  `TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean`, 269 lines, 18,523 bytes, sha256
  `82018dd2c37ce73b516a3eff8608ac8fb31a584cfccf89e7059a0586f04d894b`.
  State then: 2 status lines (the new module directory, the record), nothing staged, no tracked file changed, HEAD
  `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471` on the new branch.
- **My independent check, a development run** (the pinned exporter and nanoda on a fresh serial build of an
  isolated snapshot of these bytes, 00:45:17 to 00:50:06 GMT on 2026-12-13, while you ran nothing) passed with its
  controls: 191 modules built; 3,638 declarations checked with no errors; the read-back matched 3,638 records; the
  valid, ill-typed and forbidden-dependency fixtures behaved as expected; a proof-body mutation of each of the four
  public theorems was rejected. Its inventory by defining module finds 33 constants in the two modules, all
  theorems: 15 in `LastVisit` and 18 in `SupportArcs`; 29 carry a private name (14 of them generated `._proof_`
  constants: 6 and 8) and 4 are the public theorems. It equals your inventory by kernel name, kind, defining module
  and private flag (33 of 33). I tell you so that you can recognise a disagreement: if your driver's inventory
  differs from this, do not adjust anything to match — report the difference. My run of record follows on the
  final bytes, after your step 0b and while you run nothing.
- **My own conformance file** (13 examples, written without sight of yours) was run on these bytes (00:50:17 to
  00:50:18 GMT on 2026-12-13): exit status 0, no error and no warning; each of the four theorems prints the
  dependencies `propext`, `Classical.choice`, `Quot.sound`.
- **Another party's builds share this machine** (I saw Lake and Lean processes that are neither yours nor mine).
  Stop no process that you did not start, and look at processes, if you must, by your own process ids only.

## 2. The task of this phase
The commission: "Provide fresh focused verification material following the accepted north-edge milestone, including its archive guard, source scan, exact-signature and audit checks, and targeted controls."
and "Inventory every new proof-module constant, including private and generated declarations, by exact kernel identity, kind and defining module."
"Compare against an independent inventory of the compiled environment." and
"Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts."

You write the focused driver for the two new modules as FIVE NEW FILES in ONE NEW directory
`WT/scripts/plateau_last_visit_support_arcs/`, run it into scratch destinations and test it with controls in
scratch. The driver of the accepted north-edge milestone, `WT/scripts/plateau_north_edge_history/` (five files), is
the MODEL: the new driver is that driver, for two modules as before and FOUR public theorems where the model has
two (three in `LastVisit`, one in `SupportArcs`), and NOTHING ELSE about it changes. You do not run the model (its
run of record is a later phase), you create nothing under `docs/`, you change no existing file. (My reading of the
commission's `focused verification material` is that the driver which produces it is among the milestone's
additions under a new path of `scripts/`, as each of the seven inherited focused drivers has its own folder there;
I report this reading to the author as my decision.)

### D3b ONE documentation correction in `SupportArcs.lean`, before anything else (step 0b)
`SupportArcs.lean` cites the original of its second re-proved helper as lines 303 to 338 of
`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean`, in two places: the paragraph `**Proved again,
privately.**` of the module docstring and the one-line docstring of the private `onGamma_succ_xor_succ_succ`. By my
script comparison the original's statement and proof run from line 303 to line 339 (37 lines; its last line,
`    exact absurd hq (by decide)`, is line 339), and your copy equals those 37 lines exactly; the commission's own
citation is "ShortestGap.lean:303–338". Check the count yourself (Read the original's lines 300 to 341). If you
agree, change the two citations so that the module says what is true and names the commission's figure: in the
paragraph, `(its lines 303 to 339; the commission of this milestone cites 303–338)`; in the helper's docstring,
`lines 303 to 339`. Re-wrap only the lines you touch (no line of the paragraph longer than 120 characters); change
NOTHING else in either module — no statement, no proof, no other sentence. Use the Edit tool, one Edit per message.
If you do not agree, do not edit: tell me what you count. `LastVisit.lean` is not touched.
TD's hypothesis name `_huv` STAYS (my decision: the fixed proposition is the theorem's type, which is unchanged;
the alternative would be an artificial reference to the hypothesis). I report it to the author as my decision.

### Additional reading allowed in this phase (rule 8 extended; read-only)
- The five files of `WT/scripts/plateau_north_edge_history/`, in full: `KernelAudit.lean` (82 lines),
  `TheoremStatements.lean` (8), `check_outputs.py` (527), `expected_theorem_statements.txt` (85),
  `verify_plateau_north_edge_history.sh` (516).
Nothing else under `scripts/`, nothing else under `docs/` beyond rule 8. No search over the Lean sources is needed.

### D4 The five files (exact names) and the ONLY permitted differences from the model
| new file | its model |
|---|---|
| `KernelAudit.lean` | `KernelAudit.lean` |
| `TheoremStatements.lean` | `TheoremStatements.lean` |
| `check_outputs.py` | `check_outputs.py` |
| `expected_theorem_statements.txt` | `expected_theorem_statements.txt` (content: see D5) |
| `verify_plateau_last_visit_support_arcs.sh` | `verify_plateau_north_edge_history.sh` |

Make the four program files from the model's BYTES by a script of yours (`A/make_driver.py`) that applies exact
textual replacements, each with the number of times it must apply asserted, and writes each new file once. The
permitted differences, all of them:
- (a) the names: `PlateauNorthEdgeHistory` → `PlateauLastVisitSupportArcs` (so the local name
  `inPlateauNorthEdgeHistory` of `KernelAudit.lean`, if the model has it, becomes `inPlateauLastVisitSupportArcs`);
  `plateau_north_edge_history` → `plateau_last_visit_support_arcs` (the tag of the stream and of the table, the
  output file names `plateau_last_visit_support_arcs_kernel_identities.txt`, `..._kernel_axiom_audit.txt`,
  `..._kernel_declarations.txt`, `..._theorem_statements.txt`, the folder, the script name, the refusal and PASS
  prefixes `verify_plateau_last_visit_support_arcs: ...`); the words `north-edge-history` →
  `last-visit-support-arcs` in messages (so: `Proof-source scan passed for M plateau last-visit-support-arcs Lean
  modules and D driver files.`, if that is the model's sentence with its name);
- (b) the modules: `ColumnHistory` → `LastVisit` and `GapThreeCriterion` → `SupportArcs`: in `KernelAudit.lean` and
  `TheoremStatements.lean` the import lines (`LastVisit` first, then `SupportArcs`); in `check_outputs.py` the
  summary line of the docstring that names the modules (the code prints the modules sorted: `LastVisit` before
  `SupportArcs`); in the shell script the header and the ONE `lake build` command that names the two modules (the
  model's line 494), which becomes `lake build TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs` on one line. The loop of the shell
  script that compiles every `*.lean` file of the module directory in sorted order (the model's lines 497 to 505)
  is the model's code with the directory name of (a) and no other change;
- (c) the targets: the model's TWO target short names become these FOUR, in this order (the order of D2 of the
  first brief): `topRight_cell_north_history_eq_natParity_last_pass`, `topRight_cell_last_pass_exchanged`, `topRight_cell_side_history_eq_natParity_last_pass`, `not_both_entry_sides_support_of_gap_three` — in `check_outputs.py` the tuple `TARGET_NAMES` (the model's line
  98) and the sentences of the docstring that name or count the targets (W4, the model's line 53; rule (ii) and its
  summary, the model's lines 22 and 25; W10, the model's line 74; the two success lines that say `2 public
  theorems`, the model's lines 83 and 88); in the shell script the sentences of its header that name or count them
  (the model's lines 101, 110 to 112 and 114). By my reading of the model the checker's CODE takes every count from
  `TARGET_NAMES` (its lines 99, 204, 361, 435, 476 to 479, 496 and 503): check that, and tell me every place where the code itself holds
  the number two for the targets — if there is one, STOP-class (below): do not decide alone how to change code.
  Where a sentence counts the MODULES or the Lean driver files (`the two new modules`, `the two Lean driver files`,
  `the two characters @[`), the number stays two;
- (d) the descriptive text of the header comments and docstrings that names the milestone, the modules and the
  source of the mathematics: `the M2 milestone of 2026-12-12 on the last visit to the top-right cell and the
  exclusion of two support arcs`, the modules `TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit` and `.SupportArcs`, `which prove, for the top-right
  footprint cell c of a pair of odd returns u < v with equal blank return data, that some lap k < u visits c, no
  lap strictly between k and u visits c, and the history label at the return u of the south side of the north
  neighbour of c is the parity of k + 1; that every such lap k exchanges c; that the history label at the return u
  of every side of c is the parity of k + 1; and, at the gap v = u + rho + 3, that at no cell of the lattice both
  entry sides carry the label difference 1 (the lemma proposed at lines 124 to 137 of
  docs/m2_p3_north_edge_history_forcing_audit.md, two consequences derived on paper in its section 3, and an
  argument stated in the commission of this milestone)` (keep a file ASCII where the model's file is ASCII); where
  the model says a helper or passage is `taken unchanged from` an earlier driver (the model's `KernelAudit.lean`,
  line 8), say that it is taken unchanged from `scripts/plateau_north_edge_history/`;
- (e) D5 below (`TheoremStatements.lean`: the four signatures, and its ONE comment line, which describes the four
  theorems in the words of (d)).
The destination guard of the shell script (its embedded Python program, the list of reserved names, the classes and
their order), the grammar of the stream and of the table, the three encoding helpers, the checks W1 to W11, the
scan lists and rules (i) to (iii), the exit statuses and the order of the script's steps are NOT touched. If
something else has to differ for the driver to be correct for these two modules and four targets, do not decide
alone: STOP-class (below). New files are created ONCE, mode 644, no executable bit.

For my review produce `A/driver_diff.txt`: for each of the four program files, `diff -u` of the model against the
new file (a plain `diff -u <model> <new>`, absolute paths; its exit status 1 is expected), and a table
`A/driver_replacements.txt` of every replacement your script applied: file, old text, new text, count, which of (a)
to (e) it is.

### D5 The signatures
`TheoremStatements.lean` imports the two modules and prints the FOUR signatures, each as `set_option pp.proofs true
in` on one line and `#check @TurmiteLean.Highways.PlateauLastVisitSupportArcs.<name>` on the next, in the order of (c), under ONE comment line in the model's
form. `expected_theorem_statements.txt` is the output of
`nice -n 19 lake env lean /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/scripts/plateau_last_visit_support_arcs/TheoremStatements.lean`,
byte for byte, written by a command's redirection into `A` and then copied ONCE into the new folder: it is produced
by Lean, never typed. Report it verbatim. (I compare it with my fixed targets myself.)

### Steps
0. Preflight, read-only: `date -u`; HEAD (`a3d09ee7...`), branch; the status (expected 2 lines: the record and the
   new module directory; nothing staged); `shasum -a 256` of the two modules (the digests of section 1; if one
   differs: STOP); `python3 --version`. Log the clock.
0b. The documentation correction of D3b. Then: `nice -n 19 lake build TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs` and
   `nice -n 19 lake env lean` on the file (outputs under new names in `A`; no warning expected); your conformance
   file `A/conform_2.lean` again (its output must be byte-identical to `A/conform_2_out.txt`: say whether it is);
   your inventory again (33 constants expected, the same names); your scan again; `diff` of the module before and
   after the edit (keep a copy of the old bytes in `A` BEFORE you edit) showing that only the lines of the two
   citations changed. Record the new sha256, lines and bytes of `SupportArcs.lean`. FROM THEN ON BOTH MODULES ARE
   FROZEN: no further edit of either in this or a later phase without my word. `LastVisit.lean` keeps the digest
   of section 1.
1. Read the five model files in full. Write `A/make_driver.py`, run it, produce the signatures and the expected
   file (D5), then `A/driver_diff.txt` and `A/driver_replacements.txt`.
2. Development run:
   `EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/lvs/dev_evidence_1 nice -n 19 sh /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh`,
   the command itself redirecting standard output and standard error into `A/dev_run_1.txt`, with the exit status
   and `date -u` appended by the same command line; BACKGROUND option if it may exceed two minutes (rule 9; another
   party's builds share this machine, so allow for slow runs). Inside the driver's own files repository-relative
   paths are right (the script runs from the repository root, as its model does); YOUR command that starts it
   begins with the one `cd` of rule 1 and names the script and the destination by absolute paths. A failed run gets
   a new destination name (`dev_evidence_2`, ...): log each in `A/failures.txt`. Keep every run's output.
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
     consistent (W4) — once for EACH of the four targets (four invocations);
   - C5 a record added, consistently in all three files, for a fifth public name `TurmiteLean.Highways.PlateauLastVisitSupportArcs.extra_public` (W9);
   - C6 a record added consistently for a name outside the namespace, `TurmiteLean.Parity.extra_outside` (W9);
   - C7 one table row's module changed to `TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion` (W8);
   - C8 one table row's kind changed to `opaque` (W9);
   - C9 the table's row order swapped for two rows (W7);
   - C10 the signatures file with ONE of its four blocks removed (once for each: four invocations), and separately
     with a fifth block appended, and separately with two neighbouring blocks in the opposite order (W10);
   - C11 the signatures file with ONE byte changed inside a block, once for each of the four blocks (W11), and
     separately the checker run from a scratch copy of the driver folder whose `expected_theorem_statements.txt`
     is missing (W11; a copy of the folder under `A/controls/`, never the folder in the repository);
   - C12 `MODULE_SOURCE_DIR` pointing at a scratch directory that holds a third file `Extra.lean` beside copies of
     the two modules (W8, the converse), and separately at a scratch directory that holds a copy of ONE of the two
     modules only (W8; once for each module: two invocations);
   - C13 `scan` on the two genuine modules (as modules) and the two driver files (as drivers) passes;
   - C14 `scan` on six scratch copies of `LastVisit.lean` (given as modules, each beside an unchanged copy of
     `SupportArcs.lean`), each with one inserted line: a comment containing the bare word that rule 10 of the
     first brief lists first; a tactic line `native_decide`; a line `set_option maxHeartbeats 400000 in`; a line
     `def extra : Nat := 0`; a fifth public theorem `theorem extra_public : True := True.intro`; a line
     `@[simp] private theorem extra_attr : True := True.intro` — each must fail; a seventh copy with a DOCSTRING
     line that begins with the word `instance` and nothing else changed — it must pass; and the
     additional-public-theorem insertion once more in a copy of `SupportArcs.lean` beside an unchanged
     `LastVisit.lean` — it must fail;
   - C15 the shell script run a second time with the SAME destination as a successful development run: status 2,
     class `exists`, nothing changed in that destination (compare a listing with sizes and digests before and
     after), no Lean or Lake process started (the output shows none of the later steps' lines);
   - C16 the shell script with a destination INSIDE a successful development destination
     (`.../dev_evidence_1/nested`): status 2, class `marker`, nothing created;
   - C17 a module set that declares only THREE of the four targets publicly, in THREE parts, each once for each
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
   - C18 `scan` on a scratch copy of `LastVisit.lean` to which a public theorem with the target short name of the
     OTHER module is added (`theorem not_both_entry_sides_support_of_gap_three : True := True.intro`): report what the scan does (its rule (ii) allows
     each target name in either file) and say in your own words what, in the driver or in Lean, excludes two
     modules that both declare one target name.
   No control names a destination under `WT/docs` (nothing of this phase touches `docs/`; the guard's `archive`
   and `reserved` classes are the model's unchanged code). A control that does not fail as required is a finding:
   tell me; do NOT change the checker or the guard to make it pass (they are the model's) unless the fault is in
   one of your replacements (a) to (e) — then fix the replacement, log it, rerun ALL controls.
5. State check, read-only: the status (expected one line more than in step 0:
   `?? scripts/plateau_last_visit_support_arcs/`); `git -C /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean --no-optional-locks diff --stat` empty; nothing
   staged; `shasum -a 256 -c` of `B/tracked.sha256` as in Phase 1 (12,380 lines ending `: OK`, 0 others); the two
   modules' digests again (`LastVisit.lean` as in section 1, `SupportArcs.lean` as recorded in step 0b); a listing of `scripts/plateau_last_visit_support_arcs/` with lines, bytes, modes and
   sha256; listings of the seven inherited focused driver folders `scripts/plateau_north_edge_history/`,
   `scripts/plateau_all_gap_sharing/`, `scripts/plateau_first_contact_visit_count/`,
   `scripts/plateau_south_support_side/`, `scripts/plateau_lower_row_separation/`,
   `scripts/plateau_top_right_cell/` and `scripts/plateau_slide_failure/` (names only; unchanged by the hash check).

### STOP conditions of this phase (first line `STOPPED: ...`)
Rule 12 (a harness refusal: stop at once, no retry in any form). A module's digest differs from the one expected at
that step. After the edit of step 0b a build, your conformance output or your inventory differs from before in
anything but the two citations. The inventory shows a
record that W9 cannot classify (do not widen W9: tell me the record). The driver cannot be correct with the
permitted differences (a) to (e) alone (say which further difference, where and why; propose). Anything would
require changing an existing file.

## Hand-back 2 (your final message; concise, by item)
First line `PHASE 2 COMPLETE: focused driver written; controls run; nothing under docs; nothing staged` or
`STOPPED: ...`. Then: step 0b (what you counted, the exact old and new text of the two citations, the diff's
line numbers, the build and conformance results, the new digest, lines and bytes of `SupportArcs.lean`); the five
files (lines, bytes, sha256, mode); the number of replacements per file and per class
(a) to (e), and every difference you made that is not plainly one of them; the expected statements file verbatim;
the development runs (how many, which passed, times with their dates, the final run's complete standard output
verbatim if it is short); the five outputs of the final development run (bytes, sha256); the inventory of step 3 in
full; the controls as a table (control, what was changed, exit status, first diagnostic line, as required or not);
the state check; what the driver does NOT establish, in your own words; every failure, rerun, breach and harness
display with its dated clock reading — count your messages with more than one tool call, your commands with a
relative repository path and your commands with a second `cd` before you write a number; whether your context was
compacted; what you did NOT do.
