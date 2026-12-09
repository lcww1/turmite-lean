# Brief — M2: first-contact visit counts and sharing at v = u + ρ + 3 — Phase 2 (the focused driver and its controls)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/fcv_inputs_open/brief_fcv.md`) stays in force: its paths (`REPO`, `SP`, `A`, `OPEN`, `B`) and its rules 1 to 16
apply to every tool call of this phase, with the changes stated here. This brief is `P2/brief_fcv_phase2.md`, where
`P2` = `SP/fcv_inputs_phase2` (read-only). The commission (`OPEN/commission_fcv.txt`) wins over every brief; tell me
where they differ. Nothing here authorises a push, a tag, an amend, a change of an existing file, a run of
`scripts/verify_parity.sh` or of one of the four inherited focused drivers
(`scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`,
`scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh`,
`scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh`,
`scripts/plateau_south_support_side/verify_plateau_south_support_side.sh`), a file under `docs/`, staging, a commit,
or any network use. ONE tool call per message, as before.

## 1. What stands
- **Phase 1 is received.** So are Phases 1b and 1c: the eight public theorems are proved with the statements that were fixed before the first brief, and the docstring corrections are accepted (by my own diffs against your saved copies every changed line lies inside a module docstring).
- **The two modules are FROZEN** (digests re-displayed by me at 17:36:35 GMT):
  `TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean`, 443 lines, 28193 bytes, sha256
  `778ca1abb9b8296e2a8cff497147a3cbdce9212cf9d1e8b9460e093ebf59af24`;
  `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean`, 505 lines, 35756 bytes, sha256
  `54ed2379627457b7e85eff0373b5eb40083395feb546a5d4f342c8f503fb4731`.
  Do not edit them. If you now see a reason to change one, STOP and say so (my independent check has run on these
  bytes).
- State by my check at 17:36:21 GMT: 19 status entries (the author's 17, the record, the new module
  directory), nothing staged, no tracked file changed, all 10,510 tracked and 9,778 archive files of the baseline
  lists unchanged, the author-owned untracked list unchanged by count and digest.
- My independent check (the pinned exporter and nanoda on a fresh serial build of an isolated snapshot of these
  bytes, 17:33:18 to 17:36:07 GMT, while you ran nothing) passed with its controls: 3605 declarations checked
  with no errors. Its inventory by defining module finds 64 constants in the two modules, all theorems:
  VisitCount 42 and ShortestGap 22, 42 of the 64 with private names. I tell you so that you can recognise a disagreement: if your driver's inventory differs from this,
  do not adjust anything to match — report the difference.
- My own conformance file (written without sight of yours) was run on the frozen bytes (17:33:05 to 17:33:07 GMT): exit
  status 0, no line with error, warning or sorry, all sixteen printed types equal to the printed targets, and each of the eight theorems printing [propext, Classical.choice, Quot.sound].

## 2. The task of this phase
The commission: "Add fresh sibling proof-module paths, the verbatim commission, one report and focused evidence. Keep the new public statements usable independently of the paper chronology. Build each new module explicitly and run the repository build serially on the M2. Check the contracts with separately written Lean examples, including the prescribed c★ from topRight_cell_ne_first_contact. Capture the elaborated signatures. Inventory every new proof-module constant by defining module and exact kernel identity, including private and generated names. Compare against an independent inventory from the compiled environment."
and "Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts."

You write the focused driver for the two new modules as FIVE NEW FILES in ONE NEW directory
`REPO/scripts/plateau_first_contact_visit_count/`, run it into scratch destinations and test it with controls in
scratch. The driver of the previous Lean milestone, `REPO/scripts/plateau_south_support_side/` (five files), is the
MODEL: the new driver is that driver for two modules as before, with EIGHT public theorems instead of two (five in
`VisitCount`, three in `ShortestGap`), and NOTHING ELSE about it changes. You do not run the model (its run of record
is a later phase), you create nothing under `docs/`, you change no existing file. (My reading of the commission's
"focused evidence" is that the driver which produces it is among the milestone's additions under a new path of
`scripts/`, as each of the four inherited focused drivers has its own folder there; I report this reading to the
author as my decision.)

### Additional reading allowed in this phase (rule 8 extended; read-only)
- The five files of `REPO/scripts/plateau_south_support_side/`, in full: `KernelAudit.lean` (82 lines),
  `TheoremStatements.lean` (8), `check_outputs.py` (527), `expected_theorem_statements.txt` (80),
  `verify_plateau_south_support_side.sh` (511).
Nothing else under `scripts/`, nothing else under `docs/` beyond rule 8. No search over the Lean sources is needed.

### D4 The five files (exact names) and the ONLY permitted differences from the model
| new file | its model |
|---|---|
| `KernelAudit.lean` | `KernelAudit.lean` |
| `TheoremStatements.lean` | `TheoremStatements.lean` |
| `check_outputs.py` | `check_outputs.py` |
| `expected_theorem_statements.txt` | `expected_theorem_statements.txt` (content: see D5) |
| `verify_plateau_first_contact_visit_count.sh` | `verify_plateau_south_support_side.sh` |

Make the four program files from the model's BYTES by a script of yours (`A/make_driver.py`) that applies exact
textual replacements, each with the number of times it must apply asserted, and writes each new file once. The
permitted differences, all of them:
- (a) the names: `PlateauSouthSupportSide` → `PlateauFirstContactVisitCount`; `plateau_south_support_side` →
  `plateau_first_contact_visit_count` (the tag of the stream and of the table, the output file names
  `plateau_first_contact_visit_count_kernel_identities.txt`, `..._kernel_axiom_audit.txt`,
  `..._kernel_declarations.txt`, `..._theorem_statements.txt`, the folder, the script name, the refusal and PASS
  prefixes `verify_plateau_first_contact_visit_count: ...`); the words `south-support-side` →
  `first-contact-visit-count` in messages (so: `Proof-source scan passed for M plateau first-contact-visit-count
  Lean modules and D driver files.`);
- (b) the modules: `SouthSide` → `VisitCount` and `SharedBaseCurve` → `ShortestGap`: in `KernelAudit.lean` and
  `TheoremStatements.lean` the two import lines (`VisitCount` first, then `ShortestGap`); in `check_outputs.py` the
  summary line of the docstring (`Declarations by defining module: ShortestGap n1, VisitCount n2.` — the code
  prints the modules sorted); in the shell script the header (its lines 2 to 5) and its line 489, which becomes ONE
  command `lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount
  TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` on one line. The loop of the shell script that
  compiles every `*.lean` file of the module directory in sorted order (its line 492) is the model's unchanged code;
- (c) the targets: the TWO target short names become these EIGHT, in this order (the order of D2 of the first
  brief): `firstContact_later_visits_pos`, `firstContact_later_visits_mod_four`,
  `firstContact_four_le_later_visits_of_not_exchanged`, `firstContact_exchanged_of_gap_three`,
  `firstContact_later_counts_of_gap_four_of_not_exchanged`, `topRight_cell_shares_iff_onGamma_succ`,
  `topRight_cell_not_shares_iff_onGamma_succ_succ`, `topRight_cell_onGamma_succ_xor_succ_succ` — in
  `check_outputs.py` the tuple `TARGET_NAMES` (its line 98) and the sentences of the docstring that state the number
  or the names of the targets (the scan's rule (ii) at line 22, the sentence at line 25, W4 at line 53, W10 at line
  74, the two success lines that say `2 public theorems`, lines 83 and 88); in the shell script the sentences of its header that
  state the number or the names (lines 97 and 106 to 110). By my reading the checker's CODE takes every count from
  `TARGET_NAMES` (its lines 99, 204, 361, 435 and 476 to 479): check that, and tell me every place where the code
  itself holds the number two for the targets;
- (d) the descriptive text of the header comments and docstrings that names the milestone, the modules and the source
  of the mathematics: "the M2 milestone of 2026-12-09", the modules
  `TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount` and `.ShortestGap`, "which prove the visit-count
  law of a first-contact cell, two short-gap consequences of it, and the sharing equivalence at v = u + rho + 3 with
  its complementary statement and the exclusive alternatives (the count law and the equivalence are paper deductions
  in section 6 of docs/m2_larger_gap_first_contact_shared_curve_audit.md)" (keep a file ASCII where the model's file
  is ASCII; do not write that section 6 states the two short-gap consequences: it does not state them in this form); where the model says a helper or passage is "taken unchanged from" an earlier driver,
  say that it is taken unchanged from `scripts/plateau_south_support_side/`;
- (e) D5 below (`TheoremStatements.lean`: the eight signatures).
The destination guard of the shell script (its embedded Python program, the list of reserved names, the classes and
their order), the grammar of the stream and of the table, the three encoding helpers, the checks W1 to W11, the scan
lists and rules (i) to (iii), the exit statuses and the order of the script's steps are NOT touched. If something
else has to differ for the driver to be correct for two modules and eight targets, do not decide alone: STOP-class
(below). New files are created ONCE, mode 644, no executable bit.

For my review produce `A/driver_diff.txt`: for each of the four program files, `diff -u` of the model against the
new file (a plain `diff -u <model> <new>`, absolute paths; its exit status 1 is expected), and a table
`A/driver_replacements.txt` of every replacement your script applied: file, old text, new text, count, which of (a)
to (e) it is.

### D5 The signatures
`TheoremStatements.lean` imports the two modules and prints the EIGHT signatures, each as `set_option pp.proofs true
in` on one line and `#check @TurmiteLean.Highways.PlateauFirstContactVisitCount.<name>` on the next, in the order of
(c), under ONE comment line in the model's form. `expected_theorem_statements.txt` is the output of
`nice -n 19 lake env lean /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_first_contact_visit_count/TheoremStatements.lean`,
byte for byte, written by a command's redirection into `A` and then copied ONCE into the new folder: it is produced
by Lean, never typed. Report it verbatim. (I compare it with my fixed targets myself.)

### Steps
0. Preflight, read-only: `date -u`; HEAD (`91357a8b...`), branch; the status per rule 4 of the first brief
   (19 lines; nothing staged); `shasum -a 256` of the two modules (the digests of section 1; if one differs:
   STOP); `python3 --version`. Log the clock.
1. Read the five model files in full. Write `A/make_driver.py`, run it, produce the signatures and the expected
   file (D5), then `A/driver_diff.txt` and `A/driver_replacements.txt`.
2. Development run:
   `EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/fcv/dev_evidence_1 nice -n 19 sh /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh`,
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
     consistent (W4) — once for EACH of the eight targets (eight invocations);
   - C5 a record added, consistently in all three files, for a ninth public name
     `TurmiteLean.Highways.PlateauFirstContactVisitCount.extra_public` (W9);
   - C6 a record added consistently for a name outside the namespace, `TurmiteLean.Parity.extra_outside` (W9);
   - C7 one table row's module changed to `TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve` (W8);
   - C8 one table row's kind changed to `opaque` (W9);
   - C9 the table's row order swapped for two rows (W7);
   - C10 the signatures file with ONE of its eight blocks removed (once for each: eight invocations), and
     separately with a ninth block appended, and separately with two neighbouring blocks in the opposite order
     (once for the fifth and sixth, which lie in different modules, and once for the first and second) (W10);
   - C11 the signatures file with ONE byte changed inside a block, once for each of the eight blocks (W11), and
     separately the checker run from a scratch copy of the driver folder whose `expected_theorem_statements.txt`
     is missing (W11; a copy of the folder under `A/controls/`, never the folder in the repository);
   - C12 `MODULE_SOURCE_DIR` pointing at a scratch directory that holds a third file `Extra.lean` beside copies of
     the two modules (W8, the converse), and separately at a scratch directory that holds a copy of ONE of the two
     modules only (W8; once for each module: two invocations);
   - C13 `scan` on the two genuine modules (as modules) and the two driver files (as drivers) passes;
   - C14 `scan` on six scratch copies of `VisitCount.lean` (given as modules, each beside an unchanged copy of
     `ShortestGap.lean`), each with one inserted line: a comment containing the bare word that rule 10 of the first
     brief lists first; a tactic line `native_decide`; a line `set_option maxHeartbeats 400000 in`; a line
     `def extra : Nat := 0`; a ninth public theorem `theorem extra_public : True := True.intro`; a line
     `@[simp] private theorem extra_attr : True := True.intro` — each must fail; a seventh copy with a DOCSTRING
     line that begins with the word `instance` and nothing else changed — it must pass; and the ninth-public-theorem
     insertion once more in a copy of `ShortestGap.lean` beside an unchanged `VisitCount.lean` — it must fail;
   - C15 the shell script run a second time with the SAME destination as a successful development run: status 2,
     class `exists`, nothing changed in that destination (compare a listing with sizes and digests before and
     after), no Lean or Lake process started (the output shows none of the later steps' lines);
   - C16 the shell script with a destination INSIDE a successful development destination
     (`.../dev_evidence_1/nested`): status 2, class `marker`, nothing created;
   - C17 `scan` on a scratch copy of a module in which ONE public theorem is made `private`, once for a theorem of
     each module (the scan itself may pass: report what it does), and `check` on a development copy from which that
     theorem's signature block is absent — say which check catches a module set that declares only seven of the
     eight targets;
   - C18 `scan` on a scratch copy of `VisitCount.lean` to which a public theorem with a target short name of the
     OTHER module is added (`theorem topRight_cell_shares_iff_onGamma_succ : True := True.intro`): report what the
     scan does (its rule (ii) allows any target name in either file) and say in your own words what, in the driver
     or in Lean, excludes two modules that both declare one target name.
   No control names a destination under `REPO/docs` (nothing of this phase touches `docs/`; the guard's `archive`
   and `reserved` classes are the model's unchanged code). A control that does not fail as required is a finding:
   tell me; do NOT change the checker or the guard to make it pass (they are the model's) unless the fault is in
   one of your replacements (a) to (e) — then fix the replacement, log it, rerun ALL controls.
5. State check, read-only: the status per rule 4 (expected one line more than in step 0:
   `?? scripts/plateau_first_contact_visit_count/`); `git -C /Users/liamwelsh/Claude/turmite-lean
   --no-optional-locks diff --stat` empty; nothing staged; `shasum -a 256 -c` of `B/tracked.sha256` as in Phase 1
   (10,510 lines ending `: OK`, 0 others); the two modules' digests again; a listing of
   `scripts/plateau_first_contact_visit_count/` with lines, bytes, modes and sha256; listings of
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
