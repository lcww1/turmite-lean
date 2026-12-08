# Brief — M2: the south support side and a shared base curve — Phase 2 (the focused driver and its controls)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/ssc_inputs_open/brief_ssc.md`) stays in force: its paths (`REPO`, `SP`, `A`, `OPEN`, `B`) and its rules 1 to 16
apply to every tool call of this phase, with the changes stated here. This brief is `P2/brief_ssc_phase2.md`, where
`P2` = `SP/ssc_inputs_phase2` (read-only). The commission (`OPEN/commission_ssc.txt`) wins over every brief; tell me
where they differ. Nothing here authorises a push, a tag, an amend, a change of an existing file, a run of
`scripts/verify_parity.sh`, of `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`, of
`scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` or of
`scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh`, a file under `docs/`, staging, a
commit, or any network use. ONE tool call per message, as before.

## 1. What stands
- **Phase 1b is received.** F1 is corrected as permitted: my `diff` of my kept copy against the module shows lines
  66 to 69 only, and the paragraph with white space collapsed equals the first version with exactly the two stated
  replacements. Your two whole-file `cmp` differences are your own start and end lines, as you say; accepted. My
  script audit of your record from my send stamp counts 20 tool calls (Bash 16, Edit 1, Read 2 and your hand-back
  call), no message with more than one tool call, no error-flagged result, no command without the leading `cd` or
  with a second one, 6 commands with `lake` or `lean` as a command word, no git mutation, no network command, no
  command naming a repository path in relative form, no compaction mark.
- **The two modules are FROZEN** (digests re-displayed by me at 23:55:44 GMT):
  `TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean`, 377 lines, 25,460 bytes, sha256
  `5e921324ef222e50ef35f939b6cf30b7e49bdcc69edd2f2dc2b91e071907319f`;
  `TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean`, 257 lines, 17,838 bytes, sha256
  `f8cfb56fc9375919c5c6d44d624fe1e7015860f03d6ad7f0a9999e9f09f56d22`.
  Do not edit them. If you now see a reason to change one, STOP and say so (my independent check has run on these
  bytes).
- State by my check at 23:55:51 GMT: 19 status entries (the author's 17, the record, the new module
  directory), nothing staged, no tracked file changed, all 9,982 tracked and 9,261 archive files of the baseline
  lists unchanged, the author-owned untracked list unchanged by count and digest.
- My independent check (the pinned exporter and nanoda on a fresh serial build of an isolated snapshot of these
  bytes, 23:56:30 to 23:59:22 GMT, while you ran nothing) passed with its controls: 3,514 declarations checked
  with no errors. Its inventory by defining module finds 39 constants in the two modules, all theorems:
  27 in `SouthSide` (your public theorem, 16 private helpers, 10 generated auxiliaries of private helpers) and 12 in
  `SharedBaseCurve` (your public theorem, 7 private helpers, 3 generated auxiliaries of private helpers and the 1
  auxiliary `topRight_cell_shared_base_curve._proof_1_1` under the public theorem's name); my 39 export roots are,
  as a set, the 39 names of your own inventory output of Phase 1b. I tell you so that you can recognise a
  disagreement: if your driver's inventory differs from this, do not adjust anything to match — report the
  difference.
- My conformance file was run again on the frozen bytes (23:56:03 to 23:56:07 GMT): exit status 0, its output
  byte-identical to the first run's.

## 2. The task of this phase
The commission: "Use fresh sibling module paths, a verbatim record of this commission, one proof report and focused
evidence. Build each new proof module explicitly and run the repository build serially on the M2. Capture the
elaborated public types and independent contract examples. Follow the focused verification at 1084a422. Inventory
every new proof-module declaration by defining module and exact kernel identity, including private and generated
constants." and "Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts."

You write the focused driver for the two new modules as FIVE NEW FILES in ONE NEW directory
`REPO/scripts/plateau_south_support_side/`, run it into scratch destinations and test it with controls in scratch.
The driver of the previous Lean milestone, `REPO/scripts/plateau_lower_row_separation/` (five files; "the focused
verification at 1084a422"), is the MODEL: the new driver is that driver for TWO modules instead of one, with two
public theorems as before (now one per module), and NOTHING ELSE about it changes. You do not run the model (its run
of record is a later phase), you create nothing under `docs/`, you change no existing file. (My reading of the
commission's "focused evidence" is that the driver which produces it is among the milestone's additions under a new
path of `scripts/`, as in the three earlier Lean milestones; I report this reading to the author as my decision.)

### Additional reading allowed in this phase (rule 8 extended; read-only)
- The five files of `REPO/scripts/plateau_lower_row_separation/`, in full: `KernelAudit.lean` (81 lines),
  `TheoremStatements.lean` (7), `check_outputs.py` (527), `expected_theorem_statements.txt` (43),
  `verify_plateau_lower_row_separation.sh` (510).
- Of `REPO/scripts/plateau_slide_failure/` (a driver of the same family for TWO modules and three targets): the files
  `KernelAudit.lean`, `TheoremStatements.lean`, `check_outputs.py` and `verify_plateau_slide_failure.sh`, ONLY to take
  over, word for word, its forms for TWO modules where the model has the form for one (see (b)).
- `REPO/docs/m2_lower_row_separation_equality_case_report.md`, its section 7.3 only ("The focused driver", lines 538
  to 570).
Nothing else under `scripts/`, nothing else under `docs/` beyond rule 8. No search over the Lean sources is needed.

### D4 The five files (exact names) and the ONLY permitted differences from the model
| new file | its model |
|---|---|
| `KernelAudit.lean` | `KernelAudit.lean` |
| `TheoremStatements.lean` | `TheoremStatements.lean` |
| `check_outputs.py` | `check_outputs.py` |
| `expected_theorem_statements.txt` | `expected_theorem_statements.txt` (content: see D5) |
| `verify_plateau_south_support_side.sh` | `verify_plateau_lower_row_separation.sh` |

Make the four program files from the model's BYTES by a script of yours (`A/make_driver.py`) that applies exact
textual replacements, each with the number of times it must apply asserted, and writes each new file once. The
permitted differences, all of them:
- (a) the names: `PlateauLowerRowSeparation` → `PlateauSouthSupportSide`; `plateau_lower_row_separation` →
  `plateau_south_support_side` (the tag of the stream and of the table, the output file names
  `plateau_south_support_side_kernel_identities.txt`, `..._kernel_axiom_audit.txt`, `..._kernel_declarations.txt`,
  `..._theorem_statements.txt`, the folder, the script name, the refusal and PASS prefixes
  `verify_plateau_south_support_side: ...`); the words `lower-row-separation` → `south-support-side` in messages
  (so: `Proof-source scan passed for M plateau south-support-side Lean modules and D driver files.`);
- (b) the modules: the ONE module `TopRightCell` becomes the TWO modules `SouthSide` and `SharedBaseCurve`. I compared
  the two drivers of this family after neutralising their names: the one-module model and the two-module driver
  `scripts/plateau_slide_failure/` differ, apart from the targets, ONLY in these places, and these are the places of
  (b): in `KernelAudit.lean` and `TheoremStatements.lean` the import (two import lines, `SouthSide` first, then
  `SharedBaseCurve`); in `check_outputs.py` the two sentences of the docstring "So the module declares theorems only, ..." and "(the module
  holds no character literal)" (the two-module driver's wording: "So the two modules declare theorems only, and no
  public theorem other than the two targets." and "(the two modules hold no character literal)") and the summary
  line of the docstring (`Declarations by defining module: SharedBaseCurve n1, SouthSide n2.` — the code prints the
  modules sorted); in the shell script the header lines 2 to 4, the sentences of its lines 91, 101 and 105 to 106
  (the two-module driver's wording: "builds the two new modules", "the two new modules build and compile; their
  sources hold no forbidden ...", "the module sources declare no public theorem other than these two") and line 488,
  which becomes ONE command `lake build TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide
  TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve` on one line. The loop of the shell script that
  compiles every `*.lean` file of the module directory in sorted order (its line 491) is the model's unchanged code;
- (c) the targets: the two target short names become `topRight_cell_south_support_side` and
  `topRight_cell_shared_base_curve`, in this order (the scan's rule (ii), W4, W9 (a), W10 with exactly two signature
  blocks, W11; the sentence of the shell script's lines 105 to 106 that names them);
- (d) the descriptive text of the header comments and docstrings that names the milestone, the modules and the source
  of the mathematics: "the M2 milestone of 2026-12-06", the modules
  `TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide` and `.SharedBaseCurve`, "which formalise the label 1 at
  the south side of a prescribed top-right footprint cell and the shared-curve corollary at v = u + rho + 2 of
  section 5 of `docs/m2_lower_row_separation_equality_case_report.md`" (keep a file ASCII where the model's file is
  ASCII); where the model says a helper or passage is "taken unchanged from" an earlier driver, say that it is taken
  unchanged from `scripts/plateau_lower_row_separation/`;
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
in` on one line and `#check @TurmiteLean.Highways.PlateauSouthSupportSide.<name>` on the next, in the order of (c),
under ONE comment line in the model's form. `expected_theorem_statements.txt` is the output of
`nice -n 19 lake env lean /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_south_support_side/TheoremStatements.lean`,
byte for byte, written by a command's redirection into `A` and then copied ONCE into the new folder: it is produced
by Lean, never typed. Report it verbatim. (I compare it with my fixed targets myself.)

### Steps
0. Preflight, read-only: `date -u`; HEAD (`1084a422...`), branch; the status per rule 4 of the first brief
   (19 lines; nothing staged); `shasum -a 256` of the two modules (the digests of section 1; if one differs:
   STOP); `python3 --version`. Log the clock.
1. Read the five model files in full and the four named files of the two-module driver for (b). Write
   `A/make_driver.py`, run it, produce the signatures and the expected file (D5), then `A/driver_diff.txt` and
   `A/driver_replacements.txt`.
2. Development run: `EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/ssc/dev_evidence_1 nice -n 19 sh
   /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_south_support_side/verify_plateau_south_support_side.sh`,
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
     `TurmiteLean.Highways.PlateauSouthSupportSide.extra_public` (W9);
   - C6 a record added consistently for a name outside the namespace, `TurmiteLean.Parity.extra_outside` (W9);
   - C7 one table row's module changed to `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` (W8);
   - C8 one table row's kind changed to `opaque` (W9);
   - C9 the table's row order swapped for two rows (W7);
   - C10 the signatures file with ONE of its two blocks removed (once for each), and separately with a third block
     appended, and separately with the two blocks in the opposite order (W10; four invocations);
   - C11 the signatures file with ONE byte changed inside the first block, and separately inside the second (W11),
     and separately the checker run from a scratch copy of the driver folder whose
     `expected_theorem_statements.txt` is missing (W11; a copy of the folder under `A/controls/`, never the folder
     in the repository);
   - C12 `MODULE_SOURCE_DIR` pointing at a scratch directory that holds a third file `Extra.lean` beside copies of
     the two modules (W8, the converse), and separately at a scratch directory that holds a copy of ONE of the two
     modules only (W8; once for each module: two invocations);
   - C13 `scan` on the two genuine modules (as modules) and the two driver files (as drivers) passes;
   - C14 `scan` on six scratch copies of `SouthSide.lean` (given as modules, each beside an unchanged copy of
     `SharedBaseCurve.lean`), each with one inserted line: a comment containing the bare word that rule 10 of the
     first brief lists first; a tactic line `native_decide`; a line `set_option maxHeartbeats 400000 in`; a line
     `def extra : Nat := 0`; a third public theorem `theorem extra_public : True := True.intro`; a line
     `@[simp] private theorem extra_attr : True := True.intro` — each must fail; a seventh copy with a DOCSTRING
     line that begins with the word `instance` and nothing else changed — it must pass; and the third-public-theorem
     insertion once more in a copy of `SharedBaseCurve.lean` beside an unchanged `SouthSide.lean` — it must fail;
   - C15 the shell script run a second time with the SAME destination as a successful development run: status 2,
     class `exists`, nothing changed in that destination (compare a listing with sizes and digests before and
     after), no Lean or Lake process started (the output shows none of the later steps' lines);
   - C16 the shell script with a destination INSIDE a successful development destination
     (`.../dev_evidence_1/nested`): status 2, class `marker`, nothing created;
   - C17 `scan` on a scratch copy of each module in which its public theorem is made `private` (the scan itself may
     pass: report what it does) and `check` on a development copy from which that theorem's signature block is
     absent — say which check catches a module set that declares only one of the two targets;
   - C18 `scan` on a scratch copy of `SouthSide.lean` to which a public theorem with the OTHER module's target short
     name is added (`theorem topRight_cell_shared_base_curve : True := True.intro`): report what the scan does (its
     rule (ii) allows either target name in either file) and say in your own words what, in the driver or in Lean,
     excludes two modules that both declare one target name.
   No control names a destination under `REPO/docs` (nothing of this phase touches `docs/`; the guard's `archive`
   and `reserved` classes are the model's unchanged code). A control that does not fail as required is a finding:
   report it; do NOT change the checker or the guard to make it pass (they are the model's) unless the fault is in
   one of your replacements (a) to (e) — then fix the replacement, log it, rerun ALL controls.
5. State check, read-only: the status per rule 4 (expected one line more than in step 0:
   `?? scripts/plateau_south_support_side/`); `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks
   diff --stat` empty; nothing staged; `shasum -a 256 -c` of `B/tracked.sha256` as in Phase 1 (9,982 lines ending
   `: OK`, 0 others); the two modules' digests again; a listing of `scripts/plateau_south_support_side/` with lines,
   bytes, modes and sha256; listings of `scripts/plateau_lower_row_separation/`, `scripts/plateau_top_right_cell/`
   and `scripts/plateau_slide_failure/` (five names each, unchanged).

### STOP conditions of this phase (first line `STOPPED: ...`)
Rule 12 (a harness refusal: stop at once, no retry in any form). A module's digest differs. The inventory shows a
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
