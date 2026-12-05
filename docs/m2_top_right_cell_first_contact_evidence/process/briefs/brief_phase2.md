# Brief — M2: the top-right footprint cell, in Lean — Phase 2 (the focused driver and its controls)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/trf_inputs_open/brief_trf.md`) stays in force: its paths (`REPO`, `SP`, `A`, `OPEN`, `B`) and its rules 1 to 16
apply to every tool call of this phase, with the changes stated here. This brief is `P2/brief_trf_phase2.md`, where
`P2` = `SP/trf_inputs_phase2` (read-only). The commission (`OPEN/commission_trf.txt`) wins over both briefs; tell me
where they differ. Nothing here authorises a push, a tag, an amend, a change of an existing file, a run of
`scripts/verify_parity.sh` or of `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`, a file under
`docs/`, staging, a commit, or any network use. ONE tool call per message, as before.

## 1. What I did with your Phase 1 hand-back (so that you know what stands)
- **The module stands as it is and is now FROZEN**: `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean`, 284
  lines, 19,698 bytes, sha256 `ae0c51e0a7cd452c47d2fd8108ea4d7090bf1d032ace0cb3718bfe3759b0fb64`. I read it in full
  and found no step I could not follow and no hypothesis beyond the fixed ones. Do not edit it. If you now see a
  reason to change it, STOP and say so (my independent check has run on these bytes).
- My own conformance run (my generator, my file, 16:20:38 to 16:20:41 GMT, exit 0): four `example`s accepted — the
  fixed proposition; the contract in the commission's notation; the commissioned case; ρ = 4 — and the theorem's
  printed type equals the printed target, with proof terms printed (no elision) and plainly; the dependencies are
  `propext`, `Classical.choice`, `Quot.sound`.
- My script audit of your record (77 tool calls, your hand-back call among them) counts no message with more than
  one tool call, no command without the leading `cd`, none with a second `cd`, none naming a repository path in
  relative form, no git mutation, no network command, no `rm`, no Python without `-I`, no Read of a closed module or
  of a folder of mine; two error-flagged results, the two you report (16:07:34 and 16:12:43). The breach you logged
  (log text naming scratch files in short form) stands as you report it; from here on write such names in full.
- State after your hand-back, by my check (16:19:58 GMT): 19 status entries (the author's 17, the record, the new
  directory), nothing staged, no tracked file changed, all 9,077 tracked baseline files unchanged.
- My independent check (the pinned exporter and nanoda on a fresh serial build of an isolated snapshot of these
  bytes, 16:21:13 to 16:24:02 GMT, while you were idle) passed with its controls. Its inventory by defining module
  finds 24 constants in the module, all theorems: your 1 public theorem, your 8 private helpers and 15 auxiliaries
  named `<a helper's name>._proof_1_k` (`departureCount_split_returns` 2, `lap_visit_departure_pos` 1,
  `one_departure_ne_singlePass` 1, `singlePass_later_lap` 2, `singlePass_two_departures` 9). I tell you so that you
  can recognise a disagreement: if your driver's inventory differs from this, do not adjust anything to match —
  report the difference.

## 2. The task of this phase
The commission: "Use the established focused procedure in docs/m2_plateau_mask_arcs_slide_failure_report.md
§§5.2–5.5. Inventory all new declarations by defining module and exact kernel identity, including private and
generated declarations. Check axiom dependencies against propext, Classical.choice and Quot.sound. Exclude sorry,
admit, new axioms, native_decide and unsafe proof shortcuts." and "Record the new theorem checks separately."

You write the focused driver for the new module as FIVE NEW FILES in ONE NEW directory
`REPO/scripts/plateau_top_right_cell/`, run it into scratch destinations and test it with controls in scratch. The
established driver `REPO/scripts/plateau_slide_failure/` (five files, reviewed through several milestones) is the
MODEL: the new driver is that driver for another module, and NOTHING ELSE about it changes. You do not run the model
(its run of record is a later phase), you create nothing under `docs/`, you change no existing file.

### Additional reading allowed in this phase (rule 8 extended; read-only)
The five files of `REPO/scripts/plateau_slide_failure/`, in full: `KernelAudit.lean` (82 lines),
`TheoremStatements.lean` (7), `check_outputs.py` (528), `expected_theorem_statements.txt` (41),
`verify_plateau_slide_failure.sh` (510). Nothing else under `scripts/` (not `scripts/verify_parity.sh`: the model
carries what it needs), nothing under `docs/` beyond rule 8. No search over the Lean sources is needed: do none.

### D4 The five files (exact names) and the ONLY permitted differences from the model
| new file | its model |
|---|---|
| `KernelAudit.lean` | `KernelAudit.lean` |
| `TheoremStatements.lean` | `TheoremStatements.lean` |
| `check_outputs.py` | `check_outputs.py` |
| `expected_theorem_statements.txt` | `expected_theorem_statements.txt` (content: see D5) |
| `verify_plateau_top_right_cell.sh` | `verify_plateau_slide_failure.sh` |

Make the four program files from the model's BYTES by a script of yours (`A/make_driver.py`) that applies exact
textual replacements, each with the number of times it must apply asserted, and writes each new file once. The
permitted differences, all of them:
- (a) the names: `PlateauSlideFailure` → `PlateauTopRightCell`; `plateau_slide_failure` → `plateau_top_right_cell`
  (the tag of the stream and of the table, the output file names `plateau_top_right_cell_kernel_identities.txt`,
  `..._kernel_axiom_audit.txt`, `..._kernel_declarations.txt`, `..._theorem_statements.txt`, the folder, the script
  name, the refusal and PASS prefixes `verify_plateau_top_right_cell: ...`); the words `slide-failure` →
  `top-right-cell` in messages (so: `Proof-source scan passed for M plateau top-right-cell Lean modules and D driver
  files.`);
- (b) the module list: the two modules `MaskArcs` and `SlideFailure` become the ONE module `FirstContact` (imports,
  the explicit `lake build TurmiteLean.Highways.PlateauTopRightCell.FirstContact`, the per-module summary line
  `Declarations by defining module: FirstContact n1.`);
- (c) the targets: the three target short names become the ONE name `topRight_cell_ne_first_contact` (the scan's
  rule (ii), W4, W9 (a), W10 with exactly ONE signature block, W11), and the success lines say
  `1 public theorem` and `Signatures captured for 1 public theorem; it equals the expected statement byte for byte.`
  (singular); every number word in a comment or docstring that counts the targets or the modules is corrected with
  it;
- (d) the descriptive text of the header comments and docstrings that names the milestone, the modules and the
  source of the mathematics: "the M2 milestone of 2026-12-05", the module
  `TurmiteLean.Highways.PlateauTopRightCell.FirstContact`, "the cell inequality of Section 1 of
  `docs/m2_rho_ge_four_audit_corrections_note.md`"; where the model says a helper or passage is "taken unchanged
  from" an earlier driver, say that it is taken unchanged from `scripts/plateau_slide_failure/`;
- (e) D5 below (the one `set_option` line of `TheoremStatements.lean`).
The destination guard of the shell script (its embedded Python program, the list of reserved names, the classes and
their order), the grammar of the stream and of the table, the three encoding helpers, the checks W1 to W11, the scan
lists and rules (i) to (iii), the exit statuses and the order of the script's steps are NOT touched. If something
else has to differ for the driver to be correct for one module and one target, do not decide alone: STOP-class
(below). New files are created ONCE, mode 644, no executable bit.

For my review produce `A/driver_diff.txt`: for each of the four program files, `diff -u` of the model against the
new file (a plain `diff -u <model> <new>`, absolute paths; its exit status 1 is expected), and a table
`A/driver_replacements.txt` of every replacement your script applied: file, old text, new text, count, which of (a)
to (e) it is.

### D5 The signature
`TheoremStatements.lean` imports the module and prints the ONE signature as
`set_option pp.proofs true in` on one line and
`#check @TurmiteLean.Highways.PlateauTopRightCell.topRight_cell_ne_first_contact` on the next (my decision: without
the option Lean prints the proof argument of `returnTime` as `⋯`, and the commission says "Use these exact times";
the driver scan's list for a DRIVER file does not hold `set_option` — check lines 109 to 111 of the model's checker
and tell me if I misread). `expected_theorem_statements.txt` is the output of
`nice -n 19 lake env lean /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_top_right_cell/TheoremStatements.lean`,
byte for byte, written by a command's redirection into `A` and then copied ONCE into the new folder: it is produced
by Lean, never typed. Report it verbatim. (I compare it with my fixed target myself.)

### Steps
0. Preflight, read-only: `date -u`; HEAD (`d1a25f27...`), branch; the status per rule 4 of the first brief (19
   lines; nothing staged); `shasum -a 256` of the module (the digest of section 1; if it differs: STOP);
   `python3 --version`. Log the clock.
1. Read the five model files in full. Write `A/make_driver.py`, run it, produce the signature and the expected file
   (D5), then `A/driver_diff.txt` and `A/driver_replacements.txt`.
2. Development run: `EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/trf/dev_evidence_1 nice -n 19 sh
   /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh`, the
   command itself redirecting standard output and standard error into `A/dev_run_1.txt`, with the exit status and
   `date -u` appended by the same command line; BACKGROUND option if it may exceed two minutes (rule 9). Inside the
   driver's own files repository-relative paths are right (the script runs from the repository root, as its model
   does); YOUR command that starts it begins with the one `cd` of rule 1 and names the script and the destination by
   absolute paths. A failed run gets a new destination name (`dev_evidence_2`, ...): log each in `A/failures.txt`.
   Keep every run's output.
3. From the final successful development run report the INVENTORY: N, P, A; the count per defining module; and the
   complete list of declarations (index, kind, module, name as the transcript prints it, dependencies).
4. Controls, all in scratch under `A/controls/` on COPIES (a development destination is never modified). Each
   control is one invocation; for each, record the command, the exit status and the first line of the diagnostic in
   `A/controls/results.txt`. Required (name them C1 to C16; add what you think is missing):
   - C1 the genuine copy passes `check`;
   - C2 one hex digit of one record's text changed in the stream (W5 or W1);
   - C3 one dependency of one record replaced by the identity of the constant that Lean uses for an unfinished
     proof, text and totals made consistent (W3);
   - C4 the target's record removed from the stream, the transcript and the table together, indices and totals made
     consistent (W4);
   - C5 a record added, consistently in all three files, for a second public name
     `TurmiteLean.Highways.PlateauTopRightCell.extra_public` (W9);
   - C6 a record added consistently for a name outside the namespace, `TurmiteLean.Parity.extra_outside` (W9);
   - C7 one table row's module changed to `TurmiteLean.Highways.PlateauSlideFailure.SlideFailure` (W8);
   - C8 one table row's kind changed to `opaque` (W9);
   - C9 the table's row order swapped for two rows (W7);
   - C10 the signatures file emptied of its block, and separately with a second block appended (W10; two
     invocations);
   - C11 the signatures file with ONE byte changed inside the block (W11), and separately the checker run from a
     scratch copy of the driver folder whose `expected_theorem_statements.txt` is missing (W11; a copy of the folder
     under `A/controls/`, never the folder in the repository);
   - C12 `MODULE_SOURCE_DIR` pointing at a scratch directory that holds a second file `Extra.lean` beside a copy of
     the module (W8, the converse);
   - C13 `scan` on the genuine module (as module) and the two driver files (as drivers) passes;
   - C14 `scan` on six scratch copies of `FirstContact.lean` (given as modules), each with one inserted line: a
     comment containing the bare word that rule 10 of the first brief lists first; a tactic line `native_decide`; a
     line `set_option maxHeartbeats 400000 in`; a line `def extra : Nat := 0`; a second public theorem
     `theorem extra_public : True := True.intro`; a line `@[simp] private theorem extra_attr : True := True.intro`
     — each must fail; and a seventh copy with a DOCSTRING line that begins with the word `instance` and nothing
     else changed — it must pass;
   - C15 the shell script run a second time with the SAME destination as a successful development run: status 2,
     class `exists`, nothing changed in that destination (compare a listing with sizes and digests before and
     after), no Lean or Lake process started (the output shows none of the later steps' lines);
   - C16 the shell script with a destination INSIDE a successful development destination
     (`.../dev_evidence_1/nested`): status 2, class `marker`, nothing created.
   No control names a destination under `REPO/docs` (nothing of this phase touches `docs/`; the guard's `archive`
   and `reserved` classes are the model's unchanged code). A control that does not fail as required is a finding:
   report it; do NOT change the checker or the guard to make it pass (they are the model's) unless the fault is in
   one of your replacements (a) to (e) — then fix the replacement, log it, rerun ALL controls.
5. State check, read-only: the status per rule 4 (expected 20 lines: the 19 and `?? scripts/plateau_top_right_cell/`);
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks diff --stat` empty; nothing staged;
   `shasum -a 256 -c` of `B/tracked.sha256` as in Phase 1 (9,077 lines ending `: OK`, 0 others); the module's digest
   again; a listing of `scripts/plateau_top_right_cell/` with lines, bytes, modes and sha256.

### STOP conditions of this phase (first line `STOPPED: ...`)
Rule 12 (a harness refusal: stop at once, no retry in any form). The module's digest differs. The inventory shows a
record that W9 cannot classify (do not widen W9: report the record). The driver cannot be correct with the permitted
differences (a) to (e) alone (say which further difference, where and why; propose). Anything would require changing
an existing file.

## Hand-back 2 (your final message; concise, by item)
First line `PHASE 2 COMPLETE: focused driver written; controls run; nothing under docs; nothing staged` or
`STOPPED: ...`. Then: the five files (lines, bytes, sha256, mode); the number of replacements per file and per class
(a) to (e), and every difference you made that is not plainly one of them; the expected statement file verbatim; the
development runs (how many, which passed, times, the final run's complete standard output verbatim if it is short);
the five outputs of the final development run (bytes, sha256); the inventory of step 3 in full; the controls as a
table (control, what was changed, exit status, first diagnostic line, as required or not); the state check; what the
driver does NOT establish, in your own words; every failure, rerun, breach and harness display with its clock
reading — count your messages with more than one tool call, your commands with a relative repository path and your
commands with a second `cd` before you write a number; whether your context was compacted; what you did NOT do.
