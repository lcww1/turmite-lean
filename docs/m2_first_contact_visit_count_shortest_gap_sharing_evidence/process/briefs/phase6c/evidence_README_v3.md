# Evidence — M2: first-contact visit counts and sharing at v = u + ρ + 3, kernel-checked

This folder belongs to the commit that adds it, on the branch
`lean/m2-first-contact-visit-count-shortest-gap-sharing-2026-12-09`, whose parent is
`91357a8bafa38c51d3ad9a3112c0713e6395fc02`. The commission is recorded verbatim in
`docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md`; the report is
`docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md`. This README was written by the orchestrating
session (Claude Fable 5.2). It is the evidence manifest in words: the sources and their hashes, the commands that
were run and their results, who made each part, and what the checks do and do not show. `MANIFEST.sha256` beside it
lists every file of the milestone except itself: sha256, size in bytes, repository-relative path. Times are GMT on
2026-12-09 unless a date is given.

## What the milestone adds

Eight public theorems, with 28 private helpers and 28 auxiliaries that Lean generated, in two new modules of the new
directory `TurmiteLean/Highways/PlateauFirstContactVisitCount/`, kernel-checked by the pinned Lean 4.34.1. All eight
begin with the same hypotheses: odd return indices `u < v` of the blank trajectory with `BlankReturnDataEq u v`, and
`FirstSinglePass u v ρ`. Write r for `u + ρ`. For a cell `y`, the statements write the commission's S(y) out as
`((List.range (v - (u + ρ + 1))).map (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)).sum`: the visits
to `y` by the laps strictly between r and `v`, counted with multiplicity. There is no definition for it (the
commission: "A sum over offsets in List.range (v - (r + 1)) is equivalent.").

Module `VisitCount.lean`, for every PRESCRIBED cell `y` with `SinglePass u v ρ y`:

- `firstContact_later_visits_pos`: `0 < S(y)`.
- `firstContact_later_visits_mod_four`: if `Exchanged (lapIter (u + ρ) Parity.blank) y` then `S(y) % 4 = 2`, and if
  not then `S(y) % 4 = 0`.
- `firstContact_four_le_later_visits_of_not_exchanged`: if `y` is not exchanged by the lap r, then `4 ≤ S(y)`.
- `firstContact_exchanged_of_gap_three`: with `v = u + ρ + 3`, `y` is exchanged by the lap r.
- `firstContact_later_counts_of_gap_four_of_not_exchanged`: with `v = u + ρ + 4`, if `y` is not exchanged by the lap
  r, then its visit counts in the laps r + 1, r + 2 and r + 3 are 1, 2 and 1.

Module `ShortestGap.lean` (it imports the first), with `v = u + ρ + 3` and for a PRESCRIBED cell `c` that is
top-right in the half-open walk footprint between the return times of `u` and `v` (it lies in the footprint, no cell
of the footprint lies above it and none to its right in its row). "Shares" stands here for the proposition that
there are a cell `y` and a side `b` with `SinglePass u v ρ y`, `0 ≤ y.2`, `labelDifference u v ⟨y, b⟩ = 1` and
`⟨c, Side.south⟩` curve-connected to `⟨y, b⟩` in the tiling of the stage field at `u`; the statements write it out.

- `topRight_cell_shares_iff_onGamma_succ`: Shares holds exactly when `⟨c, Side.south⟩` lies on the origin curve of
  the lap r + 1 (`OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩`).
- `topRight_cell_not_shares_iff_onGamma_succ_succ`: Shares fails exactly when `⟨c, Side.south⟩` lies on the origin
  curve of the lap r + 2.
- `topRight_cell_onGamma_succ_xor_succ_succ`: `⟨c, Side.south⟩` lies on exactly one of these two origin curves.

No statement of the eight has a hypothesis on the +2 slide or on a history label, and none has a lower bound or a
parity hypothesis on ρ. The three shortest-gap statements have no hypothesis on an exchange on the curve of
`⟨c, Side.south⟩` and none on a preselected sharing contact: `y` and `b` in Shares are bound by its two existential
quantifiers. An exchange occurs in the count theorems only: as the two cases of the second, as a hypothesis of the
third and of the fifth (the lap r does not exchange the prescribed cell `y`) and as the conclusion of the fourth.
The statements as Lean printed them are in `focused/plateau_first_contact_visit_count_theorem_statements.txt`.

All eight theorems are CONDITIONAL: they say nothing about whether a pair of returns with their hypotheses exists,
and the three of `ShortestGap.lean` do not say which of the two alternatives holds. In the commission's words:
"The full strict-gap question stays open." The count refinement that the
commission asks the report to record is the fifth theorem: at `v = u + ρ + 4` the later counts of a first-contact
cell that the lap r does not exchange are exactly 1, 2, 1 (the commission:
"This removes (0,2,2) and (1,1,2) from the count-only list at line 92 of the paper audit."
— the paper audit is `docs/m2_larger_gap_first_contact_shared_curve_audit.md`). It is a necessary local condition: it
does not show that such a cell or such a pair exists. The commission's binding example — the contracts checked
"including the prescribed c★ from topRight_cell_ne_first_contact"
— is closed in a Lean file of the session (`orchestrator_checks/conform_orch.lean.txt`, its example C8: the existing
cell of that theorem is obtained once and the three shortest-gap results are applied to that very witness). That
example was written before the two modules existed and was not changed afterwards (item 8 below).

A separate focused driver for the new declarations is added under `scripts/plateau_first_contact_visit_count/` (five
files). The commit only adds files: the accepted verifier `scripts/verify_parity.sh` and the four inherited focused
drivers (`scripts/plateau_slide_failure/`, `scripts/plateau_top_right_cell/`,
`scripts/plateau_lower_row_separation/` and `scripts/plateau_south_support_side/`) are byte-identical to the parent
commit (`orchestrator_checks/outputs_identity_check_output.txt`).

## Sources and their hashes

The eight files that were in place before the runs of record, as they are committed (lines, bytes, sha256):

| file | lines | bytes | sha256 |
|---|---|---|---|
| `docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md` | 52 | 13,314 | `c2f6924e893279225015cf38730f988fd3e41d20e6b8facb659822a03f4ba46f` |
| `TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean` | 443 | 28,193 | `778ca1abb9b8296e2a8cff497147a3cbdce9212cf9d1e8b9460e093ebf59af24` |
| `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` | 505 | 35,756 | `54ed2379627457b7e85eff0373b5eb40083395feb546a5d4f342c8f503fb4731` |
| `scripts/plateau_first_contact_visit_count/KernelAudit.lean` | 82 | 5,580 | `8db9becda82eba90e6219d6cccbe742ff481ddc54d17de9e01ef21866d887405` |
| `scripts/plateau_first_contact_visit_count/TheoremStatements.lean` | 20 | 1,613 | `8482b2cae9514b0ce252903cc209a751d37060d4d1dad995611ce7e5d89d4d5d` |
| `scripts/plateau_first_contact_visit_count/check_outputs.py` | 533 | 30,067 | `6503b4ff7277072afd12606f9ad3fe4e29c10bd87ec14c8a115f0492a9e1b040` |
| `scripts/plateau_first_contact_visit_count/expected_theorem_statements.txt` | 225 | 14,166 | `7cf81706b86fe01179ffb1f700e8b2944fde809f40f1253721907e670b1f5aeb` |
| `scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh` | 515 | 35,790 | `7001b8dd36ba9bccd0a356213098f0d994584d6b233f8c875fccdb4fe9a6bc26` |

The two modules did not change after the session's nanoda check (17:33:18 to 17:36:07): at 18:14:33, after the runs
of record, the 186 source files of that check's isolated snapshot were byte-identical to the working tree
(`nanoda/step_outputs/extra_root_and_source_checks_on_record_output.txt`). The two modules and the five driver files
were frozen before the runs of record (their digests are in `process/briefs/brief_phase3.md`) and re-hashed by the
session after the runs (18:23:24), after the subagent's Phase 4 (19:22:35), after its Phase 5 (19:56:24) and after
its Phase 6b (21:00:50): unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md`
states the first result);
`MANIFEST.sha256` gives their digests as placed. The snapshot is listed with hashes in
`nanoda/manifests/snapshot.sha256`; its export (27,440,370 bytes, sha256
`5b47d0827130c26d2957cca4f40ea53c2718054e6320cf6bb4e133a24e937831`) is not committed, and its hash is in
`nanoda/manifests/exports_and_fixtures.sha256`.

## Commands and results

Item 1 ran on a disposable checkout (below): its command was started from the repository root with the path of the
checkout's copy of the script, and the script changes into the tree in which it lies (line 143 of
`scripts/verify_parity.sh`). Items 2 to 8 were run from the repository root; the nanoda check of
item 9 ran on its isolated snapshot in a scratch folder (`nanoda/README.md`). All ran on the M2. Each command of
items 1 to 8 was started under `nice -n 19`; the scripts of item 9 start each Lean, exporter and nanoda process under
`nice -n 19` (`nanoda/scripts/common.py`, `nanoda/scripts/s02_build.py`). No two of these commands ran at the same
time: the session's listing from its copy of the subagent's record
(`orchestrator_checks/subagent_process_commands_output.txt`) shows 34 Bash commands of the subagent that start Lake,
Lean, the verifier or a focused driver, with 38 starts in them, each start with `nice -n 19` in front, and each
command ended before the next began. Thirteen of the 34 were background calls (the two module builds and the
repository build of its Phase 1, the two module builds of its Phase 1b, the driver's development run, the six runs
of items 1 to 6 and the build of item 7); the listing takes the stamp of the completion notice as the end of such a
call. Two of the 38 starts, written through a shell variable, are in the controls command of 17:47:35, which starts
the new driver twice with a destination it must refuse (controls C15 and C16; refused both times,
`subagent/controls/results.txt`). The listing reads the subagent's Bash commands: a process started inside a script
file would not be seen by it. The session's listing of its own commands
(`orchestrator_checks/my_process_commands_output.txt`) shows eight that start Lean, Lake, the exporter or nanoda.
Six are foreground calls, each ended before the next began: the two elaborations of the fixed statements and the
three conformance runs of item 8, and the comparison of compiled files of item 9. Two are background calls, the two
chains of the nanoda check, started at 17:11:58 and at 17:33:18; the listing shows their starts only, and their
ends, 17:14:45 and 17:36:07, are in the check's own step files (`nanoda/README.md`). By the stamps of the two
records no command of one list falls inside a command of the other: the session's ran before the subagent was
launched (16:20 and 16:22; the first message to the subagent is stamped 16:28:16), between the subagent's first
hand-back (17:09:12) and the message of its Phase 1b (17:16:46), between its hand-back of Phase 1c (17:32:18) and
the message of its Phase 2 (17:37:28), and after its hand-back of Phase 3 (18:12:38), before the message of its
Phase 4 (18:26:06).

`<scratch>` stands for the session's scratch directory, which lies outside the repository; byte copies of the
runs' outputs and captures are placed in this folder. Items 1 to 7 show the command proper. Each was submitted as
ONE line of the form `cd <repository> && date -u > <start file> && <the command shown> > <capture file> 2>&1; echo
"exit $?" > <end file>; date -u >> <end file>`, with the three files in the subagent's scratch folder. The seven
lines as submitted are in `orchestrator_checks/runs_of_record_commands_output.txt`; the start and end files and
the captures are placed in the `*_run/` folders that the items name (the verifier's capture beside this README),
and the times in the items are those of the start and end files. The commission:
"Run the five inherited drivers serially in fresh destinations outside all archives."
"For scripts/verify_parity.sh use a fresh ordinary directory under docs/ in a disposable checkout, with a name that does not end in _evidence."
"Compare first, then copy the results into the new milestone evidence."
The accepted verifier takes no destination outside `docs/` of the tree it lies in. The DISPOSABLE CHECKOUT is the
session's: a local clone of the repository at the parent commit, made in a scratch folder by
`orchestrator_checks/make_checkout_fcv.sh.txt` (17:55:05 to 17:55:13; `orchestrator_checks/make_checkout_output.txt`),
into which the script copied the eight files of the table above (compared by sha256: none differing) and the
repository's Lake build directory (`cp -c -R`, 2,752 files), so that the verifier found the repository's build
products there. Its destination `docs/m2_first_contact_visit_count_parity_outputs` did not exist in the checkout
before the run. Each focused driver refuses a destination beneath a `docs/` directory whose name ends in
`_evidence`, so the five focused runs went from the repository into five new scratch folders outside the repository
and outside the checkout. The comparisons with the baseline files were made on these destinations, before any copy
was made for this folder (item 1 and `orchestrator_checks/outputs_identity_check_output.txt`, 18:13:52).
The six destinations were fresh: the subagent's listings made before the runs (17:58, in step 0 of its Phase 3 by
its steps log; `subagent/runs_of_record/p3_fresh_a.txt` to `p3_fresh_g5.txt`) show that the verifier's destination
in the checkout and the five scratch destinations did not exist, that the scratch parent was empty and that the
checkout's status had exactly the three entries of the copied files; the new driver refuses a destination that
exists (control C15).

**In none of the runs of items 1 to 7 did Lake compile anything.** Every Lake job in them was a replay of build
products that existed before the runs: by modification times no file under `.lake` was written during any of them,
in the repository or in the checkout, and in each of the two trees the newest file under `.lake` is of 17:30:28,
the time of the subagent's last module build (the checkout's build directory is a copy that kept the files'
times; `orchestrator_checks/record_run_writes_check_output_*.txt`; in the verifier's captured output 32 Lake job
lines say `Replayed` and none says `Built`). The compilations inside these runs are the scripts' own
`lake env lean` calls, which check a file and write no compiled file. The two new modules were compiled from their
final bytes by the subagent's last module builds (the source files are of 17:29:40 and 17:29:20, the compiled
files of 17:30:18 and 17:30:28), by the new driver's own `lake env lean` calls (item 6) and by the session's fresh
serial build of its snapshot (item 9).

1. **The accepted verifier, once, in the disposable checkout** (the subagent's run, 17:59:08 to 18:02:44, exit 0,
   last line `verify_parity: PASS`):
   `EVIDENCE=docs/m2_first_contact_visit_count_parity_outputs nice -n 19 sh
   <scratch>/fcv_checkout/scripts/verify_parity.sh` (one line).
   The script works in the tree in which it lies. It wrote fourteen files into that directory of the checkout; byte
   copies of them are the fourteen files beside this README; its captured output is `verify_parity_output.txt`
   (98,805 bytes, 1,182 lines). All fourteen are byte-identical to the same-named files at the root of
   `docs/m2_south_support_side_shared_base_curve_evidence/` as blobs of the parent commit, and the captured output
   equals that folder's `verify_parity_output.txt` (`orchestrator_checks/outputs_identity_check_output.txt`;
   the subagent's own comparisons, made before the session's, are `subagent/runs_of_record/p3_table_fourteen.txt`
   and, beside it, for items 2 to 5 the tables `p3_table_f23.txt`, `p3_table_trc.txt`, `p3_table_lrs.txt` and
   `p3_table_sss.txt`, each against the baseline blobs; `p3_table_fcv.txt` beside them compares the outputs of
   item 6 with those of the driver's development run). In the checkout the run also rewrote six tracked
   `scripts/*/TheoremStatements.lean`
   files with unchanged bytes; by modification times it wrote no other file there outside `.git` and `.lake`, none
   under `.lake`, and no file in the repository; the check does not look inside `.git`
   (`orchestrator_checks/record_run_writes_check_output_run1_checkout.txt` and `…_run1_repository.txt`). After the
   run the checkout's status had four entries (three for the eight copied files: the module directory, the driver
   directory and the verbatim record; and the destination), and no tracked file differed. What this run shows is
   what the verifier's own compilations (its 258 `Compiled` lines) and its audit drivers check on the checkout's
   sources, which are the parent commit's tracked files and the eight copied ones, with Lake's products taken from
   the repository's build directory as copied.
2. **The F2/F3 focused driver, once** (the subagent's run, 18:04:25 to 18:04:39, exit 0, last line
   `verify_plateau_slide_failure: PASS`):
   `EVIDENCE=<scratch>/fcv_record/focused_f2_f3 nice -n 19 sh
   scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` (one line).
   Its five outputs are placed in `focused_f2_f3/`, its captured output and its start and end files in
   `focused_f2_f3_run/`. All five are byte-identical to the same-named files of
   `docs/m2_south_support_side_shared_base_curve_evidence/focused_f2_f3/` as blobs of the parent commit.
3. **The top-right-cell focused driver, once** (the subagent's run, 18:05:05 to 18:05:17, exit 0, last line
   `verify_plateau_top_right_cell: PASS`):
   `EVIDENCE=<scratch>/fcv_record/focused_top_right_cell nice -n 19 sh
   scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` (one line).
   Its five outputs are placed in `focused_top_right_cell/`, its captured output and its start and end files in
   `focused_top_right_cell_run/`. All five are byte-identical to the same-named files of
   `docs/m2_south_support_side_shared_base_curve_evidence/focused_top_right_cell/` as blobs of the parent commit.
4. **The lower-row-separation focused driver, once** (the subagent's run, 18:05:37 to 18:05:46, exit 0, last line
   `verify_plateau_lower_row_separation: PASS`):
   `EVIDENCE=<scratch>/fcv_record/focused_lower_row_separation nice -n 19 sh
   scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` (one line).
   Its five outputs are placed in `focused_lower_row_separation/`, its captured output and its start and end files
   in `focused_lower_row_separation_run/`. All five are byte-identical to the same-named files of
   `docs/m2_south_support_side_shared_base_curve_evidence/focused_lower_row_separation/` as blobs of the parent
   commit.
5. **The south-support-side focused driver, once** (the subagent's run, 18:06:06 to 18:06:14, exit 0, last line
   `verify_plateau_south_support_side: PASS`):
   `EVIDENCE=<scratch>/fcv_record/focused_south_support_side nice -n 19 sh
   scripts/plateau_south_support_side/verify_plateau_south_support_side.sh` (one line).
   Its five outputs are placed in `focused_south_support_side/`, its captured output and its start and end files in
   `focused_south_support_side_run/`. All five are byte-identical to the same-named files of
   `docs/m2_south_support_side_shared_base_curve_evidence/focused/` as blobs of the parent commit.
6. **The new focused driver, once** (the subagent's run, 18:06:34 to 18:06:42, exit 0, last line
   `verify_plateau_first_contact_visit_count: PASS`):
   `EVIDENCE=<scratch>/fcv_record/focused_first_contact_visit_count nice -n 19 sh
   scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh` (one line).
   Its five outputs — the new theorems' checks, recorded apart from the inherited ones — are the toolchain record,
   the kernel dependency audit of every constant that the two new modules define (the transcript), the identity
   stream with exact kernel identities and dependencies, the table of kinds and defining modules, and the captured
   signatures; they are placed in `focused/`, the run's captured output and its start and end files in
   `focused_run/`. The audit finds 64 constants, all theorems: the 8 public theorems, 28 private helpers and 28
   auxiliaries that Lean generated, 14 of them under the names of public theorems (their names end in
   `._proof_1_<n>` and are not private) and 14 under the names of private helpers; 42 are defined by `VisitCount`
   and 22 by `ShortestGap`; only `propext`, `Classical.choice` and `Quot.sound` occur as axiom dependencies; the
   captured signatures equal `scripts/plateau_first_contact_visit_count/expected_theorem_statements.txt` byte for
   byte. In this run Lake replayed the two modules' builds (`Build completed successfully (187 jobs).`). The driver
   then compiled each of the two module files anew with `lake env lean` (its two `Compiled` lines); it gives that
   command no output file, so these compilations check the two files and write no compiled file. The audit and
   the signatures come from the driver's two Lean files, `KernelAudit.lean` and `TheoremStatements.lean`,
   elaborated by the same command: they import the two modules as Lake provides them, here as the subagent's last
   module builds left them. By modification times the five focused runs of items 2 to 6 and the build of item 7
   wrote no file in the repository outside `.git` (none outside `.git` and `.lake`, none under `.lake`); the check
   does not look inside `.git` (`orchestrator_checks/record_run_writes_check_output_runs2to6_and_build.txt`).
7. **The repository build, once, serially** (the subagent's run, 18:07:32 to 18:07:33, exit 0):
   `nice -n 19 lake build`; its output is the one line `Build completed successfully (35 jobs).`
   (`repository_build_run/`). The repository's root file imports no `Highways` module and the default target of
   the Lake file is `TurmiteLean`, so this build compiles neither new module: what compiles them is the explicit
   module builds and compilations of the subagent, the focused driver of item 6 and the session's fresh build of
   item 9.
8. **The session's statement checks**, each elaborated with `nice -n 19 lake env lean <file>`:
   `orchestrator_checks/targets_fixed.lean.txt` (the eight propositions, fixed before the first brief; elaborated
   at 16:20:46 to 16:20:50 and, after four names in its comments were renamed, at 16:22:27 to 16:22:31, both exit
   0, the same output bytes) and `orchestrator_checks/conform_orch.lean.txt`. The first version of the second file
   was written at 16:30:52, before the two modules existed, and was not elaborated then. Its first run, after the
   subagent's first hand-back (17:11:07 to 17:11:11), ended with exit 1 on ONE error in the session's own example
   C17. The session then changed three examples and nothing else: C17 (a type ascription), and C19 and C20, which
   had cited an inherited theorem for the parity of ρ that they do not need (the subagent's remark). The corrected
   file was elaborated at 17:11:31 to 17:11:32 on the modules as first handed back and at 17:33:05 to 17:33:07 on
   the modules as they are committed: both exit 0, the two outputs byte-identical. The first version, the version
   of the failed run and its output are placed beside the final ones. The file holds 29 `example`s, all accepted:
   the eight fixed propositions closed verbatim by the eight theorems; then, in the commission's notation (local
   abbreviations for r, the stage fields, the tiling, δ, the counts, S, the return times, the top-right condition
   and Shares), the count law for a prescribed first-contact cell (C1), the commission's "In particular" (C2), the
   two short-gap consequences (C3, C4), the equivalence, the complementary statement and the exclusive alternatives
   for a prescribed top-right cell (C5 to C7), the commission's binding example with the existing cell of
   `topRight_cell_ne_first_contact` (C8), the consequence and the equivalence at ρ = 3 (C9, C10), the count law and
   the equivalence with a successful and with a failed +2 slide among the hypotheses, not used (C11 to C14), the
   meaning of S at the gaps 3 and 4 (C15, C16), three corollaries of the session's own (C17, C18, C21: exactly two
   later visits at the gap 3; exactly four for an unexchanged cell at the gap 4; at the gap 3, Shares exactly when
   `⟨c, Side.south⟩` is off the origin curve of the lap r + 2) and two scope facts from index arithmetic only (C19,
   C20: with `u` and `v` odd the gap 3 forces an odd ρ and the gap 4 an even ρ). The corollaries are examples in a
   scratch file, not theorems of the repository. To re-run one of the two files, copy the `.lean.txt` file to a name
   ending in `.lean` outside `docs/` and elaborate it.
   The subagent's own conformance file holds 22 `example`s: fourteen written by hand under its labels (i) to
   (vii), the binding example among them (v), and the eight fixed propositions, copied by its generator. Its first
   run (17:01:02 to 17:01:03) failed with errors on its own abbreviations and is kept; with a
   `noncomputable section` the file was accepted (17:01:35 to 17:01:36) and again in its Phases 1b and 1c (17:21:39
   to 17:21:40; 17:30:41, in one command with its inventory), by the session's listing of its commands and its
   steps log. The file and its outputs are `subagent/phase1/conform.lean.txt`, `subagent/phase1/conform_out.txt`,
   `subagent/phase1b/conform_out_1b.txt` and `subagent/phase1c/conform_out_1c.txt`; the failed attempt is
   `subagent/phase1/conform_attempt1.lean.txt` with `subagent/phase1/conform_out_attempt1.txt`.
9. **The session's exporter and nanoda check** (the run of record 17:33:18 to 17:36:07; commands and scripts in
   `nanoda/`): `Checked 3605 declarations with no errors`; its 64 export roots, its inventory, the new driver's
   audit and the subagent's three inventories name the same 64 constants
   (`nanoda/step_outputs/roots_vs_subagent_inventory_output_phase1.txt`, `…_phase1b.txt` and `…_phase1c.txt`), and
   the defining module and the kind of each of the 64 rows of the driver's table equal the session's inventory
   (`nanoda/step_outputs/rows_vs_inventory_output_record.txt`). Of the three inventories of the subagent only the
   first was made before the session told it the counts. There are eight mutation controls, one for each public
   theorem, each rejected. `nanoda/README.md` gives method, controls and limits. The check is independent of Lean's
   kernel in implementation; it is not an independent party's check. After the runs of record the session also
   compared, with one `lean --run` process of the pinned binary (18:15:27 to 18:15:35, exit 0:
   `nanoda/step_outputs/olean_compare_times.txt`), the two compiled modules of the repository's build with those of
   its own fresh build: 42 and 22 constants in both, all with identical type, value and remaining data. The compiled
   files differ as bytes (`orchestrator_checks/olean_bytes_compare_output.txt`).

The subagent's builds, by the session's listing of its commands and its steps log
(`subagent/logs/steps_log.txt`; the captured outputs are under `subagent/phase1/`, `subagent/phase1b/` and
`subagent/phase1c/`), every command under `nice -n 19`. In Phase 1: the explicit module build
`lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount` (16:51:39 to 16:51:42, exit 0,
`Build completed successfully (182 jobs).`) and an explicit compilation of the placed file with `lake env lean`
(16:55:58 to 16:56:00, exit 0); the explicit module build
`lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` (16:57:49 to 16:57:51, exit 0,
`Build completed successfully (187 jobs).`) and an explicit compilation of the placed file (16:59:52 to 16:59:53,
exit 0); then the repository build `lake build` (17:00:06, exit 0, `Build completed successfully (35 jobs).`).
Before it placed each module the subagent had compiled scratch versions of it with `lake env lean`; the first
attempt for the count module failed with one error (its failures log, and section 9 of the report). In Phase 1b,
after the change of two docstring passages of `VisitCount.lean`, again the two module builds (17:20:27 to 17:20:31
and 17:21:12 to 17:21:13) and the two compilations (17:21:08; 17:21:29 to 17:21:30); in Phase 1c, after the change
of three further docstring passages, again a module build and a compilation of each module (two commands, 17:30:14
to 17:30:18 and 17:30:27 to 17:30:29). The times of this paragraph are the record's stamps of the calls and of
their results, from the session's listing (`orchestrator_checks/subagent_process_commands_output.txt`); the
subagent's own clock, which its commands wrote as they ran, reads a second later for two of the starts (17:20:28
and 17:30:28, the times that the report gives). These last builds wrote the compiled files that every later run
replayed. The
repository's root file `TurmiteLean.lean` has no occurrence of `Highways` (the session's count), and the default
target of the Lake file is `TurmiteLean`. What compiles the two new modules is therefore the explicit module
builds, the explicit compilations, the focused driver and the session's fresh build of the nanoda check.

## Who did what

- **The author** issued the commission as one pasted text. By the session's record no other message of the author
  reached the session during the work.
- **The subagent** (Claude Opus 5.5, one agent for the whole milestone, briefed phase by phase) wrote the two
  modules, the five driver files and the report, ran the builds, the driver's development run and controls, the six
  runs of items 1 to 6 and the build of item 7, and read the session's texts. Its files are under `subagent/` and
  `process/subagent_staging/`; the captured outputs and the start and end files of its seven runs are in
  `verify_parity_output.txt`, `parity_run/`, `focused_f2_f3_run/`, `focused_top_right_cell_run/`,
  `focused_lower_row_separation_run/`, `focused_south_support_side_run/`, `focused_run/` and
  `repository_build_run/`.
- **The orchestrating session** fixed the eight statements before the first brief, wrote the briefs, read the two
  modules in full and the driver as a difference against its model, ran its own checks (above and below), created
  the branch, placed the verbatim record, made the disposable checkout, wrote this README, `nanoda/README.md`, the
  manifest and the commit message, and placed the files of this folder. It wrote no file of the modules, of the
  driver or of the report, but its briefs and messages prescribed or proposed some of their wording: the eight
  statements and their names (the first brief); for the driver, the permitted differences from its model, among
  them a descriptive phrase for the header comments and docstrings (section D4 of the Phase 2 brief); for the
  module docstrings, one sentence of the first brief that was inaccurate (item 5 of `process/my_failures.txt`), the
  text of the two corrections of Phase 1b and proposals for the three of Phase 1c
  (`process/messages_to_subagent.txt`); and, for the report, its ten section headings and twelve subsection
  headings, their order and what each section had to contain (`process/briefs/brief_phase4.md`), the session's
  findings on the first version, some of which propose a wording
  (`process/briefs/phase5/session_review_of_main_text_v1.txt`), and the limits of the third and fourth versions
  (`process/briefs/phase6b/brief_fcv_phase6b.md`, `process/briefs/phase6c/brief_fcv_phase6c.md`), among them a
  statement on the report's own versions that the session asked for. The session's Lean files are the statement
  checks of item 8 and the helper programs of the nanoda check (`nanoda/scripts/`). It
  checked no proof of an inherited theorem by reading it (its nanoda check re-checks mechanically those on which
  the 64 roots depend, item 9). It did read inherited sources that hold proofs: before it fixed the statements it
  read three inherited library files in full (`TurmiteLean/Parity/Lap.lean`,
  `TurmiteLean/Highways/PlateauFirstContact/Contact.lean` and
  `TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean`, the module whose reasoning the commission
  names as the proof guide) and lines 1 to 260 of `TurmiteLean/Highways/PlateauFirstContact/Bounds.lean`, and later,
  to check citations in the new docstrings and one sentence of the report, line ranges of `SharedBaseCurve.lean`,
  of `TurmiteLean/Parity/DecisionDomains.lean` and of `TurmiteLean/Parity/Companions.lean`
  (`orchestrator_checks/my_inherited_displays_output.txt` lists them with their line numbers and says what that
  listing does not see). It has not seen the independent review that the commission cites: it knows of
  it only what the commission's second paragraph says.

## The parts of this folder

- **The fourteen files beside this README** (`toolchain.txt`, six pairs `*kernel_axiom_audit.txt` /
  `*theorem_statements.txt`, `plateau_terminal_sliding_kernel_identities.txt`) and `verify_parity_output.txt`:
  item 1 above; they are byte copies from the disposable checkout. The verifier's `toolchain.txt` has two lines (159
  bytes); the focused drivers' `toolchain.txt` has another format (106 bytes); each is identical to its baseline
  file.
- **`focused/`, `focused_run/`**: item 6, the new theorems' own evidence. **`focused_f2_f3/`,
  `focused_f2_f3_run/`**: item 2. **`focused_top_right_cell/`, `focused_top_right_cell_run/`**: item 3.
  **`focused_lower_row_separation/`, `focused_lower_row_separation_run/`**: item 4.
  **`focused_south_support_side/`, `focused_south_support_side_run/`**: item 5. **`parity_run/`**: the start and end
  files of item 1. **`repository_build_run/`**: item 7.
- **`nanoda/`**: item 9.
- **`orchestrator_checks/`** holds the session's other checks:
  the state check before the subagent's launch (`check_before_launch_output.txt`), after the phases
  (`check_after_phase*_output.txt`) and before the placement (`check_before_final_placement_output.txt`), and the
  digest of the private baseline list (`untracked_list_digest.txt`); the fixed statements and their conformance
  (`targets_fixed.lean.txt`, `targets_fixed_out.txt`, `conform_orch.lean.txt` with its generator, its first
  version, the version and the output of its failed first run and its two final outputs, `pp_compare_output.txt`,
  the two `signatures_vs_targets_output_*.txt`); the comparison of the six helpers proved again, and of the
  top-right hypothesis, with the previous milestone's module (`helpers_and_conjunction_compare_output.txt`, with
  the command as run); the check of the declarations that the two module docstrings cite as inherited against the
  declaring files (`inherited_first_check_output.txt` with its command as run, on the bytes of the first hand-back;
  `inherited_check_output.txt`, by the later tool on the committed bytes, with
  `extra_inherited_look_rows_output.txt` for the one name that it marks; the lists of Lean files that these checks
  read are `lean_files_no_replay.txt` and `lean_files_no_replay_plus_two_new_modules.txt`); the comparison of the
  driver with its model (`driver_vs_model_output.txt`); the session's sample of the driver's checker
  (`my_checker_sample_fcv.py` with its generator and the version of its first run, `my_checker_sample_output_1.txt`
  and `my_checker_sample_output_2_labels_reworded.txt`) and its own run of the checker on the run of record
  (`my_checker_run_on_record_output.txt`); its tabulation of the subagent's controls table (the two
  `subagent_controls_table_*_output.txt` with their commands as run); the script that made the disposable checkout
  and its output (`make_checkout_fcv.sh.txt`, `make_checkout_output.txt`); the checks of the runs
  (`outputs_identity_check_output.txt`, the three `record_run_writes_check_output_*.txt`); the byte comparison of
  the compiled module files (`olean_bytes_compare_output.txt`); the listing, from the session's copy of the
  subagent's record, of the subagent's commands that start Lake, Lean, the verifier or a focused driver
  (`subagent_process_commands_output.txt`) and the like listing of the session's own commands
  (`my_process_commands_output.txt`; the tool's first version, which missed one of them, is kept beside the patched
  one with its output); the listing of the session's commands that name its nanoda work folders
  (`my_nanoda_folder_calls_output.txt`); the listing of the session's own displays of inherited library sources
  (`my_inherited_displays_output.txt`); the subagent's commands that name a repository path in relative form, by
  phase (`relative_paths_by_phase_output.txt`); the compaction marks of the subagent's record
  (`subagent_compaction_marks_output.txt`); the searches for `#eval` and `#reduce` (`no_eval_check_output.txt` and,
  before the placement, `no_eval_check_before_placement_output.txt`); the session's checks of the report as placed
  (`cite_check_output.txt` for its tagged quotations, `decl_cite_check_output.txt` for its declaration citations,
  `main_text_check_output.txt` for its text against the run of record and the session's figures; the files of
  these names that end in `_v1.txt`, `_v2.txt` and `_v3.txt` are the same checks run on the report's first three
  versions); the checks of the subagent's
  staging trees (`check_subagent_stage_*_output.txt`); and the checks of the paths that this README and
  `nanoda/README.md` name (`readme_paths_check_output.txt`, `readme_paths_check_nanoda_output.txt`). The scripts
  that made these outputs are in this folder or in `process/`; the state-check script is not placed (last
  section).
- **`process/`** holds how the work went:
  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their addenda,
  its review of the report's first version and the versions of this README, of `nanoda/README.md` and of the commit
  message that the subagent read), the session's messages to the subagent (`messages_to_subagent.txt`), the bodies
  of the subagent's hand-backs, taken by script from the session's record (`subagent_handback_phase*.txt`), the
  session's clock (`orchestrator_clock.txt`), its script audits of the subagent's record
  (`orchestrator_transcript_audits.txt`; the first output for Phase 1, made before a patch of the audit tool, is
  kept beside it), its own failure list (`my_failures.txt`), its decisions on the subagent's readings of its texts
  (`session_decisions_on_readings.txt`), the subagent's records of its staging (`subagent_staging/`: its list of
  the files it did not place, with reasons, its map and its manifest), the scripts the session used and the commit
  message (`commit_message.txt`). These files end with the placement: the subagent's check of the placed tree, the
  commit and the session's checks after it are reported to the author and cannot be in this folder.
- **`subagent/`** holds
  the subagent's logs (`logs/`: its steps, clock, conduct and failures; each placed copy is closed by a line that
  says where it ends), the files of its first phase (`phase1/`: the build and compile logs, its conformance file
  with its generator, its failed first attempt and both outputs, its inventory, its source scan, its scratch
  versions of the two modules with their compile outputs, and a summary of its check of the tracked files) and of
  its Phases 1b and 1c (`phase1b/`, `phase1c/`: the differences that each round of docstring changes made, in
  `phase1c/` with the two modules as they stood before it and its check of the lap indices, and the builds,
  compilations, conformance, inventory and scan repeated), the driver's development (`driver_development/`: the
  generator, the replacement list, the differences against the model, the development run), the controls
  (`controls/`), the freshness listings, comparisons and state checks of its runs of record (`runs_of_record/`),
  the files of its Phases 4 and 5 and of its Phases 6 to 6c (`phase4/`, `phase5/`, `phase6/`: its four staging
  scripts, a listing of the top level of its scratch folder, its summary of the controls table, its check of its
  second staging tree, and the digests of its preflight and state checks), and under `report/` how the report was
  built: the generator and its snapshot of values, the template of the fourth version with the scripts that made
  the third and fourth templates, the claims script and list, the quotation, citation and word-count checks on the
  fourth version, the report's first three versions and the changes from each version to the next. Its readings of
  the session's texts are not files: they are text of its hand-backs, from Phase 5 on
  (`process/subagent_handback_phase5.txt`, `process/subagent_handback_phase6.txt`).

## What the checks show, and their limits

1. **The statements are the commissioned contracts.** The commission states the contracts in its own notation; the
   session wrote the eight propositions from them before the first brief and elaborated them against the baseline
   sources. Each is closed, verbatim, by the subagent's theorem of the agreed name; the contracts in the
   commission's notation are closed by the eight theorems (item 8); the printed types equal the printed targets
   (`orchestrator_checks/pp_compare_output.txt`: sixteen comparisons, with and without proof terms printed); and the
   signatures that the focused driver captured equal the targets after the normalisation that
   `signatures_vs_targets_fcv.py` states. The driver pins those signatures byte for byte to
   `scripts/plateau_first_contact_visit_count/expected_theorem_statements.txt`; this pin trusts the expected file,
   which is fixed by the commit and by the session's comparison with its targets. The hypothesis on `c` in the three
   shortest-gap statements is byte-identical to that of the two public theorems of the previous milestone
   (`orchestrator_checks/helpers_and_conjunction_compare_output.txt`). Choices in the statements that are the
   session's: the names; eight public theorems (the commission asks for
   "two public consequences or independently checked contract instances",
   and to check the complementary statement and derive the exclusive alternatives: the session made all four public
   theorems, and the "In particular" sentence of the commission's line 11 a fifth); S(y) written out without a
   definition; and that the gap theorems keep the hypothesis `u < v`, which their gap equality implies.
2. **The public surface is the eight theorems.** The driver's source scan rejects, outside comments and string
   literals, the declaration and command words on its list (`def`, `abbrev`, `instance`, `structure`, `inductive`,
   `class`, `opaque`, `notation`, `macro`, `syntax`, `elab`, `attribute` and the others that the head of
   `check_outputs.py` lists) and every public theorem whose name is not one of the eight targets' short names. It is
   a lexical test against lists, not a Lean parser: a command on none of its lists is not recognised by it. A
   constant that such a command declared would still be audited by defining module, and check W9 admits, besides the
   targets, only private declarations of the namespace (theorems, or definitions, which it would report: it reports
   none) and constants whose name extends one of these by exactly one component of the shape `_proof_i_j`.
   Twenty-eight such auxiliaries exist here; the names of fourteen are NOT private (they extend a public theorem's
   name): Lean generated them, the session accepted them, and they are audited, exported and checked like the
   other 50. The session's sample of the checker (71 cases, 68 as wanted, run twice with the same outcomes:
   `orchestrator_checks/my_checker_sample_output_1.txt` and `…_output_2_labels_reworded.txt`) found three limits,
   the same three as in the previous milestone, and nothing was changed for them: the scan passes a public theorem
   of a target's short name inside a nested namespace (case U10; the audit record of such a declaration is refused,
   case N5); the checker passes a declarations table whose row for the first public target names the other module
   (case Y1: a public name carries no module component, so the checker cannot tell which of the two modules defines
   a public target; Lean writes the table, and the session's own inventory agrees with it on all 64 rows); and the
   scan passes a copy of `ShortestGap.lean` that also declares a public theorem with the first target's short name
   (case Y8).
   The subagent's controls (`subagent/controls/results.txt`, 60 rows: 46 runs of the checker, one on a genuine
   copy of the development outputs and 45 on tampered copies; 12 scans, one of the repository's own two modules
   and two driver files (C13) and 11 of copies of the two modules; 2 runs of the shell driver with a destination
   it must refuse) behaved as required in 57 rows. The other 3 are report
   items, scans that pass: a copy of each module with a target made private (C17_scan_vc, C17_scan_sg; the checker
   refuses the outputs that lack that target's signature block, C17_check_vc and C17_check_sg) and a copy of
   `VisitCount.lean` to which a public theorem with a target name of the other module was added (C18).
   The driver reports the numbers of private declarations and auxiliaries (28 and 28) and does not pin them; the
   same 64 names are the roots of the nanoda check.
3. **Exclusions.** In the two modules the same scan rejects the whole words `sorry`, `admit`, `axiom`,
   `native_decide`, `unsafe` and `implemented_by` and the strings `#eval`, `#reduce`, `#compile`, `run_cmd`,
   `run_elab`, `run_meta`, `builtin_initialize` and `set_option` anywhere in the text, comments included; it passed
   in the run of record (`focused_run/focused_run_output.txt`). The kernel audit of the 64 constants finds no axiom
   dependency outside `propext`, `Classical.choice` and `Quot.sound` (46 rows list all three, 11 rows `propext` and
   `Quot.sound` only, 7 rows `propext` only), and the nanoda check admits exactly these three as axioms of the
   export.
4. **Preservation.** The session hashed every tracked file of the parent commit (10,510 paths, among them its 826
   paths ending in `.lean`, every earlier report and every earlier evidence folder), the 9,778 tracked files of the
   114 inherited archive directories and the author's 1,514 untracked files before the work, and re-hashed all
   three lists before the subagent's launch, after each of its phases before the placement except Phase 1b (the
   names of the output files give the phases) and before the placement: unchanged each time, with no status entry
   under the 114 directories
   (`orchestrator_checks/check_before_launch_output.txt`, `orchestrator_checks/check_after_phase*_output.txt` and
   `orchestrator_checks/check_before_final_placement_output.txt`). The session did not single out the frozen M6
   files that the commission names: as far as they are tracked paths of the parent, they lie in the list of 10,510,
   of which 1,321 lie under `docs/m6_*`. The comparison of the commit's tree with the parent's by path, mode and
   blob is made by the session after the commit and reported to the author; it cannot be in this folder.
5. **No stage evaluation.** None of the four new Lean files of the repository holds `#eval` or `#reduce`.
   The session's search of 18:14:47 lists the scratch folders it read, the subagent's scratch folder among them (40
   files ending in `.lean`, none with such a line). In those folders exactly six files ending in `.lean` hold such
   a line: copies written by the two runs of the session's sample of the checker as inputs of the Python checker's
   text scan (the literal `(2 : Nat) + 2`, no stage), which refused each (cases U7, U8 and V2, once per run); no
   Lean process was given one of them (`orchestrator_checks/no_eval_check_output.txt`). That search did not read
   the 186 source files of the nanoda snapshot (step 1 of that check refuses a source in which a line begins with
   such a command) or folders made after it; it is repeated before the placement, and
   `orchestrator_checks/no_eval_check_before_placement_output.txt` lists what that run read and found.
   The driver's `KernelAudit.lean` and the subagent's inventory file each hold one `run_cmd`, the inherited drivers'
   way of reading the compiled environment: it runs the audit's own program over the declarations and evaluates no
   stage.
6. **What the kernel checks, and what it does not.** The kernel checks the eight theorems and the 56 other
   constants of the two modules, with everything they depend on. It does not check the report: sections 4 and 5 of
   the report describe the proofs in prose, and the only mechanical checks of that prose test citations, not
   deductions (`orchestrator_checks/cite_check_output.txt` and
   `orchestrator_checks/decl_cite_check_output.txt`, the session's, and the subagent's own under
   `subagent/report/`). The session checked the eight Lean theorems against the commission's contracts; it
   did not re-derive the deductions of the paper audit `docs/m2_larger_gap_first_contact_shared_curve_audit.md`,
   and neither party has seen the independent review that the commission cites.
7. **Replays, not rebuilds, in the runs of record.** See the paragraph in bold before item 1: the runs of record
   and the repository build of record show that the scripts pass on the committed sources with the build products
   that existed; they are not fresh builds. The fresh builds of the two modules from their final bytes are the
   subagent's last module builds and the session's serial build of item 9, and the session compared the compiled
   constants of the two (item 9).

## Failures and deviations, by party

- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 6b
  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement; in
  Phase 5 these audits count none of the following): five
  messages with more than one tool call (one in Phase 1 with two Edit calls on a scratch version of the count
  module; three in Phase 4, one with two read-only Bash calls and two with two Edit calls each on its scratch
  template of the report; one in Phase 6b with three Read calls on the report's second version); two
  error-flagged tool results (16:45:43 in Phase 1, a Bash command that ran several
  single-file searches and ended with exit status 1, by its log because the last search found nothing; 17:29:24 in
  Phase 1c, an Edit that the harness rejected because the file had not been read first, repeated after a Read);
  twelve commands that name a repository path in relative form (in Phase 3 the launch of the verifier, whose
  destination the brief prescribed relative to the checkout, and the five launches of the focused drivers, where
  the brief allowed the scripts' documented form; and six that only append log text, one in Phase 1, one in Phase
  2, two in Phase 3 and two in Phase 6); one `python3 --version` without `-I` in Phase 2, which runs no script; no
  command without the leading `cd`, none with a second `cd`, no git mutation, no network command, no `rm`; two
  compactions of its context, in Phase 3 (the mark in its record is stamped 17:59:30, between its launch of the
  verifier's run and that run's completion notice) and in Phase 6 (the mark is stamped 20:08:26). Its six Edit
  calls outside its scratch folder are on the two module files it was
  to write (the docstring changes of Phases 1b and 1c; one of the six is the rejected Edit). Its own logs under
  `subagent/logs/` list its breaches, failed commands and corrections, among them some that these audits do not
  count: a failed first compile attempt and a failed first conformance run in Phase 1, a loop of `diff` commands
  that failed in Phase 2 without an error flag, a Bash command sent before a completion notice in Phase 1b, and
  corrections of times and counts in its own logs and hand-backs. They list the same five messages with more than
  one tool call. They count the relative forms by another rule; section 9 of the report gives both counts as they
  stood when it was written. The report's second version held three errors that the subagent found itself in
  Phase 6, one of them material (a sentence that could be read as saying that the fifth count theorem proves that
  no such cell or pair exists); its re-reading in Phase 6b corrected six further inaccuracies; and the third
  version did not yet list the Phase 6b message with three Read calls, which the subagent found after it had
  generated that version. The report as placed is its fourth version. Each placed copy of its logs is closed by a
  line that gives the time at which it ends; what it logged after that is in its hand-backs.
- **The session**: `process/my_failures.txt` lists its own failures, slips and corrections in order. Among them:
  the first brief prescribed for a module docstring an inaccurate sentence (that of the two short-gap consequences
  only the one at `v = u + ρ + 4` was new), which the subagent wrote as prescribed and corrected in Phase 1b on the
  session's finding; a note of the first brief named an inherited theorem that the two short gaps do not need,
  found by the subagent; the session's message of Phase 1c gave an incomplete list of the lap indices in
  `VisitCount.lean`, found by the subagent; the first run of its conformance file failed on one of its own
  examples (item 8 above); one search of its own ran over a list of Lean files that was too wide and included
  copies inside earlier evidence folders (every hit it displayed lay under `TurmiteLean/`); it did not run its
  privacy counts on the first brief before sending it (run afterwards: every count 0); its figures for the report's
  first version held three errors, corrected in an addendum (that it had not read the proofs of inherited
  theorems, where it had read inherited sources that hold proofs; a wrong cross-reference; "three rounds" of
  docstring changes where there were two), and the report's first version took two of them over; several of its
  own tools missed something at their first run and were patched, the first versions kept (the audit tool, the
  listing of its own processes, the extraction of hand-backs, the listing of its displays of inherited sources);
  two of its commands held a second `cd` (those that made the inputs folders of Phases 4 and 6 read-only); it
  wrote four clock times into a note of its own before the output that gives them was displayed, and a count into
  its clock from memory (fifteen for thirteen), each corrected in its next command; one display in its own tool
  output showed ten characters of the subagent's harness identifier; the versions of this README, of
  `nanoda/README.md` and of the commit message that the subagent read in Phase 5 (the first, the second and the
  first) held the thirteen inaccuracies that its reading found, two of them material, and the second versions of
  this README and of the commit message, which it read in Phase 6, held nine more, all minor
  (`process/session_decisions_on_readings.txt`); and the session's reading of the report's second version found
  nothing, where the subagent then reported three errors in that version itself (the paragraph above).
- **Decisions of the session that the commission's text does not settle:** the two modules in one new sibling
  directory and the names of the eight theorems; eight public theorems (item 1 of the section above); S(y) without a
  definition; that the gap theorems keep the hypothesis `u < v`; the generated auxiliaries whose names are not
  private, left as Lean made them (item 2 of the section above); six private helpers of the frozen module
  `SharedBaseCurve.lean` proved again, statement and proof unchanged, in `ShortestGap.lean`, because a private
  declaration of one module cannot be used in another (the commission:
  "Private helpers in frozen modules are proof guides."; the
  byte comparison is `orchestrator_checks/helpers_and_conjunction_compare_output.txt`); a new focused driver under
  `scripts/plateau_first_contact_visit_count/`, modelled on the previous milestone's and counted among the
  commission's "focused evidence"; the signatures captured with proof terms printed; the disposable checkout as a
  local clone with the new files and the repository's build directory copied in, so that the verifier's run there
  replayed and did not rebuild; and the destinations of the five focused runs in scratch folders outside the
  repository, with byte copies placed here.

## Not in this folder

The export and the eight mutated exports of the nanoda check and its control fixtures (their digests are in
`nanoda/manifests/exports_and_fixtures.sha256`); compiled files; the disposable checkout; the tampered copies of the
controls and of the session's sample; the session's state-check script, which holds the patterns by which it
filters the author's untracked entries, and its three baseline lists (the tracked list can be rebuilt from the
parent commit; the digest of the private list is in `orchestrator_checks/untracked_list_digest.txt`); the names of
the author's untracked files. Of the subagent's scratch files, those that `process/subagent_staging/left_out.txt`
lists, each with its reason; that list is of its scratch folder as it stood at its last staging, and what it made
after that (its later checks) is neither placed nor listed: its hand-backs say what those checks showed (the
hand-backs up to the placement are under `process/`). Among the files listed: its status outputs, which name
untracked files of the author; the inputs of its controls and the files of the development destination (digest
listings stand for them); the full listings of its five `shasum -c` runs (summaries stand for them); its copies of
the baseline blobs; the tries, the superseded templates and the checks of the report's earlier versions; the
scripts and the outputs of its checks of the session's texts; and its earlier staging trees.
