# Evidence — M2: the top-right footprint cell differs from every first-contact cell, kernel-checked

This folder belongs to the commit that adds it, on the branch `lean/m2-top-right-cell-first-contact-2026-12-05`,
whose parent is `d1a25f270b56f988d84e54ae7ff584ecab3006e4`. The commission is recorded verbatim in
`docs/m2_top_right_cell_first_contact_instruction_verbatim.md`; the proof report is
`docs/m2_top_right_cell_first_contact_report.md`. This README was written by the orchestrating session (Claude
Fable 5.2). It is the evidence manifest in words: the sources and their hashes, the commands that were run and their
results, who made each part, and what the checks do and do not show. `MANIFEST.sha256` beside it lists every file of
the milestone except itself: sha256, size in bytes, repository-relative path. Times are GMT on 2026-12-05.

## What the milestone adds

One public theorem, with eight private helpers and fifteen auxiliaries that Lean generated, in one new module,
`TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean`, kernel-checked by the pinned Lean 4.34.1:
`topRight_cell_ne_first_contact`, a checked proof of the commission's statement contract. For
odd return indices `u < v` of the blank trajectory with `BlankReturnDataEq u v` and `FirstSinglePass u v ρ` it gives
a witness cell, chosen before `y`, that is top-right in the half-open walk footprint between the return times of `u`
and `v` (it lies in the footprint, no cell of the footprint lies above it and none to its right in its row), which
the walk departs from exactly once in that interval and which differs from every cell `y` with `SinglePass u v ρ y`.
That the two maxima identify one cell is a short paper remark; the theorem does not state it. It is a CONDITIONAL
local result, uniform in ρ. In the commission's words: "The reachability obstruction for ρ ≥ 4 remains open.";
"Whether c★ = x remains open in general."; "The commission supplies no base anchor, terminal-pair example or
exclusion, or reachability conclusion." A separate focused driver for the new declarations is added under
`scripts/plateau_top_right_cell/` (five files). No existing file is changed: the reviewed note
`docs/m2_rho_ge_four_audit_corrections_note.md`, the accepted verifier `scripts/verify_parity.sh` and the F2/F3
driver `scripts/plateau_slide_failure/` are byte-identical to the parent commit.

## Sources and their hashes

The seven files that were in place before the runs of record, as they are committed (lines, bytes, sha256):

| file | lines | bytes | sha256 |
|---|---|---|---|
| `docs/m2_top_right_cell_first_contact_instruction_verbatim.md` | 61 | 13,402 | `2de459a065124d6f06d277c97dd4b5bf8b6a65d582331c5f6137639e695663be` |
| `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` | 284 | 19,698 | `ae0c51e0a7cd452c47d2fd8108ea4d7090bf1d032ace0cb3718bfe3759b0fb64` |
| `scripts/plateau_top_right_cell/KernelAudit.lean` | 81 | 5,381 | `c169195d9de0a0e6727f5e407e3915510f0120ffeb2e37d10665cbdf8ee63824` |
| `scripts/plateau_top_right_cell/TheoremStatements.lean` | 5 | 353 | `65e49376322aeb950bbdfa8d5b7a353715cf2cb56395e7d082ee0d15405e2454` |
| `scripts/plateau_top_right_cell/check_outputs.py` | 527 | 28,991 | `6983eff6ee9d15b73769a614eaa66f6bf962e245e4cf9c27e1a292dfe579fd56` |
| `scripts/plateau_top_right_cell/expected_theorem_statements.txt` | 43 | 3,016 | `eb2ebc4a009932f3923557a7409496cf1f75c2fa45d2f821ce8114ef29a7d038` |
| `scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` | 510 | 34,793 | `7e6c5bde9c66ba9028356d5d21457742f006f7e810e3b2bac17a920dfdabff1d` |

The module did not change after the session's nanoda check (16:21 to 16:24): at 17:01:48, after the runs of record,
the 181 source files of that check's isolated snapshot were byte-identical to the working tree
(`nanoda/step_outputs/root_and_source_checks_on_record_output.txt`). The module and the five driver files were
frozen before the runs of record (their digests are in the Phase 3 brief) and re-hashed by the session at 17:02:14,
after the runs: unchanged (the last block of `orchestrator_checks/my_checker_run_on_record_output.txt`). The
snapshot is listed with hashes in `nanoda/manifests/snapshot.sha256`; its export (25,408,257 bytes, sha256
`f2210aede5c23f2075064e7068d6e5f76d09dbcad8ae2a9011630948c5536e1d`) is not committed, and its hash is in
`nanoda/manifests/exports_and_fixtures.sha256`.

## Commands and results

Items 1 to 4 were run from the repository root; the nanoda check of item 5 ran on its isolated snapshot in a
scratch folder (`nanoda/README.md`). All ran on the M2. Each command of items 1 to 4 was started under
`nice -n 19`; the scripts of item 5 start each Lean, exporter and nanoda process under `nice -n 19`
(`nanoda/scripts/common.py`, `nanoda/scripts/s02_build.py`). No two of these commands ran at the same time: the
session's listing from its copy of the subagent's record (`orchestrator_checks/subagent_process_commands_output.txt`)
shows fourteen Bash commands of the subagent that start Lake, Lean, the verifier or a focused driver, fifteen starts
in all, each start with `nice -n 19` in front and each command ended before the next began. One of the fourteen
belongs to its controls and starts the new driver twice (C15 and C16); the driver refused at its guard both times
(`subagent/controls/results.txt`). The listing reads the subagent's Bash commands: a process started inside a
script file would not be seen by it. The session's commands ran before the subagent's first phase or between two of
its phases, by the stamps of the session's record (item O of its figures,
`process/briefs/phase5/session_figures_addendum.txt`; the session's listing of its own commands is
`orchestrator_checks/my_process_commands_output.txt`). Outside these items the session ran `lake --version` once,
without `nice` (`process/my_failures.txt`, item 2). Where a path is written `<scratch>`, the run's destination or
capture file lay in a scratch folder outside the repository, and byte copies are placed here.

1. **The accepted verifier, once** (the subagent's run, 16:48:32 to 16:52:17, exit 0, last line
   `verify_parity: PASS`):
   `EVIDENCE=docs/m2_top_right_cell_first_contact_evidence nice -n 19 sh scripts/verify_parity.sh`.
   It wrote the fourteen files beside this README into this folder, which did not exist before; its captured output
   is `verify_parity_output.txt` (98,805 bytes, 1,182 lines). All fourteen are byte-identical to the same-named files
   of `docs/m2_plateau_mask_arcs_slide_failure_evidence/` as blobs of the parent commit, and the captured output
   equals that folder's `verify_parity_output.txt` (`orchestrator_checks/outputs_identity_check_output.txt`; the
   subagent's own comparison is under `subagent/`). The run also rewrote six tracked
   `scripts/*/TheoremStatements.lean` files with unchanged bytes. By modification times it wrote no other file
   outside `.git` and `.lake` and none under `.lake`; the check does not look inside `.git`
   (`orchestrator_checks/record_run_writes_check_run1_output.txt`).
2. **The F2/F3 focused driver, once** (the subagent's run, 16:53:23 to 16:53:33, exit 0, last line
   `verify_plateau_slide_failure: PASS`):
   `EVIDENCE=<scratch>/focused_f2_f3 nice -n 19 sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`.
   Its five outputs are placed in `focused_f2_f3/`, its captured output and its start and end files in
   `focused_f2_f3_run/`. All five are byte-identical to the same-named files of
   `docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/focused/` as blobs of the parent commit.
3. **The new focused driver, once** (the subagent's run, 16:54:04 to 16:54:11, exit 0, last line
   `verify_plateau_top_right_cell: PASS`):
   `EVIDENCE=<scratch>/focused_top_right_cell nice -n 19 sh
   scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` (one line).
   Its five outputs — the new theorem's checks, recorded apart from the inherited ones — are the toolchain record,
   the kernel dependency audit of every constant that the new module defines (the transcript), the identity stream
   with exact kernel identities and dependencies, the table of kinds and defining modules, and the captured
   signature; they are placed in `focused/`, the run's captured output and its start and end files in
   `focused_run/`. The audit finds
   24 constants, all theorems: the 1 public theorem, 8 private helpers and 15 auxiliaries that Lean generated
   (`<theorem>._proof_1_k`), all defined by `FirstContact`; only `propext`, `Classical.choice` and `Quot.sound` occur
   as dependencies; the captured signature equals `scripts/plateau_top_right_cell/expected_theorem_statements.txt`
   byte for byte.
4. **The session's statement checks.** `orchestrator_checks/targets_fixed.lean.txt` (the proposition, fixed before
   the first brief) and `orchestrator_checks/conform_orch.lean.txt`, each elaborated once with
   `nice -n 19 lake env lean <file>` (15:47:58 to 15:48:02 and 16:20:38 to 16:20:41, both exit 0). The second holds
   four `example`s, all accepted: the fixed proposition closed verbatim by the theorem; the commission's contract in
   the commission's notation (`TopRight`, `t`, `F` as local abbreviations); the commissioned case (`4 ≤ ρ` and
   `¬ BlankReturnDataEq (u + 2) (v + 2)` as further hypotheses); and that case at ρ = 4. To re-run one of them, copy
   the `.lean.txt` file to a name ending in `.lean` outside `docs/` and elaborate it. The subagent's own conformance
   file and its output are `subagent/phase1/conform.lean.txt` and `conform_out.txt`.
5. **The session's exporter and nanoda check** (16:21:13 to 16:24:02; commands and scripts in `nanoda/`):
   `Checked 3421 declarations with no errors`; its 24 export roots, its inventory, the new driver's audit and the
   subagent's inventory of its first phase (`subagent/phase1/inventory_out_run2.txt`, its second run; the first
   failed and is kept beside it) name the same 24 constants. `nanoda/README.md` gives method, controls and limits.
   It is independent of Lean's kernel in implementation; it is not an independent party's check. After the runs of
   record the session also compared, with one `lean --run` process of the pinned binary (17:02:55 to 17:03:03,
   exit 0: `nanoda/step_outputs/olean_compare_times.txt`), the compiled module of the repository's build with the
   one of its own fresh build: 24 constants in both, all 24 with identical type, value and remaining data. The two
   compiled files differ as bytes (`orchestrator_checks/olean_bytes_compare_output.txt`).

The subagent's builds of the module and of the repository, with their commands, times and exit statuses, are in the
report (section 6.1) and in its logs under `subagent/`. The repository build's default target does not import the
new module; the explicit module build, the explicit compilation and the focused driver compile it (the report says
so from the build logs).

## Who did what

- **The author** issued the commission as one pasted text.
- **The subagent** (Claude Opus 5.5, one agent for the whole milestone, briefed phase by phase) wrote the module, the
  five driver files and the report other than its section 5, ran the builds, the driver's development run and
  controls and the three runs above. Its files are under `subagent/` and `process/subagent_staging/`; the captured
  outputs and the start and end files of its three runs are in `verify_parity_output.txt`, `parity_run/`,
  `focused_f2_f3_run/` and `focused_run/`.
- **The orchestrating session** fixed the statement before the first brief, wrote the briefs, read the module in
  full and the driver as a difference against its model, ran its own checks (above and below), created the branch,
  placed the verbatim record, wrote section 5 of the report (the two replacement passages), this README, the
  manifest and the commit message, and placed the files of this folder other than the fourteen. It proved nothing
  in Lean.

## The parts of this folder

- **The fourteen files beside this README** (`toolchain.txt`, six pairs `*kernel_axiom_audit.txt` /
  `*theorem_statements.txt`, `plateau_terminal_sliding_kernel_identities.txt`): item 1 above.
- **`focused_f2_f3/`, `focused_f2_f3_run/`**: item 2. **`focused/`, `focused_run/`**: item 3. **`parity_run/`**: the
  start and end files of item 1.
- **`nanoda/`**: item 5.
- **`orchestrator_checks/`** holds the session's other checks: the state check at the launch
  (`check_at_launch_output.txt`), after each phase (`check_after_phase*_output.txt`) and before the placement
  (`check_before_final_placement_output.txt`) and the digest of the private baseline list
  (`untracked_list_digest.txt`); the fixed statement and its conformance (`targets_fixed.lean.txt`,
  `conform_orch.lean.txt`, `conform_orch_out.txt`, `pp_compare_output.txt`,
  `signatures_vs_targets_output_record.txt`); the comparison of the driver with its model
  (`driver_vs_model_output.txt`); the session's sample of the driver's checker (`my_checker_sample_trf.py`,
  `my_checker_sample_output_1.txt`) and its own run of the checker on the run of record
  (`my_checker_run_on_record_output.txt`); the checks of the three runs (`outputs_identity_check_output.txt`, the two
  `record_run_writes_check_*_output.txt`); the byte comparison of the two compiled module files
  (`olean_bytes_compare_output.txt`); the listing, from the session's copy of the subagent's record, of the
  subagent's commands that start Lake, Lean, the verifier or a focused driver
  (`subagent_process_commands_output.txt`, made by `subagent_process_commands_trf.py`) and the like listing of the
  session's own commands (`my_process_commands_output.txt`, made by `my_process_commands_trf.py`); the searches for
  `#eval` and `#reduce` (`no_eval_check_output.txt` and, before
  the placement, `no_eval_check_before_placement_output.txt`); the name search behind two sentences of the report's
  section 5 (`declaration_name_search_output.txt`); the cite check of the replacement passages
  (`passages_cite_check_output.txt` for the version in the report; `passages_v4_cite_check_output.txt` and
  `passages_v5_cite_check_output.txt` for two earlier versions); the mechanical check of the report's text
  (`main_text_check_output.txt` for the report as placed; `main_text_check_output_v1.txt` and
  `main_text_check_output_v2.txt` for its first two versions); and the checks of the subagent's staging trees
  (`check_subagent_stage_*_output.txt`). Outputs with `superseded` in their names are earlier runs of a check whose
  script the session then corrected.
- **`process/`** holds how the work went: the briefs with their input files (`briefs/`; among the inputs are the
  session's figures, its reviews and the earlier versions of this README, of `nanoda/README.md`, of the commit
  message and of the passages), the session's messages to the subagent (`messages_to_subagent.txt`), its clock
  (`orchestrator_clock.txt`), its script audits of the subagent's record (`orchestrator_transcript_audits.txt`), its
  own failure list (`my_failures.txt`), its decisions on the subagent's readings of its texts
  (`session_decisions_on_readings.txt`), three early versions of its passages (`session_text_versions/`), the
  subagent's records of its staging (`subagent_staging/`: its list of the files it did not place, with reasons, its
  notes, map and manifest), the scripts the session used and the commit message (`commit_message.txt`). These files
  end with the placement: the subagent's check of the placed tree, the commit and the session's checks after it are
  reported to the author and cannot be in this folder.
- **`subagent/`** holds the subagent's logs (each placed copy is closed by a line that says where it ends), build
  and compile logs, conformance files, inventory, the driver's development (the generator, the replacement list, the
  differences against the model, the development run), the controls, the files of its three runs, and under
  `report/` how the report was built and read (the builder and its template, the figure extractor, the claims list,
  the changes between versions, its mechanical checks and its readings of the session's texts).

## What the checks show, and their limits

1. **The statement is the commissioned one.** The session wrote the proposition before the first brief and
   elaborated it against the baseline sources; it is closed, verbatim, by the subagent's theorem of the agreed name;
   the commission's contract in the commission's own notation is closed by the same theorem; the printed type equals
   the printed target; and the signature that the focused driver captured equals the target after the normalisation
   that `signatures_vs_targets_trf.py` states. The driver pins that signature byte for byte to
   `scripts/plateau_top_right_cell/expected_theorem_statements.txt`; this pin trusts the expected file, which is
   fixed by the commit and by the session's comparison with its target.
2. **The public surface is the one theorem.** The driver's source scan rejects, outside comments and string
   literals, the declaration and command words on its list (`def`, `abbrev`, `instance`, `structure`, `inductive`,
   `class`, `opaque`, `notation`, `macro`, `syntax`, `elab`, `attribute` and the others that the head of
   `check_outputs.py` lists) and every public theorem whose name is not the target's short name. It is a lexical
   test against lists, not a Lean parser: a command on none of its lists is not recognised by it. A constant that
   such a command declared would still be audited by defining module, and check W9 admits, besides the target, only
   private declarations of the namespace (theorems, or definitions, which it would report: it reports none) and
   constants whose name extends one of these by exactly one component of the shape `_proof_i_j`. The session's
   sample of the checker (53 cases, 52 as wanted) found one limit of the scan: it passes a second public theorem of
   the target's short name inside a nested namespace (case U10); the audit record of such a declaration is refused
   by W9 (case N5). The driver reports the numbers of private declarations and auxiliaries (8 and 15) and does not
   pin them; the same 24 names are the roots of the nanoda check.
3. **Exclusions.** In the module the same scan rejects the whole words `sorry`, `admit`, `axiom`, `native_decide`,
   `unsafe` and `implemented_by` and the strings `#eval`, `#reduce`, `#compile`, `run_cmd`, `run_elab`, `run_meta`,
   `builtin_initialize` and `set_option` anywhere in the text, comments included; it passed in the run of record
   (`focused_run/focused_run_output.txt`). The kernel audit of the 24 constants finds no axiom dependency outside
   `propext`, `Classical.choice` and `Quot.sound`, and the nanoda check admits exactly these three as axioms of the
   export.
4. **Preservation.** The session hashed every tracked file of the parent commit (9,077 paths, among them its 816
   paths ending in `.lean`, every earlier report and every earlier evidence folder), the 8,374 tracked files of the
   111 inherited archive directories and the author's 1,514 untracked files before the work, and re-hashed all three
   lists after each phase and before the placement: unchanged each time, with no status entry under the 111
   directories (`orchestrator_checks/check_after_phase*_output.txt` and
   `orchestrator_checks/check_before_final_placement_output.txt`). The session did not single out the frozen M6
   files that the commission names: they are tracked paths of the parent and so lie in the list of 9,077. The
   comparison of the commit's tree with the parent's by path, mode and blob is made by the session after the commit
   and reported to the author; it cannot be in this folder.
5. **No stage evaluation.** None of the three new Lean files of the repository holds `#eval` or `#reduce`. The
   session's search of 17:03:40 lists the scratch folders it read, the subagent's scratch folder among them (14
   files ending in `.lean`, none with such a line). In those folders exactly three files ending in `.lean` hold such
   a line: copies written by the session's sample of the checker as inputs of the Python checker's text scan (the
   literal `(2 : Nat) + 2`, no stage), which refused each; no Lean process was given one of them
   (`no_eval_check_output.txt`, `process/my_failures.txt` item 9). That search did not read the 181 source files of
   the nanoda snapshot (step 1 of that check refuses a source in which a line begins with such a command) or
   folders made after it; it was repeated before the placement, and
   `no_eval_check_before_placement_output.txt` lists what that run read and found. The subagent's own count of its
   scratch files is in the report (section 8).

## Failures and deviations, by party

- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 6
  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): five
  messages with two tool calls each (two edits of one of its scratch files at 16:35:12 in Phase 2, at 17:24:10 in
  Phase 4, at 18:15:43 in Phase 5 and at 19:07:00 in Phase 6; two reads of the session's input files at 17:50:24
  in Phase 5); four
  error-flagged tool results (Phase 1: 16:07:34 and 16:12:43; Phase 3: two Reads, 16:51:38 and 16:52:03, of an exit
  file that the first run had not yet written); three commands that name a repository path in relative form, the
  three run commands of Phase 3, which the brief excepted; no command without the leading `cd`, none with a second
  `cd`, no git mutation, no network command, no `rm`. Its own logs under `subagent/logs/` list its breaches and
  failed commands, among them some that these audits do not count; section 8 of the report sets the two side by
  side.
- **The session**: `process/my_failures.txt` lists its own failures, slips and corrections in order.

## Not in this folder

The export and the mutated export of the nanoda check and its control fixtures (their digests are in
`nanoda/manifests/exports_and_fixtures.sha256`); compiled files; the tampered copies of the controls and of the
session's sample; the session's state-check script, which holds the patterns by which it filters the author's
untracked entries, and its three baseline lists (the tracked list can be rebuilt from the parent commit; the digest
of the private list is in `orchestrator_checks/untracked_list_digest.txt`); the names of the author's untracked
files. Of the subagent's scratch files, those that `process/subagent_staging/left_out.txt` lists, each with its
reason; among them its status outputs, which name untracked files of the author; the inputs of its controls and the
files of the development destination (digest listings stand for them); empty control outputs; the three full
listings of its `shasum -c` runs over the tracked list (summaries stand for them); and superseded files of its
report building and staging. In `process/orchestrator_clock.txt` two strings of one line
are withheld and marked as such: the machine's host name and the first characters of the session's identifier.
