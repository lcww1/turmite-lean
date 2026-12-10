# Brief — M2: all-gap visit criterion and public next-lap sharing — Phase 3 (the runs of record)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/agv_inputs_open/brief_agv.md`: paths, rules 1 to 16) and the Phase 2 brief stay in force with the changes stated
here. This brief is `P3/brief_agv_phase3.md`, `P3` = `SP/agv_inputs_phase3` (read-only). The commission wins over
every brief. Nothing here authorises a push, a tag, an amend, a change of an existing file or of one of the seven new
files (the two modules and the five driver files are FROZEN at the digests of section 1), staging, a commit, or any
network use. ONE tool call per message, as before.

## 1. What stands after Phase 2
Every clock time in this brief is GMT on 2026-12-09.
- Phase 2 is ACCEPTED: the five driver files stand as you handed them back (I saved your hand-back at 23:45:35).
  My script audit of your Phase 2 record: 36 tool calls (Bash 23, Read 9, Write 2, Edit 1, the hand-back), no message
  with more than one tool call, no command without the leading `cd`, none with a second `cd`, no git mutation, no
  network command.
- My comparison of the five files with the model after undoing the renames leaves these hunks, each of which I read:
  `KernelAudit.lean` 1 (the "taken unchanged from" comment), `TheoremStatements.lean` 3 (the comment line and the
  two `#check` targets), `check_outputs.py` 7 (docstring sentences that state the number or the names of the
  targets, and `TARGET_NAMES`), the shell driver 4 (header sentences). No finding.
- The two signatures that your development run captured equal my fixed targets as Lean printed them (my script,
  true for both); the captured file is the expected-statements file (86 lines, 5,998 bytes).
- Your development run's transcript and table against my own inventory (from the fresh objects of my isolated
  snapshot): 14 rows, none differing in name, kind or defining module; the 14 export roots of my nanoda check are
  the 14 names of your Phase 1 inventory.
- My own sample of the checker, generated at 23:30:59, before the driver folder existed, and run on tampered copies
  of your development outputs in scratch (Python only): 71 cases, 68 as wanted; the three others (a public theorem
  of a target's short name inside a nested namespace passes the lexical scan; a table row that names the other
  module for a public target passes; a module that also declares the other target's short name passes the scan) are
  limits of the model's unchanged code, the same as in the previous round. Nothing is to be changed for them.
- Your controls table as my script reads it: 44 rows; 30 checker rows (27 with exit status 1, C1 and C24 with 0, C23
  with 2), 12 scan rows (7 with exit status 1, 5 with 0), 2 shell rows (each exit status 2).
- My state check at 23:45:55: 20 status entries (the author's 17, the verbatim record, the module directory, the
  driver directory), nothing staged, no tracked file changed, the 11,095 tracked and 10,354 archive files of the
  baseline lists unchanged, the author-owned untracked list unchanged by count and digest.
- FROZEN from now on, with these digests (STOP if one differs at any check):
  - `TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean`: 206 lines, 15137 bytes, sha256 `283c75cb26af91adf9703ed5a2b5b683f9dc6f278564e3f6dee041aa4edcc0c7`
  - `TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean`: 227 lines, 16632 bytes, sha256 `5719caa3bcc4b8ae010013ee03883c5f695f437940a8e92c74a13c804e125e30`
  - `scripts/plateau_all_gap_sharing/KernelAudit.lean`: 82 lines, 5471 bytes, sha256 `08060059e1a3d088866c2f7f1d65f148c9a4ec638b26f1555bd3dc767849ef3a`
  - `scripts/plateau_all_gap_sharing/TheoremStatements.lean`: 8 lines, 806 bytes, sha256 `ac3382ff82652993d5c2954160f0125cea410fc4cbfaf7ff01c9f674c4354939`
  - `scripts/plateau_all_gap_sharing/check_outputs.py`: 527 lines, 29170 bytes, sha256 `c35129c8bfe8ea7c50933eb56791b82236a5f30c0befa0d2961c6042da2ffbc0`
  - `scripts/plateau_all_gap_sharing/expected_theorem_statements.txt`: 86 lines, 5998 bytes, sha256 `78fb17a42457cb4c9268a335662ed198bcafbe8cacc61e069e95a1d37449c9ab`
  - `scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh`: 513 lines, 35268 bytes, sha256 `723401bba4d0a1f920cf698269d4cc67d4e4fc560b82df11b93f3272e00f7834`

## 2. The task: seven runs, each ONCE, one after the other, and their comparisons
The commission: "Run the six inherited drivers serially, each into a fresh destination outside all archives. For scripts/verify_parity.sh use a fresh ordinary directory under docs/ in a disposable checkout with a destination name that does not end in _evidence. Use separate fresh scratch destinations for the five focused drivers. Compare the 39 standard output files byte-for-byte to the blobs at 0a9680af under docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/ before copying results into the new evidence. Use this mapping:"
and, for the new modules, "Build each new module explicitly and run the repository build serially on the M2."
The seventh run is the new focused driver's run of record.

Names used below (write every path out in full in your commands):
- `CK` = `/private/tmp/claude-501/s/287161708042/scratchpad/agv_checkout`: the DISPOSABLE CHECKOUT of the commission,
  which I made at 23:47:21 to 23:47:31 GMT on 2026-12-09. What it is, by my commands and their displayed outputs:
  - a local clone of the repository (`git clone --no-hardlinks`, no network) at `0a9680af` on a branch of the same
    name: 11,095 tracked files, an empty status, its HEAD tree `e49465603661ad42d584e887d2f9732988a1582f` equal to
    the repository's;
  - then byte copies of the eight new files (the two modules, the five driver files, the verbatim record): 8
    compared by sha256, 0 differing, modes 644; after that its status has exactly three lines;
  - then a copy of the repository's `.lake/build` (`cp -c -R`; 2,768 files; `.lake` is ignored by git), so that the
    verifier's Lake calls find the repository's build products instead of compiling every module again;
  - the verifier's destination does not exist in it; it holds none of the author's untracked files.
  It is not the repository: nothing in it is ever staged, committed or placed, and it is discarded with the scratch
  folder. You write NOTHING in it yourself: the one thing that writes there is run 1.
- `PD` = `docs/m2_all_gap_sharing_parity_outputs`, relative to `CK` (absolute
  `CK/docs/m2_all_gap_sharing_parity_outputs`): the commission's
  "a fresh ordinary directory under docs/ in a disposable checkout with a destination name that does not end in _evidence".
  It does not exist. The accepted verifier resolves its destination against the tree it stands in, which it finds
  from its own path (`cd "$(dirname "$0")/.."`), so run 1 names the script by its absolute path in `CK` and needs no
  second `cd`.
- `REC` = `/private/tmp/claude-501/s/287161708042/scratchpad/agv_record`: an EMPTY directory that I created at
  the same time (the same script, 23:47:21 to 23:47:31 GMT) for the six focused runs, outside the repository, outside `CK` and outside every archive (no directory
  on the chain from it up to `/` directly holds a `toolchain.txt`, by my check at that time). The six destinations:
  `REC/focused_f2_f3`, `REC/focused_top_right_cell`, `REC/focused_lower_row_separation`,
  `REC/focused_south_support_side`, `REC/focused_first_contact_visit_count` and `REC/focused_all_gap_sharing`. None
  exists.
- `PAR` = `docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence` in the repository (its ROOT holds the
  fourteen outputs and `verify_parity_output.txt` of the previous run of the verifier); `F23` =
  `PAR/focused_f2_f3`; `TRC` = `PAR/focused_top_right_cell`; `LRS` = `PAR/focused_lower_row_separation`; `SSS` =
  `PAR/focused_south_support_side`; `FCV` = `PAR/focused`. `BASE` = `0a9680affec2892970485187bed6015164346875`
  (HEAD; it will be the parent of the milestone's commit). The commission's mapping, which these names follow:
  "verify_parity                  archive root, 14 standard outputs"; "plateau_slide_failure          focused_f2_f3/, 5"; "plateau_top_right_cell         focused_top_right_cell/, 5"; "plateau_lower_row_separation   focused_lower_row_separation/, 5"; "plateau_south_support_side     focused_south_support_side/, 5"; "plateau_first_contact_visit_count   focused/, 5".
- In this phase rule 8 is extended by exactly this: you may list and read the FOURTEEN named files of `PAR` below
  and `PAR/verify_parity_output.txt`, the FIVE files of `F23`, of `TRC`, of `LRS`, of `SSS` and of `FCV`, in the
  working tree and as blobs of `BASE`, and nothing else of that folder; you may read
  `CK/docs/m2_all_gap_sharing_parity_outputs` and the six destinations under `REC` once they exist. Rule 4 is
  extended by exactly this: the two read-only commands
  `git -C /private/tmp/claude-501/s/287161708042/scratchpad/agv_checkout --no-optional-locks status --porcelain`
  and `git -C /private/tmp/claude-501/s/287161708042/scratchpad/agv_checkout --no-optional-locks diff --stat`
  (the checkout holds none of the author's untracked files, so its status lines are not private).

The fourteen names: `toolchain.txt`; `kernel_axiom_audit.txt`, `theorem_statements.txt`; and with each of the
prefixes `highways_`, `plateau_`, `plateau_separation_`, `plateau_first_contact_`, `plateau_terminal_sliding_` the
two files `<prefix>kernel_axiom_audit.txt` and `<prefix>theorem_statements.txt`; and
`plateau_terminal_sliding_kernel_identities.txt`. The five names of `F23`: `toolchain.txt` and
`plateau_slide_failure_kernel_axiom_audit.txt`, `plateau_slide_failure_kernel_declarations.txt`,
`plateau_slide_failure_kernel_identities.txt`, `plateau_slide_failure_theorem_statements.txt`. The five names of
`TRC`: `toolchain.txt` and the four `plateau_top_right_cell_*` files with the same four endings. The five names of
`LRS`: `toolchain.txt` and the four `plateau_lower_row_separation_*` files with the same four endings. The five names
of `SSS`: `toolchain.txt` and the four `plateau_south_support_side_*` files with the same four endings. The five
names of `FCV`: `toolchain.txt` and the four `plateau_first_contact_visit_count_*` files with the same four endings.
That is 14 + 5 × 5 = 39 files, the commission's "39 standard output files".

The commission has the comparison come "before copying results into the new evidence":
YOU compare; you copy nothing into the repository. I place the copies in the new evidence folder later, from the
destinations, with their digests.

### Steps (one tool call per message; clock readings by command; every output you need later is redirected to a file under `A` by the command itself)
0. Preflight, read-only: `date -u`; HEAD, branch; the status per rule 4 (expected 20 lines; nothing staged:
   `diff --cached --stat` empty; `diff --stat` empty); the digests of the seven frozen files (section 1), in the
   repository AND in `CK` — STOP if one differs; FRESHNESS, each by its own command and each recorded: `ls -la` of the
   absolute `PD` path fails with `No such file or directory`; a listing of the NAMES in `CK/docs` (`ls` of the one
   directory, no recursion) filtered case-insensitively for `all_gap` shows exactly ONE name, the record
   `m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md`; the same listing of the NAMES in the
   repository's `docs/` shows the same ONE name; `git -C /Users/liamwelsh/Claude/turmite-lean ls-files` filtered for
   `all_gap` (case-insensitively) is empty; the status of `CK` (the first command of the rule 4 extension) shows
   exactly three lines, `?? TurmiteLean/Highways/PlateauAllGapSharing/`,
   `?? docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md` and
   `?? scripts/plateau_all_gap_sharing/`; `ls -la` of `REC` shows an empty directory; `ls -la` of each of the six
   destinations under `REC` fails.
1. RUN 1, THE ACCEPTED VERIFIER, ONCE, in the disposable checkout (the destination is given relative to the tree the
   script stands in, as its usage line writes it; the script by its absolute path in `CK`):
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_parity_start.txt && EVIDENCE=docs/m2_all_gap_sharing_parity_outputs nice -n 19 sh /private/tmp/claude-501/s/287161708042/scratchpad/agv_checkout/scripts/verify_parity.sh > A/record_parity_run.txt 2>&1; echo "exit $?" > A/record_parity_exit.txt; date -u >> A/record_parity_exit.txt`
   (with `A` written out as the absolute path), started with the BACKGROUND option (by my notes of earlier rounds a
   full run took between three and four minutes). NO Bash command between the launch and the harness's completion
   notice. If it fails or stops, you do NOT rerun it and you do NOT clean up — STOP and hand back with the output.
2. After the notice: the exit status; the last line (`verify_parity: PASS` expected); the number of lines; every
   line containing `warning` or `error` (case-insensitive; expected none — report each one verbatim if any).
3. The destination: a listing of `CK/docs/m2_all_gap_sharing_parity_outputs` (names, sizes, modes): exactly the
   fourteen names, nothing else. For each of the fourteen: `cmp` against the repository's working-tree file
   `PAR/<name>` AND a comparison of its sha256 with the sha256 of the blob `BASE:PAR/<name>` (`git -C
   /Users/liamwelsh/Claude/turmite-lean cat-file blob` piped to `shasum -a 256`, or a small `python3 -I` script of
   yours that starts only that git process). A table: name, bytes, sha256, identical to the working-tree file
   (yes/no), identical to the baseline blob (yes/no). Then compare `A/record_parity_run.txt` with
   `PAR/verify_parity_output.txt` line by line and report every differing line (none, or which).
4. What run 1 changed: in `CK`, the status (expected one line more than in step 0:
   `?? docs/m2_all_gap_sharing_parity_outputs/`) and `diff --stat` (expected empty: the verifier regenerates
   `scripts/*/TheoremStatements.lean` files of its own and is expected to write the same bytes); in the REPOSITORY,
   the status per rule 4 (the 20 lines of step 0), `diff --stat` empty, nothing staged; the digests of the seven
   frozen files again, in both trees.
5. RUNS 2 TO 6, THE FIVE INHERITED FOCUSED DRIVERS, each ONCE, one after the other, from the repository (the script
   path repository-relative, the usage form — a stated exception to rule 1's absolute paths; the destination
   absolute). Each is ONE command of this shape, with `<tag>`, `<destination>` and `<script>` from the table:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_<tag>_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/agv_record/<destination> nice -n 19 sh <script> > A/record_<tag>_run.txt 2>&1; echo "exit $?" > A/record_<tag>_exit.txt; date -u >> A/record_<tag>_exit.txt`

   | run | tag | destination | script | last line expected | compare with |
   |---|---|---|---|---|---|
   | 2 | `f2f3` | `focused_f2_f3` | `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` | `verify_plateau_slide_failure: PASS` | `F23` |
   | 3 | `trc` | `focused_top_right_cell` | `scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` | `verify_plateau_top_right_cell: PASS` | `TRC` |
   | 4 | `lrs` | `focused_lower_row_separation` | `scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` | `verify_plateau_lower_row_separation: PASS` | `LRS` |
   | 5 | `sss` | `focused_south_support_side` | `scripts/plateau_south_support_side/verify_plateau_south_support_side.sh` | `verify_plateau_south_support_side: PASS` | `SSS` |
   | 6 | `fcv` | `focused_first_contact_visit_count` | `scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh` | `verify_plateau_first_contact_visit_count: PASS` | `FCV` |

   After EACH run and BEFORE the next: the exit status; the last line; the number of lines; every line containing
   `warning` or `error`; a listing of the destination (exactly the five names); for each file, bytes and sha256,
   `cmp` against the working-tree file of the compare folder and the sha256 of the blob `BASE:<folder>/<name>`. A
   table as in step 3. On a failure or a refusal of a run STOP: no rerun, no cleanup.
6. RUN 7, THE NEW FOCUSED DRIVER, ONCE, after run 6 and its comparison:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_agv_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/agv_record/focused_all_gap_sharing nice -n 19 sh scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh > A/record_agv_run.txt 2>&1; echo "exit $?" > A/record_agv_exit.txt; date -u >> A/record_agv_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
7. After it: the exit status; the last line (`verify_plateau_all_gap_sharing: PASS` expected); the number of lines;
   every line containing `warning` or `error`; a listing of the destination (exactly five files: `toolchain.txt` and
   the four `plateau_all_gap_sharing_*` files); for each, bytes and sha256, and `cmp` against the same-named file of
   your last successful development run (expected identical: say so per file, or report the difference).
8. THE REPOSITORY BUILD OF RECORD, ONCE, after step 7:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_build_start.txt && nice -n 19 lake build > A/record_build_run.txt 2>&1; echo "exit $?" > A/record_build_exit.txt; date -u >> A/record_build_exit.txt`
   (with `A` written out), BACKGROUND option if it may exceed two minutes. Report the exit status, the last line and
   every line containing `warning` or `error`. (By your Phase 1 account the default target does not reach the new
   directory, so this build does not compile the two new modules; their explicit builds of record are the new
   driver's own in run 7: say which lines of `A/record_agv_run.txt` show them.)
9. State check, read-only: the status per rule 4 (the 20 lines of step 0); nothing staged; `diff --stat` empty;
   `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_agv/tracked.sha256` with the
   repository as working directory, its output redirected to a file under `A` (count the OK lines; every line OK);
   the digests of the seven frozen files a last time; the status and `diff --stat` of `CK` a last time.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A frozen digest differs. A destination is not fresh
in step 0. A run fails or is refused (no rerun, no cleanup). An output of the fourteen or of one of the five fives
differs from its baseline blob (report it; change nothing). The status of the repository or of `CK` shows an entry
that this brief does not expect.

## Hand-back 3 (final message; concise, by item)
First line `PHASE 3 COMPLETE: seven runs of record passed; fourteen and five times five outputs identical to their baseline blobs; nothing staged`
or `STOPPED: ...`. Then: step 0's freshness results; run 1 (start, end, exit, last line, lines, warning/error
lines); the table of the fourteen; the comparison of the run output with the earlier one; step 4; runs 2 to 6 (each:
start, end, exit, last line, lines) and their five tables of five; run 7 (start, end, exit, last line, lines), its
five files and their comparison with the development run; the repository build of step 8; the state check; every
failure, breach and harness display with its clock reading — count your messages with more than one tool call, your
commands with a relative repository path (the stated exceptions of steps 5 and 6 are named as such) and your
commands with a second `cd` before you write a number; whether your context was compacted; what you did NOT do.
