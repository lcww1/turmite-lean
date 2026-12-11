# Brief — M2: the north-edge history criterion at the shortest strict gap — Phase 3 (the runs of record)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/neh_inputs_open/brief_neh.md`: paths, rules 1 to 16) and the Phase 2 brief stay in force with the changes stated
here. This brief is `P3/brief_neh_phase3.md`, `P3` = `SP/neh_inputs_phase3` (read-only). The commission wins over
every brief. Nothing here authorises a push, a tag, an amend, a change of an existing file or of one of the seven new
files (the two modules and the five driver files are FROZEN at the digests of section 1), staging, a commit, or any
network use. ONE tool call per message, as before.

## 1. What stands after Phase 2
Every clock time in this brief is GMT on 2026-12-10 unless it carries another date.
- Phase 2 is ACCEPTED: the five driver files stand as you handed them back (your hand-back 2 is stamped 23:36:03 in
  my record). My script audit of your Phase 2 record: 43 tool calls (Bash 24, Read 13, Write 5, the hand-back), no
  message with more than one tool call, no command without the leading `cd`, none with a second `cd`, none with a
  relative repository path, no git mutation, no network command, no error-flagged result. One command (23:21:44)
  calls `python3 --version` without `-I`: a version query, no script; note it in your conduct log as what it is.
- My comparison of the five files with the model after undoing the renames leaves these hunks, each of which I read:
  `KernelAudit.lean` 1 (the "taken unchanged from" comment), `TheoremStatements.lean` 3 (the comment line and the
  two `#check` targets), `check_outputs.py` 3 (the docstring line that names the targets, the docstring's sample
  line `Declarations by defining module`, where the two module names stand in the order the checker prints them,
  and `TARGET_NAMES`), the shell driver 2 (the header's description and the sentence that names the two targets);
  the expected-statements file is Lean's print of the two new statements. No finding.
- One remark, for the report and not for a change: the header comments of the shell driver and of
  `TheoremStatements.lean` describe F2 "at the gap v = u + rho + 3" and do not say that rho is the offset of the
  first single pass. Those are the words of MY Phase 2 brief (its item (d)); the model driver's header
  (`scripts/plateau_all_gap_sharing/`) uses "the lap u + rho" in the same way; the five older focused drivers'
  headers do not use the phrase. The statements are pinned by the expected-statements file, not by a comment.
  The files stay as they are.
- The two signatures that your development run captured equal my fixed targets as Lean printed them (my script,
  true for both); the captured file is the expected-statements file (`cmp`: identical; 85 lines, 5,713 bytes).
- Your development run's transcript and table against my own inventory (from the fresh objects of my isolated
  snapshot, the run of record of my exporter-and-nanoda chain): 18 rows, none differing in name, kind or defining
  module; the 18 export roots of my nanoda check are the 18 names of your development transcript; all 196 files of
  my snapshot equal the working-tree files now.
- My own sample of the checker, generated at 22:45:01, before any driver of this round existed, and run at 23:38:32
  on tampered copies of your development outputs in scratch (Python only): 71 cases, 68 as wanted; the three
  others (U10: a public theorem of a target's short name inside a nested namespace passes the lexical scan; Y1: a
  table row that names the other module for a public target passes; Y8: a module that also declares the other
  target's short name passes the scan) are limits of the model's unchanged code. Nothing is to be changed for them.
- Your controls table as my script reads it: 41 rows; 27 checker rows (26 with exit status 1, C01 with 0), 12 scan
  rows (7 with exit status 1, 5 with 0), 2 shell rows (each exit status 2); 38 rows have the exit status that their
  required outcome names first, and the other three are your "report" rows C17a, C17b and C18; in the 28 rows whose
  required outcome names a rule or a refusal class, the first diagnostic line begins with a named one.
- My state check at 23:36:45: 20 status entries (the author's 17, the verbatim record, the module directory, the
  driver directory), nothing staged, no tracked file changed, the 11,732 tracked and 10,980 archive files of the
  baseline lists unchanged, the author-owned untracked list unchanged by count and digest.
- FROZEN from now on, with these digests (STOP if one differs at any check):
  - `TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean`: 231 lines, 17,817 bytes, sha256 `ab44878d8723b9aed7785dbc9b7fae5da19ced347bd71132e98da795773d74c2`
  - `TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean`: 256 lines, 20,137 bytes, sha256 `705758a9a36db6fd446dc14b26f4502a9de2bae8f1feee93b108a0b28e5db0b6`
  - `scripts/plateau_north_edge_history/KernelAudit.lean`: 82 lines, 5,502 bytes, sha256 `16ae36e2cce9b51afc5c5699d55c1f503876622c53102e95fba50220d0a33dd5`
  - `scripts/plateau_north_edge_history/TheoremStatements.lean`: 8 lines, 1,093 bytes, sha256 `f06254387e6238622885049895754f0b08fb17313a289e9a117be5bee322dc57`
  - `scripts/plateau_north_edge_history/check_outputs.py`: 527 lines, 29,338 bytes, sha256 `b5af60c6ac08e02968284789322f87c37c96cc1c52c53e4546cdaa5880482c12`
  - `scripts/plateau_north_edge_history/expected_theorem_statements.txt`: 85 lines, 5,713 bytes, sha256 `93d7f1f3411c30f83cf740f977646cf7f4a25c05f61570c373f7cb216bb2f20d`
  - `scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh`: 516 lines, 35,655 bytes, sha256 `25e72ab55cce7139736fcdc372d49a34b708ef4a72e5d0e262c1dfc6eff2d905`

## 2. The task: eight runs, each ONCE, one after the other, and their comparisons
The commission: "Run the seven inherited drivers serially in fresh destinations outside every archive. For scripts/verify_parity.sh use a fresh ordinary directory under docs/ in a disposable checkout, with a name that does not end in _evidence. Give the six focused drivers separate fresh scratch destinations. Compare their 44 standard output files byte-for-byte against the blobs at 0145710d under docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence/ before copying the results into the new milestone evidence:"
and, for the new modules, "Build each new module explicitly and run the repository build serially on the M2."
The eighth run is the new focused driver's run of record.

Names used below (write every path out in full in your commands):
- `CK` = `/private/tmp/claude-501/s/287161708042/scratchpad/neh_checkout`: the DISPOSABLE CHECKOUT of the commission,
  which I made at 23:38:46 GMT. What it is, by my commands and their displayed outputs:
  - a local clone of the repository (`git clone --no-hardlinks` of the local path: objects copied, no network), HEAD
    `0145710df90a1a7da935e727d1d2a663ade05bcd`, 11,732 tracked files, 0 status entries when made, its tree equal to the
    repository's HEAD tree;
  - plus byte copies of the 8 new files (the two modules, the five driver files, the verbatim record), each
    compared by sha256 with the repository's file (0 differing); its status then shows exactly 3 lines, the
    three that step 0 names;
  - plus a copy of the repository's `.lake/build` directory (2,784 files in each), so that the verifier does not
    compile the library afresh there: its Lake jobs find built objects. `.lake` is ignored by git;
  - none of the author's untracked files; the verifier's destination does not exist in it, and 1 name in its
    `docs/` holds `north_edge` (the record).
  It is not the repository: nothing in it is ever staged, committed or placed, and it is discarded with the scratch
  folder. You write NOTHING in it yourself: the one thing that writes there is run 1.
- `PD` = `docs/m2_north_edge_history_parity_outputs`, relative to `CK` (absolute
  `CK/docs/m2_north_edge_history_parity_outputs`): the commission's
  "a fresh ordinary directory under docs/ in a disposable checkout, with a name that does not end in _evidence".
  It does not exist. The accepted verifier resolves its destination against the tree it stands in, which it finds
  from its own path (`cd "$(dirname "$0")/.."`), so run 1 names the script by its absolute path in `CK` and needs no
  second `cd`.
- `REC` = `/private/tmp/claude-501/s/287161708042/scratchpad/neh_record`: an EMPTY directory that I created at
  23:38:52 GMT for the seven focused runs, outside the repository, outside `CK` and outside every archive (no
  directory on the chain from it up to `/` directly holds a `toolchain.txt`, by my check at that time). The seven
  destinations: `REC/focused_f2_f3`, `REC/focused_top_right_cell`, `REC/focused_lower_row_separation`,
  `REC/focused_south_support_side`, `REC/focused_first_contact_visit_count`, `REC/focused_all_gap_sharing` and
  `REC/focused_north_edge_history`. None exists.
- `PAR` = `docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence` in the repository (its ROOT holds the
  fourteen outputs and `verify_parity_output.txt` of the previous run of the verifier); `F23` =
  `PAR/focused_f2_f3`; `TRC` = `PAR/focused_top_right_cell`; `LRS` = `PAR/focused_lower_row_separation`; `SSS` =
  `PAR/focused_south_support_side`; `FCV` = `PAR/focused_first_contact_visit_count`; `AGS` = `PAR/focused`. `BASE` =
  `0145710df90a1a7da935e727d1d2a663ade05bcd` (HEAD; it will be the parent of the milestone's commit). The
  commission's mapping, which these names follow:
  "verify_parity                    archive root, 14 standard outputs"; "plateau_slide_failure            focused_f2_f3/, 5"; "plateau_top_right_cell           focused_top_right_cell/, 5"; "plateau_lower_row_separation     focused_lower_row_separation/, 5"; "plateau_south_support_side       focused_south_support_side/, 5"; "plateau_first_contact_visit_count  focused_first_contact_visit_count/, 5"; "plateau_all_gap_sharing          focused/, 5".
- In this phase rule 8 is extended by exactly this: you may list and read the FOURTEEN named files of `PAR` below
  and `PAR/verify_parity_output.txt`, the FIVE files of `F23`, of `TRC`, of `LRS`, of `SSS`, of `FCV` and of `AGS`,
  in the working tree and as blobs of `BASE`, and nothing else of that folder; you may read
  `CK/docs/m2_north_edge_history_parity_outputs` and the seven destinations under `REC` once they exist. Rule 4 is
  extended by exactly this: the two read-only commands
  `git -C /private/tmp/claude-501/s/287161708042/scratchpad/neh_checkout --no-optional-locks status --porcelain`
  and `git -C /private/tmp/claude-501/s/287161708042/scratchpad/neh_checkout --no-optional-locks diff --stat`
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
The five names of `AGS`: `toolchain.txt` and the four `plateau_all_gap_sharing_*` files with the same four endings.
That is 14 + 6 × 5 = 44 files, the commission's "44 standard output files". (By my
check at 22:42:52 GMT each of these 44 paths is a file of the tree of `BASE`, and by my check at 23:41:14 GMT
so is `PAR/verify_parity_output.txt`: `git ls-tree` on the named paths, names only.)

The commission has the comparison come "before copying the results into the new milestone evidence":
YOU compare; you copy nothing into the repository. I place the copies in the new evidence folder later, from the
destinations, with their digests.

### Steps (one tool call per message; clock readings by command; every output you need later is redirected to a file under `A` by the command itself)
0. Preflight, read-only: `date -u`; HEAD, branch; the status per rule 4 (expected 20 lines; nothing staged:
   `diff --cached --stat` empty; `diff --stat` empty); the digests of the seven frozen files (section 1), in the
   repository AND in `CK` — STOP if one differs; FRESHNESS, each by its own command and each recorded: `ls -la` of the
   absolute `PD` path fails with `No such file or directory`; a listing of the NAMES in `CK/docs` (`ls` of the one
   directory, no recursion) filtered case-insensitively for `north_edge` shows exactly ONE name, the record
   `m2_north_edge_history_shortest_gap_instruction_verbatim.md`; the same listing of the NAMES in the repository's
   `docs/` shows the same ONE name; `git -C /Users/liamwelsh/Claude/turmite-lean ls-files` filtered for
   `north_edge` (case-insensitively) is empty; the status of `CK` (the first command of the rule 4 extension) shows
   exactly three lines, `?? TurmiteLean/Highways/PlateauNorthEdgeHistory/`,
   `?? docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md` and
   `?? scripts/plateau_north_edge_history/`; `ls -la` of `REC` shows an empty directory; `ls -la` of each of the
   seven destinations under `REC` fails.
1. RUN 1, THE ACCEPTED VERIFIER, ONCE, in the disposable checkout (the destination is given relative to the tree the
   script stands in, as its usage line writes it; the script by its absolute path in `CK`):
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_parity_start.txt && EVIDENCE=docs/m2_north_edge_history_parity_outputs nice -n 19 sh /private/tmp/claude-501/s/287161708042/scratchpad/neh_checkout/scripts/verify_parity.sh > A/record_parity_run.txt 2>&1; echo "exit $?" > A/record_parity_exit.txt; date -u >> A/record_parity_exit.txt`
   (with `A` written out as the absolute path), started with the BACKGROUND option (the previous round's run of
   record of this verifier took 3 minutes 41 seconds by its own start and end files, 2026-12-09 23:50:18 to 23:53:59). NO Bash command between the launch and the harness's completion
   notice. If it fails or stops, you do NOT rerun it and you do NOT clean up — STOP and hand back with the output.
2. After the notice: the exit status; the last line (`verify_parity: PASS` expected); the number of lines; every
   line containing `warning` or `error` (case-insensitive; expected none — report each one verbatim if any).
3. The destination: a listing of `CK/docs/m2_north_edge_history_parity_outputs` (names, sizes, modes): exactly the
   fourteen names, nothing else. For each of the fourteen: `cmp` against the repository's working-tree file
   `PAR/<name>` AND a comparison of its sha256 with the sha256 of the blob `BASE:PAR/<name>` (`git -C
   /Users/liamwelsh/Claude/turmite-lean cat-file blob` piped to `shasum -a 256`, or a small `python3 -I` script of
   yours that starts only that git process). A table: name, bytes, sha256, identical to the working-tree file
   (yes/no), identical to the baseline blob (yes/no). Then compare `A/record_parity_run.txt` with
   `PAR/verify_parity_output.txt` line by line and report every differing line (none, or which).
4. What run 1 changed: in `CK`, the status (expected one line more than in step 0:
   `?? docs/m2_north_edge_history_parity_outputs/`) and `diff --stat` (expected empty: the verifier regenerates
   `scripts/*/TheoremStatements.lean` files of its own and is expected to write the same bytes); in the REPOSITORY,
   the status per rule 4 (the 20 lines of step 0), `diff --stat` empty, nothing staged; the digests of the seven
   frozen files again, in both trees.
5. RUNS 2 TO 7, THE SIX INHERITED FOCUSED DRIVERS, each ONCE, one after the other, from the repository (the script
   path repository-relative, the usage form — a stated exception to rule 1's absolute paths; the destination
   absolute). Each is ONE command of this shape, with `<tag>`, `<destination>` and `<script>` from the table:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_<tag>_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/neh_record/<destination> nice -n 19 sh <script> > A/record_<tag>_run.txt 2>&1; echo "exit $?" > A/record_<tag>_exit.txt; date -u >> A/record_<tag>_exit.txt`

   | run | tag | destination | script | last line expected | compare with |
   |---|---|---|---|---|---|
   | 2 | `f2f3` | `focused_f2_f3` | `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` | `verify_plateau_slide_failure: PASS` | `F23` |
   | 3 | `trc` | `focused_top_right_cell` | `scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` | `verify_plateau_top_right_cell: PASS` | `TRC` |
   | 4 | `lrs` | `focused_lower_row_separation` | `scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` | `verify_plateau_lower_row_separation: PASS` | `LRS` |
   | 5 | `sss` | `focused_south_support_side` | `scripts/plateau_south_support_side/verify_plateau_south_support_side.sh` | `verify_plateau_south_support_side: PASS` | `SSS` |
   | 6 | `fcv` | `focused_first_contact_visit_count` | `scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh` | `verify_plateau_first_contact_visit_count: PASS` | `FCV` |
   | 7 | `ags` | `focused_all_gap_sharing` | `scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh` | `verify_plateau_all_gap_sharing: PASS` | `AGS` |

   After EACH run and BEFORE the next: the exit status; the last line; the number of lines; every line containing
   `warning` or `error`; a listing of the destination (exactly the five names); for each file, bytes and sha256,
   `cmp` against the working-tree file of the compare folder and the sha256 of the blob `BASE:<folder>/<name>`. A
   table as in step 3. On a failure or a refusal of a run STOP: no rerun, no cleanup.
6. RUN 8, THE NEW FOCUSED DRIVER, ONCE, after run 7 and its comparison:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_neh_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/neh_record/focused_north_edge_history nice -n 19 sh scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh > A/record_neh_run.txt 2>&1; echo "exit $?" > A/record_neh_exit.txt; date -u >> A/record_neh_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
7. After it: the exit status; the last line (`verify_plateau_north_edge_history: PASS` expected); the number of
   lines; every line containing `warning` or `error`; a listing of the destination (exactly five files:
   `toolchain.txt` and the four `plateau_north_edge_history_*` files); for each, bytes and sha256, and `cmp` against
   the same-named file of your last successful development run (expected identical: say so per file, or report the
   difference).
8. THE REPOSITORY BUILD OF RECORD, ONCE, after step 7:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_build_start.txt && nice -n 19 lake build > A/record_build_run.txt 2>&1; echo "exit $?" > A/record_build_exit.txt; date -u >> A/record_build_exit.txt`
   (with `A` written out), BACKGROUND option if it may exceed two minutes. Report the exit status, the last line and
   every line containing `warning` or `error`. (By your Phase 1 account the repository build, 35 jobs, does not reach the new directory, so this build
   does not compile the two new modules; their explicit builds of record are the new driver's own in run 8: say
   which lines of `A/record_neh_run.txt` show them.)
9. State check, read-only: the status per rule 4 (the 20 lines of step 0); nothing staged; `diff --stat` empty;
   `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_neh/tracked.sha256` with the
   repository as working directory, its output redirected to a file under `A` (count the OK lines; every line OK);
   the digests of the seven frozen files a last time; the status and `diff --stat` of `CK` a last time.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A frozen digest differs. A destination is not fresh
in step 0. A run fails or is refused (no rerun, no cleanup). An output of the fourteen or of one of the six fives
differs from its baseline blob (report it; change nothing). The status of the repository or of `CK` shows an entry
that this brief does not expect.

## Hand-back 3 (final message; concise, by item)
First line `PHASE 3 COMPLETE: eight runs of record passed; fourteen and six times five outputs identical to their baseline blobs; nothing staged`
or `STOPPED: ...`. Then: step 0's freshness results; run 1 (start, end, exit, last line, lines, warning/error
lines); the table of the fourteen; the comparison of the run output with the earlier one; step 4; runs 2 to 7 (each:
start, end, exit, last line, lines) and their six tables of five; run 8 (start, end, exit, last line, lines), its
five files and their comparison with the development run; the repository build of step 8; the state check; every
failure, breach and harness display with its clock reading — count your messages with more than one tool call, your
commands with a relative repository path (the stated exceptions of steps 5 and 6 are named as such) and your
commands with a second `cd` before you write a number; whether your context was compacted; what you did NOT do.
