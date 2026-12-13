# Brief — M2: last visit to the top-right cell and exclusion of two support arcs — Phase 3 (the runs of record)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/lvs_inputs_open/brief_lvs.md`: paths, rules 1 to 16) and the Phase 2 brief stay in force with the changes
stated here. This brief is `P3/brief_lvs_phase3.md`, `P3` = `SP/lvs_inputs_phase3` (read-only). The commission wins
over every brief. Nothing here authorises a push, a tag, an amend, a change of an existing file or of one of the
seven new files (the two modules and the five driver files are FROZEN at the digests of section 1), staging, a
commit, or any network use. ONE tool call per message, as before. `ORIG` stays untouchable for you.

## 1. What stands after Phase 2
Hand-back 2d is received (`PHASE 2D COMPLETE`). All times 2026-12-13 GMT.

- My script audits of a copy of your record, for the calls after my Phase 2b message (Phases 2b, 2c and 2d):
  34 tool calls, 11 of them commands; 0 messages with more than one tool call; 0 commands without the leading
  `cd`, 0 with a second `cd`; 0 commands naming a repository path in relative form; 0 error-flagged results;
  0 calls naming the original checkout, 0 naming Turmites, 0 naming vant-hunts. The copy holds 5 hand-back
  calls of yours and 0 compaction marks (you reported a compaction note at the start of Phase 2: both statements
  go into the report, each under its party).
- The two stopped steps (2b, 2c): your remarks were right each time and I took all four. The wording that is now in
  the two driver files is my third; you found no remark on it. These are failures of mine and are in my list.
- State at 2026-12-13 01:28:57 GMT: HEAD `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471` on `lean/m2-last-visit-two-support-arcs-2026-12-12`; 3 status lines (8 with
  every untracked file listed); 0 staged; 0 tracked files modified.
- The two files you changed in Phase 2d equal, byte for byte, the Phase 2 files with lines 2 to 10 of the shell
  driver replaced by my 13 lines and line 4 of `TheoremStatements.lean` replaced by my line (my script). The five
  outputs of development run 2 equal those of run 1 byte for byte (5 of 5).
- FROZEN from now on, at these figures (the record and the seven source files):
  - `docs/m2_last_visit_support_arcs_instruction_verbatim.md`: 106 lines, 21,402 bytes, sha256 `040a08db169dc1bedd279c9c85a69e77f383b7fef61654d1dcb02529f3d0a015`
  - `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean`: 295 lines, 22,644 bytes, sha256 `c049bbe4db88ad0778b0199a0bea2bc3422e2339517ec0d0900db92f9c51436c`
  - `TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean`: 270 lines, 18,573 bytes, sha256 `43a31aaea0f973c5846a90d5dd1991f17ee547a7fe4b6ddd6ede2fe55d9cbe33`
  - `scripts/plateau_last_visit_support_arcs/KernelAudit.lean`: 82 lines, 5,553 bytes, sha256 `4f1e8dc545256177968ed9fcd1206318735f4cc10dda46ed3f7e5611cf0d9f24`
  - `scripts/plateau_last_visit_support_arcs/TheoremStatements.lean`: 12 lines, 1,854 bytes, sha256 `76b1093f03a899694f60a4d5036edeb98799bb2b6a3bda43f895b696c86affa6`
  - `scripts/plateau_last_visit_support_arcs/check_outputs.py`: 527 lines, 29,610 bytes, sha256 `b1b111872a99e8ebf2c87ac89aa40763e6ecec7d279096ae5f4e0bfd95db7807`
  - `scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt`: 142 lines, 8,990 bytes, sha256 `d52aa2322a5bff0b8e2015ad7cce37a1d3f1bf90f768006d120a096a9e34b190`
  - `scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh`: 522 lines, 36,429 bytes, sha256 `9176a8fac85bf2ae429cba384148787ded1fd6af435cb0462bb0134ff1fcc087`
- My own checks of the final module bytes (none of them is repeated by you):
  - the exporter and nanoda chain, run of record, 01:10:39 GMT to 01:15:29 GMT: `Checked 3638 declarations with
    no errors`; 33 constants defined by the two modules, all safe, 29 with private names; the valid fixture
    accepted, the ill-typed and the forbidden-axiom fixtures rejected, and the four mutated exports (one per public
    target) each rejected with exit 101. Its source snapshot: 191 files, 191 equal to the worktree's files
    (my check at 01:15:58 GMT);
  - my inventory against yours (your rerun after step 0b): 33 kernel names against 33, the same set, kinds,
    defining modules and private flags; the rows of the driver's declarations table against my inventory:
    0 differing;
  - the driver's expected statements against the statements Lean prints for my fixed target propositions:
    4 of 4 equal;
  - my conformance examples compiled against the final bytes at 01:27:38 GMT: exit 0, empty standard
    error, the output (79 lines) identical to the run on the bytes of hand-back 1.
- Your 56 control rows of Phase 2: 45 with the exit status and rule I had fixed, 0 not as fixed, 5 that the
  brief let pass either way, 6 added by you. Not rerun after Phase 2d except C15 and C16 (my decision; the
  checker, `KernelAudit.lean` and the expected statements did not change).
- A limit that stays and goes into the report: the checker's rule W9 accepts a public generated constant under a
  target (your control C23). The two modules have none, by my inventory and by yours.

## 2. The task: nine runs, each ONCE, one after the other, and their comparisons
The commission: "Run the eight inherited drivers serially in separate fresh destinations outside every archive."
"For scripts/verify_parity.sh use a fresh ordinary directory under docs/ in a disposable checkout with a destination name that does not end in _evidence."
"Give the seven focused drivers distinct fresh scratch destinations."
"Compare all 49 standard outputs byte-for-byte against the blobs at a3d09ee7 under docs/m2_north_edge_history_shortest_gap_evidence/ before copying results into the new evidence:"
and, for the new modules, "Build each new module explicitly and run the repository build serially on the M2."
The ninth run is the new focused driver's run of record.

Names used below (write every path out in full in your commands):
- `CK` = `/private/tmp/claude-501/s/287161708042/scratchpad/lvs_checkout`: the DISPOSABLE CHECKOUT of the commission, which I made at 2026-12-13 01:27:45 GMT to 01:27:58 GMT. What it is, by my
  commands and their displayed outputs:
  - a local clone of this commission's ONE branch, made from the worktree (`git clone --no-local --single-branch`
    of the local path: git's own transport between two local directories, so only the objects that this branch
    reaches are copied; no network), HEAD `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471`, 12,380 tracked files, 0 status entries when made, its tree
    equal to the worktree's HEAD tree;
  - plus byte copies of the 8 new files (the two modules, the five driver files, the verbatim record), each
    compared by sha256 with the worktree's file (0 differing); its status then shows exactly 3 lines, the three
    that step 0 names;
  - plus a copy of the worktree's `.lake/build` directory (1,672 files in each), so that the
    verifier finds the objects that are already built; what is not built there yet, its Lake jobs compile from the
    checkout's sources. `.lake` is ignored by git;
  - no untracked file of the original checkout (a clone copies commits; the worktree holds this milestone's files
    only); the verifier's destination does not exist in it.
  It is not the repository: nothing in it is ever staged, committed or placed, and it is discarded with the scratch
  folder. You write NOTHING in it yourself: the one thing that writes there is run 1.
- `PD` = `docs/m2_last_visit_support_arcs_parity_outputs`, relative to `CK` (absolute
  `CK/docs/m2_last_visit_support_arcs_parity_outputs`): the commission's fresh ordinary directory under `docs/` in
  a disposable checkout, with a name that does not end in `_evidence`. It does not exist. The accepted verifier
  resolves its destination against the tree it stands in, which it finds from its own path
  (`cd "$(dirname "$0")/.."`, by the reading of the earlier rounds: CHECK that line in the script before run 1; the
  eight driver scripts may be read in this phase), so run 1 names the script by its absolute path in `CK` and needs
  no second `cd`.
- `REC` = `/private/tmp/claude-501/s/287161708042/scratchpad/lvs_record`: an EMPTY directory that I created at 2026-12-13 01:27:58 GMT (the end of the same script run) for the eight focused runs, outside the
  worktree, outside `CK` and outside every archive (no directory on the chain from it up to `/` directly holds a
  `toolchain.txt`, by my check at that time). The eight destinations: `REC/focused_f2_f3`,
  `REC/focused_top_right_cell`, `REC/focused_lower_row_separation`, `REC/focused_south_support_side`,
  `REC/focused_first_contact_visit_count`, `REC/focused_all_gap_sharing`, `REC/focused_north_edge_history` and
  `REC/focused_last_visit_support_arcs`. None exists.
- `PAR` = `docs/m2_north_edge_history_shortest_gap_evidence` in the worktree (its ROOT holds the fourteen outputs and `verify_parity_output.txt` of the
  previous run of the verifier); `F23` = `PAR/focused_f2_f3`; `TRC` = `PAR/focused_top_right_cell`; `LRS` =
  `PAR/focused_lower_row_separation`; `SSS` = `PAR/focused_south_support_side`; `FCV` =
  `PAR/focused_first_contact_visit_count`; `AGS` = `PAR/focused_all_gap_sharing`; `NEH` = `PAR/focused`. `BASE` =
  `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471` (HEAD; it will be the parent of the milestone's commit). The commission's mapping, which these names
  follow: "verify_parity                      archive root, 14 standard outputs excluding verify_parity_output.txt"; "plateau_slide_failure              focused_f2_f3/, 5"; "plateau_top_right_cell             focused_top_right_cell/, 5"; "plateau_lower_row_separation       focused_lower_row_separation/, 5"; "plateau_south_support_side         focused_south_support_side/, 5"; "plateau_first_contact_visit_count  focused_first_contact_visit_count/, 5"; "plateau_all_gap_sharing            focused_all_gap_sharing/, 5"; "plateau_north_edge_history         focused/, 5".
- In this phase rule 8 is extended by exactly this: you may list and read the FOURTEEN named files of `PAR` below
  and `PAR/verify_parity_output.txt`, the FIVE files of each of `F23`, `TRC`, `LRS`, `SSS`, `FCV`, `AGS` and `NEH`,
  in the working tree and as blobs of `BASE`, and nothing else of that folder; you may read the eight driver
  scripts (`scripts/verify_parity.sh` and the seven `scripts/plateau_*/verify_*.sh` of the table and of run 1);
  you may read `CK/docs/m2_last_visit_support_arcs_parity_outputs` and the eight destinations under `REC` once they
  exist. Rule 4 is extended by exactly this: the two read-only commands
  `git -C /private/tmp/claude-501/s/287161708042/scratchpad/lvs_checkout --no-optional-locks status --porcelain` and `git -C /private/tmp/claude-501/s/287161708042/scratchpad/lvs_checkout --no-optional-locks diff --stat`.

The fourteen names: `toolchain.txt`; `kernel_axiom_audit.txt`, `theorem_statements.txt`; and with each of the
prefixes `highways_`, `plateau_`, `plateau_separation_`, `plateau_first_contact_`, `plateau_terminal_sliding_` the
two files `<prefix>kernel_axiom_audit.txt` and `<prefix>theorem_statements.txt`; and
`plateau_terminal_sliding_kernel_identities.txt`. The five names of each focused folder: `toolchain.txt` and the
four files `<tag>_kernel_axiom_audit.txt`, `<tag>_kernel_declarations.txt`, `<tag>_kernel_identities.txt`,
`<tag>_theorem_statements.txt`, with `<tag>` = `plateau_slide_failure` in `F23`, `plateau_top_right_cell` in `TRC`,
`plateau_lower_row_separation` in `LRS`, `plateau_south_support_side` in `SSS`, `plateau_first_contact_visit_count`
in `FCV`, `plateau_all_gap_sharing` in `AGS` and `plateau_north_edge_history` in `NEH`. That is 14 + 7 × 5 = 49
files, the commission's 49 standard outputs. (By my check at 2026-12-13 01:28:58 GMT each of these 49 paths, and
`PAR/verify_parity_output.txt`, is a file of the tree of `BASE`: `git ls-tree` on the named paths, names only.)

The commission has the comparison come before the copying ("before copying results into the new evidence:"):
YOU compare; you copy nothing into the repository. I place the copies in the new evidence folder later, from the
destinations, with their digests.

Another party's builds share this machine: runs may be slow. Stop no process that you did not start.

### Steps (one tool call per message; clock readings by command; every output you need later is redirected to a file under `A` by the command itself; `A` = `/private/tmp/claude-501/s/287161708042/scratchpad/lvs`, written out in full in every command)
0. Preflight, read-only: `date -u`; HEAD, branch; the status of the worktree (expected 3 lines:
   `?? TurmiteLean/Highways/PlateauLastVisitSupportArcs/`,
   `?? docs/m2_last_visit_support_arcs_instruction_verbatim.md`, `?? scripts/plateau_last_visit_support_arcs/`;
   nothing staged: `diff --cached --stat` empty; `diff --stat` empty); the digests of the seven frozen files
   (section 1), in the worktree AND in `CK` — STOP if one differs; FRESHNESS, each by its own command and each
   recorded: `ls -la` of the absolute `PD` path fails with `No such file or directory`; a listing of the NAMES in
   `CK/docs` (`ls` of the one directory, no recursion) filtered case-insensitively for `last_visit` shows exactly
   ONE name, the record `m2_last_visit_support_arcs_instruction_verbatim.md`; the same listing of the NAMES in the
   worktree's `docs/` shows the same ONE name; `git -C /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean ls-files` filtered for `last_visit`
   (case-insensitively) is empty; the status of `CK` (the first command of the rule 4 extension) shows exactly the
   same three lines; `ls -la` of `REC` shows an empty directory; `ls -la` of each of the eight destinations under
   `REC` fails.
1. RUN 1, THE ACCEPTED VERIFIER, ONCE, in the disposable checkout (the destination is given relative to the tree
   the script stands in, as its usage line writes it; the script by its absolute path in `CK`):
   `cd /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean && date -u > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_parity_start.txt && EVIDENCE=docs/m2_last_visit_support_arcs_parity_outputs nice -n 19 sh /private/tmp/claude-501/s/287161708042/scratchpad/lvs_checkout/scripts/verify_parity.sh > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_parity_run.txt 2>&1; echo "exit $?" > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_parity_exit.txt; date -u >> /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_parity_exit.txt`
   started with the BACKGROUND option (I give no duration: the machine is shared, and the checkout's Lake jobs
   compile whatever the worktree had not built; plan for well over two minutes). NO Bash command between the launch and the harness's completion
   notice. If it fails or stops, you do NOT rerun it and you do NOT clean up — STOP and hand back with the output.
2. After the notice: the exit status; the last line (`verify_parity: PASS` expected); the number of lines; every
   line containing `warning` or `error` (case-insensitive; expected none — report each one verbatim if any).
3. The destination: a listing of `CK/docs/m2_last_visit_support_arcs_parity_outputs` (names, sizes, modes): exactly
   the fourteen names, nothing else. For each of the fourteen: `cmp` against the worktree's file `PAR/<name>` AND a
   comparison of its sha256 with the sha256 of the blob `BASE:PAR/<name>` (`git -C /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean cat-file blob` piped to
   `shasum -a 256`, or a small `python3 -I` script of yours that starts only that git process — a stated exception
   to rule 3's "start no other process"). A table: name, bytes, sha256, identical to the working-tree file
   (yes/no), identical to the baseline blob (yes/no). Then compare `/private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_parity_run.txt` with
   `PAR/verify_parity_output.txt` line by line and report every differing line (none, or which; lines that only
   report Lake's compile or replay progress may differ: say which kind each differing line is).
4. What run 1 changed: in `CK`, the status (expected one line more than in step 0:
   `?? docs/m2_last_visit_support_arcs_parity_outputs/`) and `diff --stat` (expected empty: the verifier regenerates
   `scripts/*/TheoremStatements.lean` files of its own and is expected to write the same bytes); in the WORKTREE,
   the status (the lines of step 0), `diff --stat` empty, nothing staged; the digests of the seven frozen files
   again, in both trees.
5. RUNS 2 TO 8, THE SEVEN INHERITED FOCUSED DRIVERS, each ONCE, one after the other, from the worktree (the script
   path repository-relative, the usage form — a stated exception to rule 1's absolute paths; the destination
   absolute). Each is ONE command of this shape, with `<tag>`, `<destination>` and `<script>` from the table:
   `cd /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean && date -u > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_<tag>_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/lvs_record/<destination> nice -n 19 sh <script> > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_<tag>_run.txt 2>&1; echo "exit $?" > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_<tag>_exit.txt; date -u >> /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_<tag>_exit.txt`
   (BACKGROUND option when it may exceed two minutes: the first of these runs compiles modules that the worktree
   has not built yet; then no Bash command until the notice.)

   | run | tag | destination | script | last line expected | compare with |
   |---|---|---|---|---|---|
   | 2 | `f2f3` | `focused_f2_f3` | `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` | `verify_plateau_slide_failure: PASS` | `F23` |
   | 3 | `trc` | `focused_top_right_cell` | `scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` | `verify_plateau_top_right_cell: PASS` | `TRC` |
   | 4 | `lrs` | `focused_lower_row_separation` | `scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` | `verify_plateau_lower_row_separation: PASS` | `LRS` |
   | 5 | `sss` | `focused_south_support_side` | `scripts/plateau_south_support_side/verify_plateau_south_support_side.sh` | `verify_plateau_south_support_side: PASS` | `SSS` |
   | 6 | `fcv` | `focused_first_contact_visit_count` | `scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh` | `verify_plateau_first_contact_visit_count: PASS` | `FCV` |
   | 7 | `ags` | `focused_all_gap_sharing` | `scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh` | `verify_plateau_all_gap_sharing: PASS` | `AGS` |
   | 8 | `neh` | `focused_north_edge_history` | `scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh` | `verify_plateau_north_edge_history: PASS` | `NEH` |

   After EACH run and BEFORE the next: the exit status; the last line; the number of lines; every line containing
   `warning` or `error`; a listing of the destination (exactly the five names); for each file, bytes and sha256,
   `cmp` against the working-tree file of the compare folder and the sha256 of the blob `BASE:<folder>/<name>`. A
   table as in step 3. On a failure or a refusal of a run STOP: no rerun, no cleanup.
6. RUN 9, THE NEW FOCUSED DRIVER, ONCE, after run 8 and its comparison:
   `cd /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean && date -u > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_lvs_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/lvs_record/focused_last_visit_support_arcs nice -n 19 sh scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_lvs_run.txt 2>&1; echo "exit $?" > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_lvs_exit.txt; date -u >> /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_lvs_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
7. After it: the exit status; the last line (`verify_plateau_last_visit_support_arcs: PASS` expected); the number
   of lines; every line containing `warning` or `error`; a listing of the destination (exactly five files:
   `toolchain.txt` and the four `plateau_last_visit_support_arcs_*` files); for each, bytes and sha256, and `cmp`
   against the same-named file of your last successful development run (expected identical: say so per file, or
   report the difference).
8. THE REPOSITORY BUILD OF RECORD, ONCE, after step 7:
   `cd /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean && date -u > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_build_start.txt && nice -n 19 lake build > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_build_run.txt 2>&1; echo "exit $?" > /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_build_exit.txt; date -u >> /private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_build_exit.txt`
   BACKGROUND option if it may exceed two minutes. Report the exit status, the last line and every line containing
   `warning` or `error`. (By your Phase 1 account the repository build, 35 jobs, does not reach the new directory,
   so this build does not compile the two new modules; their explicit builds of record are the new driver's own in
   run 9: say which lines of `/private/tmp/claude-501/s/287161708042/scratchpad/lvs/record_lvs_run.txt` show them.)
9. State check, read-only: the status of the worktree (the lines of step 0); nothing staged; `diff --stat` empty;
   `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_lvs/tracked.sha256` with the worktree as working directory, its output
   redirected to a file under `A` (count the OK lines: 12,380 expected; every line OK); the digests of the seven
   frozen files a last time; the status and `diff --stat` of `CK` a last time.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A frozen digest differs. A destination is not
fresh in step 0. A run fails or is refused (no rerun, no cleanup). An output of the fourteen or of one of the seven
fives differs from its baseline blob (report it; change nothing). The status of the worktree or of `CK` shows an
entry that this brief does not expect.

## Hand-back 3 (final message; concise, by item)
First line `PHASE 3 COMPLETE: nine runs of record passed; fourteen and seven times five outputs identical to their baseline blobs; nothing staged`
or `STOPPED: ...`. Then: step 0's freshness results; run 1 (start, end, exit, last line, lines, warning/error
lines); the table of the fourteen; the comparison of the run output with the earlier one; step 4; runs 2 to 8
(each: start, end, exit, last line, lines) and their seven tables of five; run 9 (start, end, exit, last line,
lines), its five files and their comparison with the development run; the repository build of step 8; the state
check; every failure, breach and harness display with its dated clock reading — count your messages with more than
one tool call, your commands with a relative repository path (the stated exceptions of steps 5 and 6 are named as
such) and your commands with a second `cd` before you write a number; whether your context was compacted; what you
did NOT do.
