# Brief — M2: first-contact visit counts and sharing at v = u + ρ + 3 — Phase 3 (the runs of record)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/fcv_inputs_open/brief_fcv.md`: paths, rules 1 to 16) and the Phase 2 brief stay in force with the changes stated
here. This brief is `P3/brief_fcv_phase3.md`, `P3` = `SP/fcv_inputs_phase3` (read-only). The commission wins over
every brief. Nothing here authorises a push, a tag, an amend, a change of an existing file or of one of the seven new
files (the two modules and the five driver files are FROZEN at the digests of section 1), staging, a commit, or any
network use. ONE tool call per message, as before.

## 1. What stands after Phase 2
- Hand-back 2 is received. My audit of it, by script on a copy of your record: 26 tool calls (Bash 15, Read 8,
  Write 2, the hand-back), no message with more than one tool call, no error-flagged result. The one `python3` call
  without `-I` that my script flags is `python3 --version` in your preflight: no script was run by it.
- The five driver files are accepted as handed back; there is no Phase 2b. My own checks, each by a script of mine:
  after the inverse replacements of the names, the residual differences of the four program files from the model's
  are the (c), (d) and (e) passages of your table and nothing else; the eight captured signatures equal my fixed
  targets; the 64 rows of the development run's table agree with my inventory from the isolated snapshot (0
  differing rows); your controls table has 60 rows, each with the required exit status, and where a W rule is
  required that rule comes first (45 rows).
- My own sample of the checker (71 cases, written before I saw the driver) behaved as wanted in 68. The three others
  — the scan passes a target's short name in a nested namespace; the checker passes a table row that names the
  other module for a public target; the scan passes a copy of the second module that also declares a target's short
  name — are the same three that my sample found for the model's checker in the previous milestone. They go into
  the report as limits, with your C17 and C18 items; nothing is changed for them.
- State at my check of 17:54:29 to 17:54:43 GMT on 2026-12-09: HEAD `91357a8bafa38c51d3ad9a3112c0713e6395fc02` on the
  branch; 20 status entries, 17 of them the author's; nothing staged; no baseline file modified; 8 new files (the
  record, the two modules, the five driver files).
- Your correction of `steps_log.txt` (57 prepared controls + C13 + C15 + C16 = 60 invocations) is noted for the
  report. Your note on rule 8 is accepted: the listing of `docs/` and of the directories under it, by name, is the
  model's unchanged destination guard. The verifier and the five focused drivers of this phase do the same; that is
  their own code and no breach of yours.
- FROZEN from now on, with these digests (STOP if one differs at any check):
  - `TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean` — 443 lines, 28193 bytes, sha256 `778ca1abb9b8296e2a8cff497147a3cbdce9212cf9d1e8b9460e093ebf59af24`
  - `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` — 505 lines, 35756 bytes, sha256 `54ed2379627457b7e85eff0373b5eb40083395feb546a5d4f342c8f503fb4731`
  - `scripts/plateau_first_contact_visit_count/KernelAudit.lean` — 82 lines, 5580 bytes, sha256 `8db9becda82eba90e6219d6cccbe742ff481ddc54d17de9e01ef21866d887405`
  - `scripts/plateau_first_contact_visit_count/TheoremStatements.lean` — 20 lines, 1613 bytes, sha256 `8482b2cae9514b0ce252903cc209a751d37060d4d1dad995611ce7e5d89d4d5d`
  - `scripts/plateau_first_contact_visit_count/check_outputs.py` — 533 lines, 30067 bytes, sha256 `6503b4ff7277072afd12606f9ad3fe4e29c10bd87ec14c8a115f0492a9e1b040`
  - `scripts/plateau_first_contact_visit_count/expected_theorem_statements.txt` — 225 lines, 14166 bytes, sha256 `7cf81706b86fe01179ffb1f700e8b2944fde809f40f1253721907e670b1f5aeb`
  - `scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh` — 515 lines, 35790 bytes, sha256 `7001b8dd36ba9bccd0a356213098f0d994584d6b233f8c875fccdb4fe9a6bc26`

## 2. The task: six runs, each ONCE, one after the other, and their comparisons
The commission: "Run the five inherited drivers serially in fresh destinations outside all archives. For scripts/verify_parity.sh use a fresh ordinary directory under docs/ in a disposable checkout, with a name that does not end in _evidence. Compare first, then copy the results into the new milestone evidence. Run the four focused drivers in scripts/plateau_slide_failure/, scripts/plateau_top_right_cell/, scripts/plateau_lower_row_separation/ and scripts/plateau_south_support_side/ in separate fresh scratch destinations. Compare their five outputs each and the parity verifier’s fourteen with the corresponding baseline blobs in docs/m2_south_support_side_shared_base_curve_evidence/ at focused_f2_f3/, focused_top_right_cell/, focused_lower_row_separation/, focused/ and the root respectively."
and, for the new modules, "Build each new module explicitly and run the repository build serially on the M2."
The sixth run is the new focused driver's run of record.

Names used below (write every path out in full in your commands):
- `CK` = `/private/tmp/claude-501/s/287161708042/scratchpad/fcv_checkout`: the DISPOSABLE CHECKOUT of the commission,
  which I made at 17:55:05 to 17:55:13 GMT on 2026-12-09. What it is, by my commands and their displayed outputs:
  - a local clone of the repository (`git clone --quiet --no-hardlinks`, no network use): its HEAD is
    `91357a8bafa38c51d3ad9a3112c0713e6395fc02` on a branch of the same name as the repository's; 10,510 tracked
    files; its HEAD tree equals the repository's (`87ab442d6dd264ca52134d31f5ca976ac610ac45`); its status was empty
    at that point;
  - then byte copies (`cp -p`) of the eight new files — the two modules, the five driver files and the verbatim
    record — each compared with the repository's file by sha256 (8 compared, 0 differing; every mode 644); its
    status then showed exactly the three lines named in step 0, and `diff --stat` nothing;
  - then a copy-on-write copy (`cp -c -R`) of the repository's `.lake/build` (top-level names `ir` and `lib`; 2,752
    files in each of the two trees). So run 1 does NOT start from an empty build directory: it starts from the
    repository's build products as they stood at that time. Report what Lake says it built or replayed there;
  - it holds none of the author's untracked files and no output destination of this milestone.
  It is not the repository: nothing in it is ever staged, committed or placed, and it is discarded with the scratch
  folder. You write NOTHING in it yourself: the one thing that writes there is run 1.
- `PD` = `docs/m2_first_contact_visit_count_parity_outputs`, relative to `CK` (absolute `CK/docs/m2_first_contact_visit_count_parity_outputs`):
  the commission's "a fresh ordinary directory under docs/ in a disposable checkout, with a name that does not end in _evidence".
  It does not exist. The accepted verifier accepts no destination outside the `docs/` directory of the tree it stands
  in (its line 162), and it finds that tree from its own path (`cd "$(dirname "$0")/.."`, the line after `set -eu`),
  so run 1 names the script by its absolute path in `CK` and needs no second `cd`.
- `REC` = `/private/tmp/claude-501/s/287161708042/scratchpad/fcv_record`: an EMPTY directory that I created at
  17:55:13 GMT on 2026-12-09 for the five focused runs, outside the repository, outside `CK` and outside every archive (no
  directory on the chain from it up to `/` directly holds a `toolchain.txt`, by my check at that time). The five
  destinations: `REC/focused_f2_f3`, `REC/focused_top_right_cell`, `REC/focused_lower_row_separation`,
  `REC/focused_south_support_side` and `REC/focused_first_contact_visit_count`. None exists.
- `PAR` = `docs/m2_south_support_side_shared_base_curve_evidence` in the repository (its ROOT holds the fourteen
  outputs and `verify_parity_output.txt` of the previous run of the verifier); `F23` = `PAR/focused_f2_f3`; `TRC` =
  `PAR/focused_top_right_cell`; `LRS` = `PAR/focused_lower_row_separation`; `SSS` = `PAR/focused`. `BASE` =
  `91357a8bafa38c51d3ad9a3112c0713e6395fc02` (HEAD; it will be the parent of the milestone's commit, so its blobs are
  the commission's "baseline blobs").
- In this phase rule 8 is extended by exactly this: you may list and read the FOURTEEN named files of `PAR` below
  and `PAR/verify_parity_output.txt`, the FIVE files of `F23`, of `TRC`, of `LRS` and of `SSS`, in the working tree
  and as blobs of `BASE`, and nothing else of that folder; you may read `CK/docs/m2_first_contact_visit_count_parity_outputs`
  and the five destinations under `REC` once they exist. Rule 4 is extended by exactly this: the two read-only
  commands `git -C /private/tmp/claude-501/s/287161708042/scratchpad/fcv_checkout --no-optional-locks status --porcelain`
  and `git -C /private/tmp/claude-501/s/287161708042/scratchpad/fcv_checkout --no-optional-locks diff --stat`
  (the checkout holds none of the author's untracked files, so its status lines are not private).

The fourteen names: `toolchain.txt`; `kernel_axiom_audit.txt`, `theorem_statements.txt`; and with each of the
prefixes `highways_`, `plateau_`, `plateau_separation_`, `plateau_first_contact_`, `plateau_terminal_sliding_` the
two files `<prefix>kernel_axiom_audit.txt` and `<prefix>theorem_statements.txt`; and
`plateau_terminal_sliding_kernel_identities.txt`. The five names of `F23`: `toolchain.txt` and
`plateau_slide_failure_kernel_axiom_audit.txt`, `plateau_slide_failure_kernel_declarations.txt`,
`plateau_slide_failure_kernel_identities.txt`, `plateau_slide_failure_theorem_statements.txt`. The five names of
`TRC`: `toolchain.txt` and the four `plateau_top_right_cell_*` files with the same four endings. The five names of
`LRS`: `toolchain.txt` and the four `plateau_lower_row_separation_*` files with the same four endings. The five names
of `SSS`: `toolchain.txt` and the four `plateau_south_support_side_*` files with the same four endings.

"Compare first, then copy": YOU compare; you copy nothing into the repository. I place the copies in the new
evidence folder later, from the destinations, with their digests.

### Steps (one tool call per message; clock readings by command; every output you need later is redirected to a file under `A` by the command itself)
0. Preflight, read-only: `date -u`; HEAD, branch; the status per rule 4 (expected 20 lines; nothing staged:
   `diff --cached --stat` empty; `diff --stat` empty); the digests of the seven frozen files (section 1), in the
   repository AND in `CK` — STOP if one differs; FRESHNESS, each by its own command and each recorded: `ls -la` of the
   absolute `PD` path fails with "No such file or directory"; a listing of the NAMES in `CK/docs` (`ls` of the one
   directory, no recursion) filtered case-insensitively for `first_contact_visit_count` shows exactly ONE name, the
   record `m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md`; the same listing of the NAMES
   in the repository's `docs/` shows the same ONE name; `git -C /Users/liamwelsh/Claude/turmite-lean ls-files`
   filtered for `first_contact_visit_count` (case-insensitively) is empty; the status of `CK` (the first command of
   the rule 4 extension) shows exactly three lines, `?? TurmiteLean/Highways/PlateauFirstContactVisitCount/`,
   `?? docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md` and
   `?? scripts/plateau_first_contact_visit_count/`; `ls -la` of `REC` shows an empty directory; `ls -la` of each of
   the five destinations under `REC` fails.
1. RUN 1, THE ACCEPTED VERIFIER, ONCE, in the disposable checkout (the destination is given relative to the tree the
   script stands in, as its usage line writes it; the script by its absolute path in `CK`):
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_parity_start.txt && EVIDENCE=docs/m2_first_contact_visit_count_parity_outputs nice -n 19 sh /private/tmp/claude-501/s/287161708042/scratchpad/fcv_checkout/scripts/verify_parity.sh > A/record_parity_run.txt 2>&1; echo "exit $?" > A/record_parity_exit.txt; date -u >> A/record_parity_exit.txt`
   (with `A` written out as the absolute path), started with the BACKGROUND option; by my notes of an earlier round a
   full run took about 3.7 minutes in the repository and 209 to 227 s in an isolated copy with a copied build
   directory. NO Bash command between the launch and the harness's completion notice. If it fails or stops, you do
   NOT rerun it and you do NOT clean up — STOP and hand back with the output.
2. After the notice: the exit status; the last line (`verify_parity: PASS` expected); the number of lines; every
   line containing `warning` or `error` (case-insensitive; expected none — report each one verbatim if any).
3. The destination: a listing of `CK/docs/m2_first_contact_visit_count_parity_outputs` (names, sizes, modes): exactly
   the fourteen names, nothing else. For each of the fourteen: `cmp` against the repository's working-tree file
   `PAR/<name>` AND a comparison of its sha256 with the sha256 of the blob `BASE:PAR/<name>` (`git -C
   /Users/liamwelsh/Claude/turmite-lean cat-file blob` piped to `shasum -a 256`, or a small `python3 -I` script of
   yours that starts only that git process). A table: name, bytes, sha256, identical to the working-tree file
   (yes/no), identical to the baseline blob (yes/no). Then compare `A/record_parity_run.txt` with
   `PAR/verify_parity_output.txt` line by line and report every differing line (none, or which).
4. What run 1 changed: in `CK`, the status (expected one line more than in step 0:
   `?? docs/m2_first_contact_visit_count_parity_outputs/`) and `diff --stat` (expected empty: the verifier
   regenerates six `scripts/*/TheoremStatements.lean` files and is expected to write the same bytes); in the
   REPOSITORY, the status per rule 4 (the 20 lines of step 0), `diff --stat` empty, nothing staged; the digests of
   the seven frozen files again, in both trees.
5. RUN 2, THE F2/F3 FOCUSED DRIVER (inherited), ONCE, after step 4, from the repository (the script path
   repository-relative, the usage form — a stated exception to rule 1's absolute paths; the destination absolute):
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_f2f3_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/fcv_record/focused_f2_f3 nice -n 19 sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh > A/record_f2f3_run.txt 2>&1; echo "exit $?" > A/record_f2f3_exit.txt; date -u >> A/record_f2f3_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
6. After it: the exit status; the last line (`verify_plateau_slide_failure: PASS` expected); the number of lines;
   every line containing `warning` or `error`; a listing of the destination (exactly the five names); for each,
   bytes and sha256, `cmp` against the working-tree file `F23/<name>` and the sha256 of the blob `BASE:F23/<name>`.
   A table as in step 3.
7. RUN 3, THE TOP-RIGHT-CELL FOCUSED DRIVER (inherited), ONCE, after step 6:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_trc_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/fcv_record/focused_top_right_cell nice -n 19 sh scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh > A/record_trc_run.txt 2>&1; echo "exit $?" > A/record_trc_exit.txt; date -u >> A/record_trc_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
8. After it: the exit status; the last line (`verify_plateau_top_right_cell: PASS` expected); the number of lines;
   every line containing `warning` or `error`; a listing of the destination (exactly the five names); for each,
   bytes and sha256, `cmp` against the working-tree file `TRC/<name>` and the sha256 of the blob `BASE:TRC/<name>`.
   A table as in step 3.
9. RUN 4, THE LOWER-ROW-SEPARATION FOCUSED DRIVER (inherited), ONCE, after step 8:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_lrs_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/fcv_record/focused_lower_row_separation nice -n 19 sh scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh > A/record_lrs_run.txt 2>&1; echo "exit $?" > A/record_lrs_exit.txt; date -u >> A/record_lrs_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
10. After it: the exit status; the last line (`verify_plateau_lower_row_separation: PASS` expected); the number of
   lines; every line containing `warning` or `error`; a listing of the destination (exactly the five names); for
   each, bytes and sha256, `cmp` against the working-tree file `LRS/<name>` and the sha256 of the blob
   `BASE:LRS/<name>`. A table as in step 3.
11. RUN 5, THE SOUTH-SUPPORT-SIDE FOCUSED DRIVER (inherited), ONCE, after step 10:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_sss_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/fcv_record/focused_south_support_side nice -n 19 sh scripts/plateau_south_support_side/verify_plateau_south_support_side.sh > A/record_sss_run.txt 2>&1; echo "exit $?" > A/record_sss_exit.txt; date -u >> A/record_sss_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
12. After it: the exit status; the last line (`verify_plateau_south_support_side: PASS` expected); the number of
   lines; every line containing `warning` or `error`; a listing of the destination (exactly the five names); for
   each, bytes and sha256, `cmp` against the working-tree file `SSS/<name>` and the sha256 of the blob
   `BASE:SSS/<name>`. A table as in step 3.
13. RUN 6, THE NEW FOCUSED DRIVER, ONCE, after step 12:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_fcv_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/fcv_record/focused_first_contact_visit_count nice -n 19 sh scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh > A/record_fcv_run.txt 2>&1; echo "exit $?" > A/record_fcv_exit.txt; date -u >> A/record_fcv_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
14. After it: the exit status; the last line (`verify_plateau_first_contact_visit_count: PASS` expected); the number
   of lines; every line containing `warning` or `error`; a listing of the destination (exactly five files:
   `toolchain.txt` and the four `plateau_first_contact_visit_count_*` files); for each, bytes and sha256, and `cmp`
   against the same-named file of your last successful development run (expected identical: say so per file, or
   report the difference).
15. THE REPOSITORY BUILD OF RECORD, ONCE, after step 14 (the commission: "run the repository build serially on the M2"): `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_build_start.txt && nice -n 19 lake build > A/record_build_run.txt 2>&1; echo "exit $?" > A/record_build_exit.txt; date -u >> A/record_build_exit.txt`
   (with `A` written out), BACKGROUND option if it may exceed two minutes. Report the exit status, the last line and
   every line containing `warning` or `error`. (The root does not import the new directory, so this build does not
   compile the two new modules; their explicit builds of record are the new driver's own in run 6: say which lines
   of `A/record_fcv_run.txt` show them.)
16. State check, read-only: the status per rule 4 (the 20 lines of step 0); nothing staged; `diff --stat` empty;
   `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_fcv/tracked.sha256` with the
   repository as working directory, its output redirected to a file under `A` (count the OK lines; every line OK);
   the digests of the seven frozen files a last time; the status and `diff --stat` of `CK` a last time.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A frozen digest differs. A destination is not fresh
in step 0. A run fails or is refused (no rerun, no cleanup). An output of the fourteen or of one of the four fives
differs from its baseline blob (report it; change nothing). The status of the repository or of `CK` shows an entry
that this brief does not expect.

## Hand-back 3 (final message; concise, by item)
First line `PHASE 3 COMPLETE: six runs of record passed; fourteen and four times five outputs identical to their baseline blobs; nothing staged`
or `STOPPED: ...`. Then: step 0's freshness results; run 1 (start, end, exit, last line, lines, warning/error
lines); the table of the fourteen; the comparison of the run output with the earlier one; step 4; runs 2 to 5 (each:
start, end, exit, last line, lines) and their four tables of five; run 6 (start, end, exit, last line, lines), its
five files and their comparison with the development run; the repository build of step 15; the state check; every
failure, breach and harness display with its clock reading — count your messages with more than one tool call, your
commands with a relative repository path (the stated exceptions of steps 5, 7, 9, 11 and 13 are named as such) and
your commands with a second `cd` before you write a number; whether your context was compacted; what you did NOT do.
