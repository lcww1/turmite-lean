# Brief — M2: the south support side and a shared base curve — Phase 3 (the five runs of record)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/ssc_inputs_open/brief_ssc.md`: paths, rules 1 to 16) and the Phase 2 brief stay in force with the changes stated
here. This brief is `P3/brief_ssc_phase3.md`, `P3` = `SP/ssc_inputs_phase3` (read-only). The commission wins over
every brief. Nothing here authorises a push, a tag, an amend, a change of an existing file or of one of the seven new
files (the two modules and the five driver files are FROZEN at the digests of section 1), staging, a commit, or any
network use. ONE tool call per message, as before.

## 1. What stands after Phase 2
- **Phase 2 is received; the driver is accepted as it is.** My own comparison (a script of mine: the inverse of the
  three name replacements applied to your five files, then a line diff against the model's five) leaves these hunks,
  each read by me: the two import lines in `KernelAudit.lean` and in `TheoremStatements.lean`; the "taken unchanged
  from" comment; the comment line and the two `#check` targets of `TheoremStatements.lean`; five lines of
  `check_outputs.py` (two docstring sentences, the W4 sentence, the summary-line sentence, `TARGET_NAMES`); the
  expected statements; and in the shell script the header, four descriptive lines in three places and the one
  `lake build` line. The guard, the grammar, W1 to W11, the scan rules and the exit statuses are the model's. I accept
  the header of four comment lines (511 lines against the model's 510): it is comment text.
- Both signatures captured by your development run equal my printed targets (my comparison script, after its stated
  normalisation of namespace prefixes); the expected file is byte-identical to the captured one (`cmp`, status 0).
- The 39 names of the development run's transcript equal my 39 export roots as sets, and the defining module and the
  kind of each of the 39 table rows equal my independent inventory (SouthSide 27, SharedBaseCurve 12; no differing
  row).
- My own sample of the checker, written before I saw the driver and run at 00:22:12 to 00:22:13 GMT on the outputs of
  your development run (Python only; no Lean process): 71 cases, 68 behave as a checker establishing the driver's
  claims should. The three others are limits, not defects to repair now: (i) a public theorem with a target's short
  name inside a nested namespace passes the scan (the inherited limit that your list names); (ii) a table whose row
  for the first public target names the module `SharedBaseCurve` passes the checker (a public name carries no module
  component; the table is written by Lean, and my inventory agrees with it on every row); (iii) the limit of your
  C18 in the other direction (a copy of `SharedBaseCurve.lean` that also declares a public theorem with the first
  target's short name passes the scan). The report will state the three; the driver is not changed.
- Your record from my send stamp, by my script audit of a copy: 39 tool calls (Bash 19, Edit 4, Read 12, Write 3 and
  your hand-back call); ONE message with two tool calls (the two Edits that you declared); no error-flagged result;
  no command without the leading `cd` or with a second one; 2 commands with `lake` or `lean` as a command word; no
  git mutation, no network command, no `rm`; every Write and Edit under `A`; no command naming a repository path in
  relative form; no compaction mark. The audit's one `python3` without `-I` is the `python3 --version` that my
  Phase 2 brief prescribed in step 0. Rule 2 stays as it is: ONE tool call per message — count before you send.
- State by my check at 00:21:27 GMT: 20 status entries (the author's 17, the record, the module directory, the new
  driver directory), nothing staged, all 9,982 tracked and 9,261 archive files of the baseline lists unchanged, the
  author-owned untracked list unchanged by count and digest.
- FROZEN from now on, with these digests (STOP if one differs at any check):
  - `TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean`: 377 lines, 25460 bytes, sha256
    `5e921324ef222e50ef35f939b6cf30b7e49bdcc69edd2f2dc2b91e071907319f`
  - `TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean`: 257 lines, 17838 bytes, sha256
    `f8cfb56fc9375919c5c6d44d624fe1e7015860f03d6ad7f0a9999e9f09f56d22`
  - `scripts/plateau_south_support_side/KernelAudit.lean`: 82 lines, 5501 bytes, sha256
    `ee7ec4300003549d9a21890f475bf059f4cfa2f0e66a39bb2a99bf3087311c57`
  - `scripts/plateau_south_support_side/TheoremStatements.lean`: 8 lines, 660 bytes, sha256
    `a8a0f08c65e525c968ff9e21cdf6be2910985cf16d04d025e300d34d538df102`
  - `scripts/plateau_south_support_side/check_outputs.py`: 527 lines, 29244 bytes, sha256
    `0b706f60bf09e5311b52e65c4f5e081ebebe9a3c79eddd00cd13ffdbef603be8`
  - `scripts/plateau_south_support_side/expected_theorem_statements.txt`: 80 lines, 5178 bytes, sha256
    `4a23f8e2417d5f19ef65ff1aa199255ae8e1dff190e131f4647b4bcbbfbc9f6c`
  - `scripts/plateau_south_support_side/verify_plateau_south_support_side.sh`: 511 lines, 35159 bytes, sha256
    `122bc89a3cc581d94e61c949c3574842770c5aad8d814b2e9804e8b4616307e3`

## 2. The task: five runs, each ONCE, one after the other, and their comparisons
The commission: "Run the four inherited drivers serially into separate fresh destinations outside every archive.
Compare their standard outputs byte for byte with the 1084a422 blobs under
docs/m2_lower_row_separation_equality_case_evidence/ as follows.

  scripts/verify_parity.sh                                          root, 14 outputs
  scripts/plateau_slide_failure/verify_plateau_slide_failure.sh       focused_f2_f3/, 5
  scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh     focused_top_right_cell/, 5
  scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh   focused/, 5"
and, for the new modules, "Build each new proof module explicitly and run the repository build serially on the M2."
The fifth run is the new focused driver's run of record.

Names used below (write every path out in full in your commands):
- `EV` = `docs/m2_south_support_side_shared_base_curve_evidence` (repository-relative; absolute
  `/Users/liamwelsh/Claude/turmite-lean/docs/m2_south_support_side_shared_base_curve_evidence`). It does not exist.
  It is the destination of the accepted verifier, which accepts no destination outside `docs/` (its lines 161 and
  162). It is a NEW directory: it lies in none of the 113 inherited archive directories.
- `REC` = `/private/tmp/claude-501/s/287161708042/scratchpad/ssc_record`: an EMPTY directory that I created at
  00:24:11 GMT for the four focused runs, outside the repository and outside every archive (no directory on the
  chain from it up to `/` directly holds a `toolchain.txt`, by my check at that time). The focused drivers refuse
  every destination beneath a directory of `docs/` whose name ends in `_evidence` (class `archive`), so their runs of
  record go here, as in the previous Lean milestone, and I place copies in the evidence folder later with their
  digests. The four destinations: `REC/focused_f2_f3`, `REC/focused_top_right_cell`,
  `REC/focused_lower_row_separation` and `REC/focused_south_support_side`. None exists.
- `PAR` = `docs/m2_lower_row_separation_equality_case_evidence` (its ROOT holds the fourteen outputs and
  `verify_parity_output.txt` of the previous run of the verifier); `F23` = `PAR/focused_f2_f3`; `TRC` =
  `PAR/focused_top_right_cell`; `LRS` = `PAR/focused`. `BASE` = `1084a422924579ab3e9b03bb0c242cd0d50d0721` (HEAD; it
  will be the parent of the milestone's commit, so its blobs are the commission's "1084a422 blobs").
- In this phase rule 8 is extended by exactly this: you may list and read the FOURTEEN named files of `PAR` below
  and `PAR/verify_parity_output.txt`, the FIVE files of `F23`, the FIVE files of `TRC` and the FIVE files of `LRS`,
  in the working tree and as blobs of `BASE`, and nothing else of that folder; you may read `EV` and the four
  destinations under `REC` once they exist.

The fourteen names: `toolchain.txt`; `kernel_axiom_audit.txt`, `theorem_statements.txt`; and with each of the
prefixes `highways_`, `plateau_`, `plateau_separation_`, `plateau_first_contact_`, `plateau_terminal_sliding_` the
two files `<prefix>kernel_axiom_audit.txt` and `<prefix>theorem_statements.txt`; and
`plateau_terminal_sliding_kernel_identities.txt`. The five names of `F23`: `toolchain.txt` and
`plateau_slide_failure_kernel_axiom_audit.txt`, `plateau_slide_failure_kernel_declarations.txt`,
`plateau_slide_failure_kernel_identities.txt`, `plateau_slide_failure_theorem_statements.txt`. The five names of
`TRC`: `toolchain.txt` and the four `plateau_top_right_cell_*` files with the same four endings. The five names of
`LRS`: `toolchain.txt` and the four `plateau_lower_row_separation_*` files with the same four endings.

### Steps (one tool call per message; clock readings by command; every output you need later is redirected to a file under `A` by the command itself)
0. Preflight, read-only: `date -u`; HEAD, branch; the status per rule 4 (expected 20 lines; nothing
   staged: `diff --cached --stat` empty; `diff --stat` empty); the digests of the seven frozen files (section 1) —
   STOP if one differs; FRESHNESS, each by its own command and each recorded: `ls -la` of the absolute `EV` path
   fails with "No such file or directory"; a listing of the NAMES in `docs/` (`ls` of the one directory, no
   recursion) filtered case-insensitively for `m2_south_support_side_shared_base_curve` shows exactly ONE name, the
   record `m2_south_support_side_shared_base_curve_instruction_verbatim.md`; `git -C ... ls-files` filtered for the
   same stem is empty; `ls -la` of `REC` shows an empty directory; `ls -la` of each of the four destinations under
   `REC` fails.
1. RUN 1, THE ACCEPTED VERIFIER, ONCE, exactly as its usage line writes it (the one stated exception to rule 1's
   absolute paths: the destination and the script are given repository-relative, as the verifier documents):
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_parity_start.txt && EVIDENCE=docs/m2_south_support_side_shared_base_curve_evidence nice -n 19 sh scripts/verify_parity.sh > A/record_parity_run.txt 2>&1; echo "exit $?" > A/record_parity_exit.txt; date -u >> A/record_parity_exit.txt`
   (with `A` written out as the absolute path), started with the BACKGROUND option (rule 9: it may exceed two
   minutes). NO Bash command between the launch and the harness's completion notice. If it fails
   or stops, you do NOT rerun it and you do NOT clean up — STOP and hand back with the output.
2. After the notice: the exit status; the last line (`verify_parity: PASS` expected); the number of lines; every
   line containing `warning` or `error` (case-insensitive; expected none — report each one verbatim if any).
3. The destination: a listing of `EV` (names, sizes, modes): exactly the fourteen names, nothing else. For each of
   the fourteen: `cmp` against the working-tree file `PAR/<name>` AND a comparison of its sha256 with the sha256 of
   the blob `BASE:PAR/<name>` (`git -C ... cat-file blob` piped to `shasum -a 256`, or a small `python3 -I` script
   of yours that starts only that git process). A table: name, bytes, sha256, identical to the working-tree file
   (yes/no), identical to the baseline blob (yes/no). Then compare `A/record_parity_run.txt` with
   `PAR/verify_parity_output.txt` line by line and report every differing line (none, or which).
4. What run 1 changed in the repository outside `EV`: the status per rule 4 (expected one line more than in step
   0: `?? docs/m2_south_support_side_shared_base_curve_evidence/`); `diff --stat` empty (the verifier regenerates
   six `scripts/*/TheoremStatements.lean` files and is expected to write the same bytes); `diff --name-only BASE --
   scripts` empty; the digests of the seven frozen files again.
5. RUN 2, THE F2/F3 FOCUSED DRIVER (inherited), ONCE, after step 4, from the repository root (the script path
   repository-relative, the usage form; the destination absolute):
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_f2f3_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/ssc_record/focused_f2_f3 nice -n 19 sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh > A/record_f2f3_run.txt 2>&1; echo "exit $?" > A/record_f2f3_exit.txt; date -u >> A/record_f2f3_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
6. After it: the exit status; the last line (`verify_plateau_slide_failure: PASS` expected); the number of lines;
   every line containing `warning` or `error`; a listing of the destination (exactly the five names); for each,
   bytes and sha256, `cmp` against the working-tree file `F23/<name>` and the sha256 of the blob `BASE:F23/<name>`.
   A table as in step 3.
7. RUN 3, THE TOP-RIGHT-CELL FOCUSED DRIVER (inherited), ONCE, after step 6:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_trc_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/ssc_record/focused_top_right_cell nice -n 19 sh scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh > A/record_trc_run.txt 2>&1; echo "exit $?" > A/record_trc_exit.txt; date -u >> A/record_trc_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
8. After it: the exit status; the last line (`verify_plateau_top_right_cell: PASS` expected); the number of lines;
   every line containing `warning` or `error`; a listing of the destination (exactly the five names); for each,
   bytes and sha256, `cmp` against the working-tree file `TRC/<name>` and the sha256 of the blob `BASE:TRC/<name>`.
   A table as in step 3.
9. RUN 4, THE LOWER-ROW-SEPARATION FOCUSED DRIVER (inherited), ONCE, after step 8:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_lrs_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/ssc_record/focused_lower_row_separation nice -n 19 sh scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh > A/record_lrs_run.txt 2>&1; echo "exit $?" > A/record_lrs_exit.txt; date -u >> A/record_lrs_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
10. After it: the exit status; the last line (`verify_plateau_lower_row_separation: PASS` expected); the number of
   lines; every line containing `warning` or `error`; a listing of the destination (exactly the five names); for
   each, bytes and sha256, `cmp` against the working-tree file `LRS/<name>` and the sha256 of the blob
   `BASE:LRS/<name>`. A table as in step 3.
11. RUN 5, THE NEW FOCUSED DRIVER, ONCE, after step 10:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_ssc_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/ssc_record/focused_south_support_side nice -n 19 sh scripts/plateau_south_support_side/verify_plateau_south_support_side.sh > A/record_ssc_run.txt 2>&1; echo "exit $?" > A/record_ssc_exit.txt; date -u >> A/record_ssc_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
12. After it: the exit status; the last line (`verify_plateau_south_support_side: PASS` expected); the number of
   lines; every line containing `warning` or `error`; a listing of the destination (exactly five files:
   `toolchain.txt` and the four `plateau_south_support_side_*` files); for each, bytes and sha256, and `cmp`
   against the same-named file of your last successful development run (expected identical: say so per file, or
   report the difference).
13. THE REPOSITORY BUILD OF RECORD, ONCE, after step 12 (the commission: "run the repository build serially on the
   M2"): `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_build_start.txt && nice -n 19 lake build > A/record_build_run.txt 2>&1; echo "exit $?" > A/record_build_exit.txt; date -u >> A/record_build_exit.txt`
   (with `A` written out), BACKGROUND option if it may exceed two minutes. Report the exit status, the last line and
   every line containing `warning` or `error`. (The two explicit module builds of record are step (iv) of the new
   driver in run 5: say which line of `A/record_ssc_run.txt` shows them.)
14. State check, read-only: the status per rule 4 (the count of step 4); nothing staged; `diff --stat` empty;
   `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_ssc/tracked.sha256` with the
   repository as working directory, its output redirected to a file under `A` (count the OK lines; every line OK);
   the digests of the seven frozen files a last time.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A frozen digest differs. A destination is not fresh
in step 0. A run fails or is refused (no rerun, no cleanup). An output of the fourteen or of one of the three fives
differs from its baseline blob (report it; change nothing). The status shows an entry that this brief does not
expect.

## Hand-back 3 (final message; concise, by item)
First line `PHASE 3 COMPLETE: five runs of record passed; fourteen, five, five and five outputs identical to their baseline blobs; nothing staged`
or `STOPPED: ...`. Then: step 0's freshness results; run 1 (start, end, exit, last line, lines, warning/error
lines); the table of the fourteen; the comparison of the run output with the earlier one; step 4; run 2 (start, end,
exit, last line, lines) and its table of five; runs 3 and 4 likewise, each with its table of five; run 5 (start, end,
exit, last line, lines), its five files and their comparison with the development run; the repository build of
step 13; the state check; every failure, breach and harness display with its clock reading — count your messages
with more than one tool call, your commands with a relative repository path (the stated exceptions of steps 1, 5, 7,
9 and 11 are named as such) and your commands with a second `cd` before you write a number; whether your context was
compacted; what you did NOT do.
