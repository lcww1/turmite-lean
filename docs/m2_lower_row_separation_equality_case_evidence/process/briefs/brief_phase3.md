# Brief — M2: lower-row separation — Phase 3 (the four runs of record)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/lrs_inputs_open/brief_lrs.md`: paths, rules 1 to 16) and the Phase 2 brief stay in force with the changes stated
here. This brief is `P3/brief_lrs_phase3.md`, `P3` = `SP/lrs_inputs_phase3` (read-only). The commission wins over
every brief. Nothing here authorises a push, a tag, an amend, a change of an existing file or of one of the six new
files (the module and the five driver files are FROZEN at the digests of section 1), staging, a commit, or any
network use. ONE tool call per message, as before.

## 1. What stands after Phase 2
- Phase 2 is accepted. My script audit of your record (46 tool calls from my send stamp) finds no message with more
  than one tool call, no error-flagged result, no command without the leading `cd`, none with a second `cd`, no git
  mutation and no network command; its one match for "python without -I" is the `python3 --version` of your
  preflight, which I do not count as a breach. My state check at 13:04:42 GMT: 20 entries (the author's 17, the
  record, the module directory, the driver directory), nothing staged, all 9,510 tracked, 8,797 archive and 1,514
  untracked baseline files unchanged.
- My checks of the driver. The five files against the model after the inverse of the name replacements: I read every
  remaining hunk (the imports, the two target names and the plural wording, the descriptive text, the second
  `pp.proofs` pair, the `lake build` line) and accept the driver without change. Both captured signatures equal my
  fixed targets after the normalisation my script states (0 elision marks). The names of your development run's
  audit transcript are my five export roots, and all 180 files of my snapshot equal the working tree. My own sample
  of the checker (written before I saw the driver; 62 cases on copies of your development outputs; Python only)
  behaves as wanted in 61. The one exception is inherited from the model: the lexical SCAN passes a public theorem of
  a target's short name placed inside a nested namespace, while the same name as a kernel record is refused by the
  check (W9). Nothing is changed for it; the report will state it as a limit.
- FROZEN from now on, with these digests (STOP if one differs at any check):
  - `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean`
    sha256 `b22d39e34bb106c2319cf2d593f03914e8ced3af2d47efeabc820d6be6d857df`
  - `scripts/plateau_lower_row_separation/KernelAudit.lean`
    sha256 `9da54d28c4c18aea6ca328f4a7cbd765deb85cd474b499ba1a95abcfa6a10f31`
  - `scripts/plateau_lower_row_separation/TheoremStatements.lean`
    sha256 `e2276e17c5d08357d9dc9d995556130cee290e5d8f1ed9455cb77f8888f08305`
  - `scripts/plateau_lower_row_separation/check_outputs.py`
    sha256 `fbaf252c42816e3a7daf3ceba1400fb11c8ffe9d8a426b8fc83c86f781ca939f`
  - `scripts/plateau_lower_row_separation/expected_theorem_statements.txt`
    sha256 `4981a0b6644f0e9155545b2ead58384c76c7b293e08bbb1a86862904c2206db8`
  - `scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh`
    sha256 `aeb95456f14cd8c222e696bcbfe5f03beee11e8977074831d49841925bf5011a`

## 2. The task: four runs, each ONCE, one after the other, and their comparisons
The commission: "Run the inherited scripts/verify_parity.sh, scripts/plateau_slide_failure/verify_plateau_slide_failure.sh
and scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh serially, each into a distinct fresh destination
outside every prior archive. Compare their 14, five and five standard outputs byte for byte with the baseline blobs in
docs/m2_top_right_cell_first_contact_evidence/ at its root, focused_f2_f3/ and focused/, respectively. Identify the
independent evidence for the new theorem separately."

Names used below (write every path out in full in your commands):
- `EV` = `docs/m2_lower_row_separation_equality_case_evidence` (repository-relative; absolute
  `/Users/liamwelsh/Claude/turmite-lean/docs/m2_lower_row_separation_equality_case_evidence`). It does not exist. It
  is the destination of the accepted verifier, which accepts no destination outside `docs/` (its line 162).
- `REC` = `/private/tmp/claude-501/s/287161708042/scratchpad/lrs_record`: an EMPTY directory that I created at
  13:00:22 GMT for the three focused runs, outside the repository and outside every archive (no directory on the
  chain from it up to `/` directly holds a `toolchain.txt`, by my check at 13:00:22 GMT). The focused drivers
  refuse every destination beneath a directory of `docs/` whose name ends in `_evidence` (class `archive`), so their
  runs of record go here, as in the previous Lean milestone, and I place copies in the evidence folder later with
  their digests. The three destinations: `REC/focused_f2_f3`, `REC/focused_top_right_cell` and
  `REC/focused_lower_row_separation`. None exists.
- `PAR` = `docs/m2_top_right_cell_first_contact_evidence` (its ROOT holds the fourteen outputs and
  `verify_parity_output.txt` of the previous run of the verifier); `F23` = `PAR/focused_f2_f3`; `TRC` =
  `PAR/focused`. `BASE` = `487ffcd11f38bab625d25d65bd7c666d5d6701fd` (HEAD; it will be the parent of the milestone's
  commit, so its blobs are the commission's "baseline blobs").
- In this phase rule 8 is extended by exactly this: you may list and read the FOURTEEN named files of `PAR` below
  and `PAR/verify_parity_output.txt`, the FIVE files of `F23` and the FIVE files of `TRC`, in the working tree and as
  blobs of `BASE`, and nothing else of that folder; you may read `EV` and the three destinations under `REC` once
  they exist.

The fourteen names: `toolchain.txt`; `kernel_axiom_audit.txt`, `theorem_statements.txt`; and with each of the
prefixes `highways_`, `plateau_`, `plateau_separation_`, `plateau_first_contact_`, `plateau_terminal_sliding_` the
two files `<prefix>kernel_axiom_audit.txt` and `<prefix>theorem_statements.txt`; and
`plateau_terminal_sliding_kernel_identities.txt`. The five names of `F23`: `toolchain.txt` and
`plateau_slide_failure_kernel_axiom_audit.txt`, `plateau_slide_failure_kernel_declarations.txt`,
`plateau_slide_failure_kernel_identities.txt`, `plateau_slide_failure_theorem_statements.txt`. The five names of
`TRC`: `toolchain.txt` and the four `plateau_top_right_cell_*` files with the same four endings.

### Steps (one tool call per message; clock readings by command; every output you need later is redirected to a file under `A` by the command itself)
0. Preflight, read-only: `date -u`; HEAD, branch; the status per rule 4 (expected 20 lines; nothing
   staged: `diff --cached --stat` empty; `diff --stat` empty); the digests of the six frozen files (section 1) —
   STOP if one differs; FRESHNESS, each by its own command and each recorded: `ls -la` of the absolute `EV` path
   fails with "No such file or directory"; a listing of the NAMES in `docs/` (`ls` of the one directory, no
   recursion) filtered case-insensitively for `m2_lower_row_separation_equality_case` shows exactly ONE name, the
   record `m2_lower_row_separation_equality_case_instruction_verbatim.md`; `git -C ... ls-files` filtered for the
   same stem is empty; `ls -la` of `REC` shows an empty directory; `ls -la` of each of the three destinations under
   `REC` fails.
1. RUN 1, THE ACCEPTED VERIFIER, ONCE, exactly as its usage line writes it (the one stated exception to rule 1's
   absolute paths: the destination and the script are given repository-relative, as the verifier documents):
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_parity_start.txt && EVIDENCE=docs/m2_lower_row_separation_equality_case_evidence nice -n 19 sh scripts/verify_parity.sh > A/record_parity_run.txt 2>&1; echo "exit $?" > A/record_parity_exit.txt; date -u >> A/record_parity_exit.txt`
   (with `A` written out as the absolute path), started with the BACKGROUND option; by my notes earlier runs took
   about three to four minutes. NO Bash command between the launch and the harness's completion notice. If it fails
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
   0: `?? docs/m2_lower_row_separation_equality_case_evidence/`); `diff --stat` empty (the verifier regenerates six
   `scripts/*/TheoremStatements.lean` files and is expected to write the same bytes); `diff --name-only BASE --
   scripts` empty; the digests of the six frozen files again.
5. RUN 2, THE F2/F3 FOCUSED DRIVER, ONCE, after step 4, from the repository root (the script path repository-
   relative, the usage form; the destination absolute):
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_f2f3_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/lrs_record/focused_f2_f3 nice -n 19 sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh > A/record_f2f3_run.txt 2>&1; echo "exit $?" > A/record_f2f3_exit.txt; date -u >> A/record_f2f3_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
6. After it: the exit status; the last line (`verify_plateau_slide_failure: PASS` expected); the number of lines;
   every line containing `warning` or `error`; a listing of the destination (exactly the five names); for each,
   bytes and sha256, `cmp` against the working-tree file `F23/<name>` and the sha256 of the blob `BASE:F23/<name>`.
   A table as in step 3.
7. RUN 3, THE TOP-RIGHT-CELL FOCUSED DRIVER (inherited), ONCE, after step 6:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_trc_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/lrs_record/focused_top_right_cell nice -n 19 sh scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh > A/record_trc_run.txt 2>&1; echo "exit $?" > A/record_trc_exit.txt; date -u >> A/record_trc_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
8. After it: the exit status; the last line (`verify_plateau_top_right_cell: PASS` expected); the number of lines;
   every line containing `warning` or `error`; a listing of the destination (exactly the five names); for each,
   bytes and sha256, `cmp` against the working-tree file `TRC/<name>` and the sha256 of the blob `BASE:TRC/<name>`.
   A table as in step 3.
9. RUN 4, THE NEW FOCUSED DRIVER, ONCE, after step 8:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_lrs_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/lrs_record/focused_lower_row_separation nice -n 19 sh scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh > A/record_lrs_run.txt 2>&1; echo "exit $?" > A/record_lrs_exit.txt; date -u >> A/record_lrs_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
10. After it: the exit status; the last line (`verify_plateau_lower_row_separation: PASS` expected); the number of
   lines; every line containing `warning` or `error`; a listing of the destination (exactly five files:
   `toolchain.txt` and the four `plateau_lower_row_separation_*` files); for each, bytes and sha256, and `cmp`
   against the same-named file of your last successful development run (expected identical: say so per file, or
   report the difference).
11. State check, read-only: the status per rule 4 (the count of step 4); nothing staged; `diff --stat` empty;
   `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_lrs/tracked.sha256` with the
   repository as working directory, its output redirected to a file under `A` (count the OK lines; every line OK);
   the digests of the six frozen files a last time.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A frozen digest differs. A destination is not fresh
in step 0. A run fails or is refused (no rerun, no cleanup). An output of the fourteen or of one of the two fives
differs from its baseline blob (report it; change nothing). The status shows an entry that this brief does not
expect.

## Hand-back 3 (final message; concise, by item)
First line `PHASE 3 COMPLETE: four runs of record passed; fourteen, five and five outputs identical to their baseline blobs; nothing staged`
or `STOPPED: ...`. Then: step 0's freshness results; run 1 (start, end, exit, last line, lines, warning/error
lines); the table of the fourteen; the comparison of the run output with the earlier one; step 4; run 2 (start, end,
exit, last line, lines) and its table of five; run 3 likewise with its table of five; run 4 (start, end, exit, last
line, lines), its five files and their comparison with the development run; the state check; every failure, breach
and harness display with its clock reading — count your messages with more than one tool call, your commands with a
relative repository path (the stated exceptions of steps 1, 5, 7 and 9 are named as such) and your commands with a
second `cd` before you write a number; whether your context was compacted; what you did NOT do.
