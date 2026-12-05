# Brief — M2: the top-right footprint cell and first contact — Phase 3 (the three runs of record)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/trf_inputs_open/brief_trf.md`: paths, rules 1 to 16) and the Phase 2 brief stay in force with the changes stated
here. This brief is `P3/brief_trf_phase3.md`, `P3` = `SP/trf_inputs_phase3` (read-only). The commission wins over
every brief. Nothing here authorises a push, a tag, an amend, a change of an existing file or of one of the six new
files (the module and the five driver files are FROZEN at the digests of section 1), staging, a commit, or any
network use. ONE tool call per message, as before.

## 1. What stands after Phase 2
- Phase 2 is accepted. My script audit of your record from my send stamp (39 tool calls: Bash 20, Edit 8, Read 6,
  Write 4 and your hand-back call) confirms your counts: one message with more than one tool call (two Edit calls on
  your scratch file `make_driver.py`; the audit dates it 16:35:12), no error-flagged result, no command without the
  leading `cd`, none with a second `cd`, no relative repository path, no git mutation, no network command, no Read
  of a closed module or under my review folders. The audit's one match for a Python call without `-I` is
  `python3 --version` in your step 0; I read it and count no breach.
- My state check at 16:44:36 GMT: 20 status entries (the author's 17, the record, the module's folder, the driver's
  folder), nothing staged, all 9,077 tracked and 8,374 archive files of the baseline lists unchanged, the
  author-owned untracked list unchanged by count and digest.
- I compared the five driver files with the model after the inverse of the three name replacements and read every
  remaining hunk: each is one of your classes (b) to (e). I accept the points you flagged (the guard's `PROGRAM`
  name, the local identifier, the rewordings, what you left unchanged).
- My own sample of the checker, written before I saw the driver (53 cases on copies of your development run's
  outputs, of the module and of the two Lean driver files): 52 behaved as I wanted. The one that did not: the
  lexical scan passes a public theorem of the target's short name declared inside a nested namespace; a record of
  that kernel name is refused by W9 (my case N5 of the same sample). I record it as a limit of the scan, covered by
  W9, and change nothing.
- The expected statement equals my fixed target as Lean printed it in my conformance run with proof terms printed,
  after the normalisation my script states (namespace prefixes removed, white space); it holds no elision mark. The
  names of your development run's audit transcript and the 24 export roots of my independent check are equal as sets.
- **The six new files are now FROZEN** (sha256):
  - `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` `ae0c51e0a7cd452c47d2fd8108ea4d7090bf1d032ace0cb3718bfe3759b0fb64`
  - `scripts/plateau_top_right_cell/KernelAudit.lean` `c169195d9de0a0e6727f5e407e3915510f0120ffeb2e37d10665cbdf8ee63824`
  - `scripts/plateau_top_right_cell/TheoremStatements.lean` `65e49376322aeb950bbdfa8d5b7a353715cf2cb56395e7d082ee0d15405e2454`
  - `scripts/plateau_top_right_cell/check_outputs.py` `6983eff6ee9d15b73769a614eaa66f6bf962e245e4cf9c27e1a292dfe579fd56`
  - `scripts/plateau_top_right_cell/expected_theorem_statements.txt` `eb2ebc4a009932f3923557a7409496cf1f75c2fa45d2f821ce8114ef29a7d038`
  - `scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` `7e6c5bde9c66ba9028356d5d21457742f006f7e810e3b2bac17a920dfdabff1d`
- My independent check (exporter and nanoda on a fresh build of a snapshot of the module) passed while you were idle
  after Phase 1: 3,421 declarations checked with no errors, from 24 export roots. Nothing of it is your task.

## 2. The task: three runs, each ONCE, one after the other, and their comparisons
The commission: "Run scripts/verify_parity.sh and scripts/plateau_slide_failure/verify_plateau_slide_failure.sh, each
into a separate fresh destination outside every previous archive. Compare the 14 inherited parity outputs with their
parent blobs in docs/m2_plateau_mask_arcs_slide_failure_evidence/ and the five F2/F3 outputs with
docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/focused/. Record the new theorem checks separately.
Use serial M2 resources."

Names used below (write every path out in full in your commands):
- `EV` = `docs/m2_top_right_cell_first_contact_evidence` (repository-relative; absolute
  `/Users/liamwelsh/Claude/turmite-lean/docs/m2_top_right_cell_first_contact_evidence`). It does not exist. It is the
  destination of the accepted verifier, which accepts no destination outside `docs/` (its line 162).
- `REC` = `/private/tmp/claude-501/s/287161708042/scratchpad/trf_record`: an EMPTY directory that I created at
  16:37 GMT for the two focused runs, outside the repository and outside every archive (no directory on the chain
  from it up to `/` directly holds a `toolchain.txt`, by my check at 16:37:08 GMT). The focused drivers refuse every
  destination beneath a directory of `docs/` whose name ends in `_evidence` (class `archive`), so their runs of
  record go here, as the F2/F3 driver's last run of record did (an ordinary scratch parent), and I place copies in
  the evidence folder later with their digests. The two destinations: `REC/focused_f2_f3` and
  `REC/focused_top_right_cell`. Neither exists.
- `PAR` = `docs/m2_plateau_mask_arcs_slide_failure_evidence`; `F23` =
  `docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/focused`. `BASE` =
  `d1a25f270b56f988d84e54ae7ff584ecab3006e4` (HEAD; it will be the parent of the milestone's commit, so its blobs
  are the "parent blobs").
- In this phase rule 8 is extended by exactly this: you may list and read the FOURTEEN named files of `PAR` below
  and `PAR/verify_parity_output.txt`, and the FIVE files of `F23`, in the working tree and as blobs of `BASE`, and
  nothing else of those two folders; you may read `EV` and the two destinations under `REC` once they exist.

The fourteen names: `toolchain.txt`; `kernel_axiom_audit.txt`, `theorem_statements.txt`; and with each of the
prefixes `highways_`, `plateau_`, `plateau_separation_`, `plateau_first_contact_`, `plateau_terminal_sliding_` the
two files `<prefix>kernel_axiom_audit.txt` and `<prefix>theorem_statements.txt`; and
`plateau_terminal_sliding_kernel_identities.txt`. The five names of `F23`: `toolchain.txt` and
`plateau_slide_failure_kernel_axiom_audit.txt`, `plateau_slide_failure_kernel_declarations.txt`,
`plateau_slide_failure_kernel_identities.txt`, `plateau_slide_failure_theorem_statements.txt`.

### Steps (one tool call per message; clock readings by command; every output you need later is redirected to a file under `A` by the command itself)
0. Preflight, read-only: `date -u`; HEAD, branch; the status per rule 4 (expected 20 lines; nothing
   staged: `diff --cached --stat` empty; `diff --stat` empty); the digests of the six frozen files (section 1) —
   STOP if one differs; FRESHNESS, each by its own command and each recorded: `ls -la` of the absolute `EV` path
   fails with "No such file or directory"; a listing of the NAMES in `docs/` (`ls` of the one directory, no
   recursion) filtered case-insensitively for `m2_top_right_cell_first_contact` shows exactly ONE name, the record
   `m2_top_right_cell_first_contact_instruction_verbatim.md`; `git -C ... ls-files` filtered for the same stem is
   empty; `ls -la` of `REC` shows an empty directory; `ls -la` of each of the two destinations under `REC` fails.
1. RUN 1, THE ACCEPTED VERIFIER, ONCE, exactly as its usage line writes it (the one stated exception to rule 1's
   absolute paths: the destination and the script are given repository-relative, as the verifier documents):
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_parity_start.txt && EVIDENCE=docs/m2_top_right_cell_first_contact_evidence nice -n 19 sh scripts/verify_parity.sh > A/record_parity_run.txt 2>&1; echo "exit $?" > A/record_parity_exit.txt; date -u >> A/record_parity_exit.txt`
   (with `A` written out as the absolute path), started with the BACKGROUND option; by my notes earlier runs took about three
   to four minutes. NO Bash command between the launch and the harness's completion notice. If it fails or stops,
   you do NOT rerun it and you do NOT clean up — STOP and hand back with the output.
2. After the notice: the exit status; the last line (`verify_parity: PASS` expected); the number of lines; every
   line containing `warning` or `error` (case-insensitive; expected none — report each one verbatim if any).
3. The destination: a listing of `EV` (names, sizes, modes): exactly the fourteen names, nothing else. For each of
   the fourteen: `cmp` against the working-tree file `PAR/<name>` AND a comparison of its sha256 with the sha256 of
   the blob `BASE:PAR/<name>` (`git -C ... cat-file blob` piped to `shasum -a 256`, or a small `python3 -I` script
   of yours that starts only that git process). A table: name, bytes, sha256, identical to the working-tree file
   (yes/no), identical to the parent blob (yes/no). Then compare `A/record_parity_run.txt` with
   `PAR/verify_parity_output.txt` line by line and report every differing line (none, or which).
4. What run 1 changed in the repository outside `EV`: the status per rule 4 (expected one line more than in step
   0: `?? docs/m2_top_right_cell_first_contact_evidence/`); `diff --stat` empty (the verifier regenerates six
   `scripts/*/TheoremStatements.lean` files and is expected to write the same bytes); `diff --name-only BASE -- scripts`
   empty; the digests of the six frozen files again.
5. RUN 2, THE F2/F3 FOCUSED DRIVER, ONCE, after step 4, from the repository root (the script path repository-
   relative, the usage form; the destination absolute):
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_f2f3_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/trf_record/focused_f2_f3 nice -n 19 sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh > A/record_f2f3_run.txt 2>&1; echo "exit $?" > A/record_f2f3_exit.txt; date -u >> A/record_f2f3_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
6. After it: the exit status; the last line (`verify_plateau_slide_failure: PASS` expected); the number of lines;
   every line containing `warning` or `error`; a listing of the destination (exactly the five names); for each,
   bytes and sha256, `cmp` against the working-tree file `F23/<name>` and the sha256 of the blob `BASE:F23/<name>`.
   A table as in step 3.
7. RUN 3, THE NEW FOCUSED DRIVER, ONCE, after step 6:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/record_trc_start.txt && EVIDENCE=/private/tmp/claude-501/s/287161708042/scratchpad/trf_record/focused_top_right_cell nice -n 19 sh scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh > A/record_trc_run.txt 2>&1; echo "exit $?" > A/record_trc_exit.txt; date -u >> A/record_trc_exit.txt`
   On failure or refusal STOP: no rerun, no cleanup.
8. After it: the exit status; the last line (`verify_plateau_top_right_cell: PASS` expected); the number of lines;
   every line containing `warning` or `error`; a listing of the destination (exactly five files: `toolchain.txt`
   and the four `plateau_top_right_cell_*` files); for each, bytes and sha256, and `cmp` against the same-named
   file of `/private/tmp/claude-501/s/287161708042/scratchpad/trf/dev_evidence_1`, your last successful development run (expected identical: say so per file, or report the
   difference).
9. State check, read-only: the status per rule 4 (the count of step 4); nothing staged; `diff --stat` empty;
   `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_trf/tracked.sha256` with the
   repository as working directory, its output redirected to a file under `A` (count the OK lines; every line OK);
   the digests of the six frozen files a last time.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A frozen digest differs. A destination is not fresh
in step 0. A run fails or is refused (no rerun, no cleanup). An output of the fourteen or of the five differs from
its parent blob (report it; change nothing). The status shows an entry that this brief does not expect.

## Hand-back 3 (final message; concise, by item)
First line `PHASE 3 COMPLETE: three runs of record passed; fourteen and five outputs identical to their parent blobs; nothing staged`
or `STOPPED: ...`. Then: step 0's freshness results; run 1 (start, end, exit, last line, lines, warning/error
lines); the table of the fourteen; the comparison of the run output with the earlier one; step 4; run 2 (start, end,
exit, last line, lines) and the table of the five; run 3 (start, end, exit, last line, lines), its five files and
their comparison with the development run; the state check; every failure, breach and harness display with its
clock reading — count your messages with more than one tool call, your commands with a relative repository path
(the stated exceptions of steps 1, 5 and 7 are named as such) and your commands with a second `cd` before you write
a number; whether your context was compacted; what you did NOT do.
