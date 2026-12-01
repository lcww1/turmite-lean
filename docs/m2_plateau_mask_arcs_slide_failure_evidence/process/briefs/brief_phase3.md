# Brief — M2: F2 and F3 in Lean — Phase 3 (the two runs of record)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/psf_inputs_open/brief_psf.md`: paths, rules 1 to 16) and the briefs of Phases 2, 2b and 2c stay in force with the changes stated
here. This brief is `P3/brief_psf_phase3.md`, `P3` = `SP/psf_inputs_phase3` (read-only). The commission wins over
every brief. Nothing here authorises a push, a tag, an amend, a change of an existing file or of one of the seven new
files (the two modules and the five driver files are FROZEN at the digests of section 1), staging, a commit, or any
network use.

## 1. What stands after Phase 2
- Phase 2c is accepted. My script audit of your record (21 tool calls) confirms your counts: no message with more
  than one tool call, no error-flagged result, no command without the leading `cd`, none with a second `cd`, no
  relative repository path, no git mutation, no network command, no Read of a closed module. My state check: 20
  entries, nothing staged, all 8,136 tracked, 7,452 archive and 1,514 untracked baseline files unchanged. I read the
  diff (the three hunks you showed, nothing else); the five outputs of development run 3 are byte-identical to run
  1's (my own `cmp`); the third version of my own sample of the checker, written before I saw your result: 32 of 32
  cases as wanted.
- **The seven new files are now FROZEN** (sha256):
  - `TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean` `b482ba4df0f542cccd16545c3819add5d2b23370ab1b9fcbb7286396ffe1ee06`
  - `TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean` `c3048b6e518cddc8ae1b5b59e37981f47f377a86572e61cc008530560c4218c4`
  - `scripts/plateau_slide_failure/KernelAudit.lean` `72a2d47b8e74543e97a1ab53c188685255b07013bad348b9f9b274457a764ad2`
  - `scripts/plateau_slide_failure/TheoremStatements.lean` `099576124b6daba8faea22aebce476c6ed5269f7e8fa82398b4985f4b3cd9a6f`
  - `scripts/plateau_slide_failure/check_outputs.py` `a8452fc32680d698109a8da70d05fdac91a9b0925966d5c3c1ff8abd35dee9b1`
  - `scripts/plateau_slide_failure/expected_theorem_statements.txt` `4510d32893ff852b720999e3bcb499572c66cd6a14d7ad5583da6da5b076b18a`
  - `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` `ff12019903c3978b43c563b3f50eafd6a8d60083483ddc4ecebdb6ca74563784`
- My independent check (exporter and nanoda on a fresh build of a snapshot of the two modules) passed while you were
  idle: 3,521 declarations checked with no errors; its 18 export roots, its inventory and your audit transcript name
  the same 18 constants; Lake's compiled modules and the fresh build's define the same constants with identical
  types and values. Nothing of it is your task.

## 2. The task: two runs, each ONCE, and their comparisons
The commission: "Run the accepted repository verifier into a genuinely fresh destination. Compare its 14 inherited
outputs byte for byte with the reviewed repair evidence, and identify the independent inventory check in the
successful run. Capture the new theorems' signatures, kernel audit and independent checks separately."

`EV` = `docs/m2_plateau_mask_arcs_slide_failure_evidence` (repository-relative; absolute:
`/Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_mask_arcs_slide_failure_evidence`). It does not exist. `OLD` =
`docs/m2_independent_inventory_case_mode_fallback_evidence` (the reviewed repair evidence of the accepted commit).
In this phase rule 8 is extended by exactly this: you may list and read the FOURTEEN named files of `OLD` below and
its `verify_parity_output.txt`, and nothing else of `OLD`; you may read `EV` once it exists.

The fourteen names: `toolchain.txt`; `kernel_axiom_audit.txt`, `theorem_statements.txt`; and with each of the
prefixes `highways_`, `plateau_`, `plateau_separation_`, `plateau_first_contact_`, `plateau_terminal_sliding_` the
two files `<prefix>kernel_axiom_audit.txt` and `<prefix>theorem_statements.txt`; and
`plateau_terminal_sliding_kernel_identities.txt`.

### Steps (one tool call per message; clock readings by command)
0. Preflight, read-only: `date -u`; HEAD, branch; unfiltered status (expected 20 entries: the author's 17, the
   verbatim record, `?? TurmiteLean/Highways/PlateauSlideFailure/`, `?? scripts/plateau_slide_failure/`); nothing
   staged; `git -C ... diff --stat` empty; the digests of the seven frozen files (section 1) — STOP if one differs;
   FRESHNESS of the destination, each by its own command and each recorded: `ls -la` of the absolute `EV` path
   fails with "No such file or directory"; a listing of the NAMES in `docs/` (names only, `ls` of the one directory
   `docs`, no recursion) filtered case-insensitively for `m2_plateau_mask_arcs_slide_failure` shows exactly ONE
   name, the record `m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md`; `git -C ... ls-files` filtered
   for the same stem is empty. (The independent review of the accepted commit records that the verifier's own
   freshness test can be blind when an I/O error hides the destination; so freshness is established here by your
   own commands before the run, and you say so.)
1. THE ONE RUN OF THE ACCEPTED VERIFIER, exactly as its usage line writes it (the one stated exception to rule 1's
   absolute paths: the destination is given repository-relative, as the verifier documents):
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/verify_parity_start.txt && EVIDENCE=docs/m2_plateau_mask_arcs_slide_failure_evidence nice -n 19 sh scripts/verify_parity.sh > A/verify_parity_run.txt 2>&1; echo "exit $?" > A/verify_parity_exit.txt; date -u >> A/verify_parity_exit.txt`
   (with `A` written out as the absolute path), started with the BACKGROUND option; earlier runs took between three
   and four minutes. NO Bash command between the launch and the harness's completion notice. It runs ONCE: if it
   fails or stops, you do NOT rerun it and you do NOT clean up — STOP and hand back with the output.
2. After the notice: the exit status; the last line (`verify_parity: PASS` expected); the number of lines; every
   line containing `warning` or `error` (case-insensitive; expected none — report each one verbatim if any); the
   line(s) beginning `Independent kernel inventory:` with their line numbers, and the lines directly before and
   after each (this is "the independent inventory check in the successful run": say which command of the verifier
   prints it — `scripts/verify_parity.sh` line 372 runs `scripts/plateau_terminal_sliding/KernelReference.lean` —
   and where it stands relative to the terminal-sliding audit, the signatures and PASS).
3. The destination: a listing of `EV` (names, sizes, modes): exactly the fourteen names expected, nothing else.
   For each of the fourteen: `cmp` against the working-tree file `OLD/<name>` AND a comparison of its sha256 with
   the sha256 of the blob `efe781adb7b75779cb82aa434c9eac8e3acf7dcb:OLD/<name>` (through
   `git -C ... cat-file blob` piped to `shasum -a 256`, or a small `python3 -I` script of yours that starts only
   that git process). Report a table: name, bytes, sha256, identical to the working-tree file (yes/no), identical
   to the committed blob (yes/no). Then compare `A/verify_parity_run.txt` with `OLD/verify_parity_output.txt` line
   by line and report every differing line (none, or which).
4. What the run changed in the repository outside `EV`: unfiltered status (expected 21 entries: the 20 and `?? EV/`);
   `git -C ... diff --stat` (expected empty: the verifier regenerates six `scripts/*/TheoremStatements.lean` files
   and is expected to write the same bytes); `git -C ... diff --name-only efe781adb7b75779cb82aa434c9eac8e3acf7dcb -- scripts`
   (expected empty); the digests of the seven frozen files again.
5. THE FOCUSED DRIVER'S RUN OF RECORD, once, after step 4:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > A/focused_record_start.txt && EVIDENCE=docs/m2_plateau_mask_arcs_slide_failure_evidence/focused nice -n 19 sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh > A/focused_record_run.txt 2>&1; echo "exit $?" > A/focused_record_exit.txt; date -u >> A/focused_record_exit.txt`
   (the same stated exception for the destination and the script path: the usage form; `A` absolute). It runs ONCE:
   on failure STOP, no rerun, no cleanup.
6. After it: exit status, the complete output (it is short) verbatim; a listing of `EV/focused` (exactly five
   files); for each, bytes and sha256, and `cmp` against the same-named file of `A/dev_evidence_3`, your last
   development run (expected identical: say so per file, or report the difference); the listing of `EV` again
   (fourteen files and the directory `focused`).
7. State check, read-only: unfiltered status (21 entries); nothing staged; `git -C ... diff --stat` empty;
   `shasum -a 256 -c` of `B/tracked.sha256` with the repository as working directory (count OK lines; every line
   OK); `shasum -a 256 -c` of `B/untracked.sha256` likewise.

### STOP conditions
Rule 12. A frozen digest differs. The destination is not fresh in step 0. Either run fails (no rerun). An output of
the fourteen differs from the reviewed repair evidence (report it; change nothing). The status shows an entry that
this brief does not expect.

## Hand-back 3 (final message; concise, by item)
First line `PHASE 3 COMPLETE: both runs of record passed; fourteen outputs identical; nothing staged` or
`STOPPED: ...`. Then: step 0's three freshness results; the verifier run (start, end, exit, last line, lines,
warning/error lines); the independent inventory line with its place; the table of the fourteen; the comparison of
the run output with the earlier one; step 4; the focused run (start, end, exit, output verbatim); the five files and
their comparison with the development run; the state check; every failure, breach and harness display with its
clock reading — count your messages with more than one tool call, your commands with a relative repository path
(the two stated exceptions are named as such) and your commands with a second `cd` before you write a number;
whether your context was compacted; what you did NOT do.
