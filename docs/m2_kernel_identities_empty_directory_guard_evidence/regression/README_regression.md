# Regression controls: kernel identities and the empty-directory guard of `scripts/verify_parity.sh`

The short reproduction note of the controls of this milestone. Paths are relative to the evidence folder
`docs/m2_kernel_identities_empty_directory_guard_evidence/`, except those beginning `scripts/` or `docs/` (relative to
the repository). The scripts in `regression/` are the final forms; the logs of record in `regression/audit/` and
`regression/guard/` are their runs on the final versions of the two repaired files. `regression/first_version/`
holds the first forms of the same scripts and their runs on the first versions of the two files, which differ from
the final ones in comment lines only (`process/subagent/verifier_diff_v1_to_v2.txt`,
`process/subagent/kernelaudit_diff_v1_to_v2.txt`). The logs name the scratch folders in which the runs were made;
the files themselves are placed as listed below.

## The scripts
- `regression/kie_audit_r2.py` -- the kernel-identity controls, in an isolated copy of the repository (the tracked
  files under `TurmiteLean/` and `scripts/`, the root, Lake's files, `lean-toolchain`, the four `docs/*.txt` files of
  `scripts/verify_preserved_milestones.py`; the six closed Parity modules copied unseen; Lake's build folder cloned
  copy-on-write; no `.git`). Fixtures are Lean text inside the script and exist as `.lean` files only in the copy.
  Every state installs the verifier and the inventory script it needs explicitly (parent or repaired). Subcommands,
  one invocation each: `build`; `observe` (what the parent prints for every fixture; the components of every
  selected constant, by an inspection script that only inspects); `prodstage` (the production sources, the repaired
  inventory line; the transcript against the reference byte for byte; the by-hand line without the variable);
  `parent P-lf|P-ls|P-gen` (stage level: the parent inventory and the parent's final check block, extracted byte for
  byte); `parentfull P-lf|P-ls|P-gen` (one full run of the parent entry point); `stageall`;
  `full R-all|X-forbidden|X-axiom|X-missing` (one full run of the repaired entry point); `evidence` (labelled copies of
  the genuine fixture-run output through both final blocks); `codec`.
- `regression/kie_guard_r2.py` -- the destination guard on ONE disposable APFS disk image per invocation
  (`CS`: `hdiutil create -size 64m -fs "Case-sensitive APFS"`; `CI`: `-fs "APFS"`), attached at an empty folder with
  `-nobrowse` and detached at the end, also on failure. The whole replica (the script of the run and a `docs/` of
  stand-ins made by the script, never a copy of the real `docs/`) lives on the image; the `lean`/`lake` shims, their
  logs, an empty HOME and the mode-check entry live on the image outside `docs/`. Before every verifier run it looks
  up the mode-check entry with its letter case swapped (the independent mode check) and records the names in `docs/`.
  Groups: E-empty and E-digit (a genuinely empty `docs/`, then one holding only `20261128/`), the lifecycles from those
  states, preserved handling, E-populated (the previous milestone's 258 cases), E-fallback (SIMULATED: a `python3` shim
  first on PATH makes the capability unavailable in three ways) and a lettered control. Every case runs the parent
  (`06fc1f00`) and the repaired entry point, each from a freshly rebuilt replica (lifecycles: one replica per sequence).
- `regression/kie_guard_summary_r2.py` -- the per-mode tables of both modes.
- `regression/kie_records_concerned_r2.py` -- the records named by every X-evidence variant, decoded.
- `regression/compare_r1_r2.py` -- what differs between the first-version runs and the final ones (its output:
  `regression/compare_r1_r2_output.txt`).
- `regression/extract_hdiutil_log.py` -- copies the `hdiutil` blocks of a guard log into `hdiutil_log.txt`.

## How to rerun (from the repository root; every WORK and BASE new, outside the repository)
    git show 06fc1f00:scripts/verify_parity.sh > PARENT_SH
    git show 06fc1f00:scripts/plateau_terminal_sliding/KernelAudit.lean > PARENT_KA
    K="python3 -I docs/m2_kernel_identities_empty_directory_guard_evidence/regression/kie_audit_r2.py --workdir WORK \
       --repo . --parent-sh PARENT_SH --parent-ka PARENT_KA --repaired-sh scripts/verify_parity.sh \
       --repaired-ka scripts/plateau_terminal_sliding/KernelAudit.lean --tracked-hashes ''"
    $K build; $K prodstage; $K parent P-lf; $K parent P-ls; $K parent P-gen; $K stageall
    $K full R-all; $K full X-forbidden; $K full X-axiom; $K full X-missing        # one full run each
    $K parentfull P-lf; $K parentfull P-ls; $K parentfull P-gen                    # one full run each
    $K evidence; $K codec
    python3 -I .../regression/kie_records_concerned_r2.py WORK/derived/evidence_<UTC>_evidence
    python3 -I .../regression/kie_guard_r2.py CS r1 --base BASE --parent-sh PARENT_SH --repaired-sh scripts/verify_parity.sh --repo .
    python3 -I .../regression/kie_guard_r2.py CI r1 --base BASE --parent-sh PARENT_SH --repaired-sh scripts/verify_parity.sh --repo .
    python3 -I .../regression/kie_guard_summary_r2.py r1 BASE
Run one at a time; the K controls start Lean and Lake, always under `nice -n 19`, with the copy as working directory.

## What they need
- K: the repository with a current `.lake/build` (cloned copy-on-write, so WORK must lie on the same APFS volume as the
  repository); the pinned toolchain `leanprover/lean4:v4.34.1` installed for elan (the copy's `lake-manifest.json`
  lists no package, so nothing is fetched); `python3` (the runs used 3.13.12), `git` (read only), `cp`, `diff`, `sh`,
  `nice`.
- Guard: `python3`, `/bin/sh`, `git` (status only), macOS `hdiutil` and `diskutil` (no privileges were needed;
  `hdiutil` prints deprecation warnings, which are not errors); no Lean.

## How long (the runs of record, final versions; times from the logs and the launching commands' own files)
- K: `build` and `prodstage` together 19 s (00:09:38 to 00:09:57 UTC on 2026-11-29); the three `parent` invocations
  and `stageall` together 34 s; the full runs of the repaired entry point, as each log states the verifier's own
  time: R-all 207.6 s, X-forbidden 215.2 s, X-axiom 211.7 s, X-missing 201.6 s; the full runs of the parent entry
  point: P-lf 208.0 s, P-ls 211.6 s, P-gen 215.2 s; `evidence`, `codec` and the records concerned together 10 s
  (00:37:53 to 00:38:03).
- Guard: CS, 669 verifier runs in 48 s, the whole invocation 59 s (00:38:14 to 00:39:13; image created in 1.0 s,
  attached in 0.2 s, detached in 10.9 s); CI, 665 runs in 47 s, the invocation 47 s (00:39:22 to 00:40:09; created
  1.0 s, attached 0.2 s, detached 0.2 s).

## What they leave behind
- K: WORK/iso (the isolated copy with its cloned build folder and, inside `iso/docs/`, the evidence folder of every
  full run), WORK/iso_pristine, WORK/runs (every child process's output), WORK/logs, WORK/states, WORK/stage,
  WORK/derived (the labelled derived folders, each with `DERIVED_NOTE.txt`), WORK/blocks, WORK/codec. Placed here from
  them: `regression/audit/` (the logs, the state diffs, the extracted blocks as inert `.sh.txt`, `iso_sources.sha256`,
  the X-evidence rows, the decoded records concerned, the codec output, and the stream and transcript of the genuine
  fixture run as labelled `.txt` files in `audit/fixture_run/`); `regression/audit/full_runs/` holds, for each of the
  seven full runs, the start time, the invocation's whole output and its exit line as the launching command wrote
  them. NOT placed: the copy, the child-process outputs (the full runs' outputs hold the compiler output of every
  Parity module), the derived and damaged folders.
- Guard: BASE/guard_<cs|ci>_<rN>/image.dmg (64 MiB, detached), its empty mount folder, and `out/` (`guard_log.txt`,
  which also holds every `hdiutil` command with its exit status and complete output, `guard_results.json`,
  `diskutil_info.txt` (the file-system record), `script_used.py`); the replica is deleted at the end. Placed here from
  them: `regression/guard/cs/` and `regression/guard/ci/` (those four files and `hdiutil_log.txt`, the `hdiutil`
  blocks extracted from `guard_log.txt`) and `regression/guard/guard_summary.txt`.
- Nothing is written into the repository; every script compares `git status --porcelain` before and after.
