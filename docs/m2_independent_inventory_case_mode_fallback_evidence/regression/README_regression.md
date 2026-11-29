# Reproducible controls of the milestone `m2_independent_inventory_case_mode_fallback`

This folder is `docs/m2_independent_inventory_case_mode_fallback_evidence/regression/` (below: `regression/`). It holds
the scripts that ran the controls of this milestone, the logs and results of their runs of record, and this note. Every
path below is relative to the repository root, unless it is marked as a working folder that you choose yourself.

## What is being controlled

The milestone changes two files:
- `scripts/verify_parity.sh` (the verifier);
- `scripts/plateau_terminal_sliding/KernelReference.lean` (new: the independent reference inventory, called "the
  driver").

`scripts/plateau_terminal_sliding/KernelAudit.lean` (the producer) is not changed. "The parent" means the two files as
committed at `ccf81af043c113bb6f9881f75bd38122aead6e2c`. "v1" and "v2" are the first and second versions of the repair.
v2 is the final one: it is the version placed in the repository and run once as the production run
(`verify_parity_output.txt` of this evidence folder).

There are two groups of controls.

**R: the independent inventory.** These are run by `regression/iif_audit_r2.py`. They run in an ISOLATED COPY of the
repository and never write into the repository itself. The copy holds:
- the tracked files under `TurmiteLean/` and `scripts/`, with the six closed Parity modules copied unseen;
- eight named extra files;
- a copy-on-write clone of `.lake/build`;
- no `.git`.

**F: the destination guard.** These are run by `regression/iif_guard_r2.py`. They run on ONE disposable APFS disk
image per case mode: `-fs "Case-sensitive APFS"` for CS and `-fs "APFS"` for CI. Each case runs in a replica of
stand-ins that is rebuilt from scratch for that case. Lean and Lake are replaced by shims there: `lake build` exits 97,
so no toolchain ever starts.

## Which controls exercise what

### The ENTRY POINT

A full run of `scripts/verify_parity.sh` exercises the entry point. These controls do so, all through
`iif_audit_r2.py full ...` or `iif_audit_r2.py parentfull ...`:
- `full R-all`: the good fixture; PASS, with the driver's line showing the fixture count 112.
- `full X-forbidden`: rejected by V3.
- `full X-axiom`: the producer aborts on an unproved project declaration.
- `full X-missing`: rejected by V4.
- `full X-producer`: a LABELLED FAULTY producer leaves one non-required record out of both files; rejected at the
  driver (V7).
- `full X-producer-b`: a second LABELLED FAULTY producer writes one byte of an identity wrongly, M1's change; rejected
  at the driver (V7).
- `parentfull X-producer` and `parentfull X-producer-b`: the PARENT entry point on the same two states. It prints
  PASS, which is the defect being repaired.

### The production comparison DIRECTLY

These run the driver as the verifier's own line runs it, with the copy's kernel environment fixed, on labelled
copies of genuine evidence:
- `prodstage`: the producer's pair is byte-identical to the previous milestone's, and the driver prints 96.
- `stageall`: the fixture pair; the driver prints 112.
- `mutants prod`: M1-M4, M7 and E1-E16.
- `mutants fixture`: M5a-c, M6 and the genuine fixture pair.
- `mutants axiom`: the driver's own stop.
- `faultystage X-producer` and `faultystage X-producer-b`: the faulty producers' pairs, also run through the parent's
  final block.
- `evidence`: the previous milestone's 42 damaged copies, through the final block and the driver.

### The destination guard

Every guard case runs the actual guard entry point, `sh scripts/verify_parity.sh`, in a replica.

### SIMULATED results

- the group `E-fallback (SIMULATED)`;
- the group `F-faults (SIMULATED)`, scenarios S0-S7, S3b, N6 and N7.

In these, a `python3` shim placed first on PATH does one of two things:
- it makes the native case-sensitivity query unavailable (`os.pathconf` raises; for N6 and N7 it is left in place);
- it injects an `os.lstat` or `os.listdir` fault.

The guard program itself is unchanged. Every result row and every log line of these groups says SIMULATED. Everything
else ran on the real file systems of the two images.

## The scripts (final form)

| file | runs | time (the runs of record on this machine, with a current `.lake/build`) |
|---|---|---|
| `regression/iif_audit_r2.py build` | builds the isolated copy once; `lake env lean --version`; `lean --print-prefix`; the parent's stage build line | about 1 s, plus the copy |
| `... prodstage` / `... stageall` | the stage build, the producer's line, the driver line (and, for stageall, an inspection script) | about 17 s each |
| `... mutants prod` / `fixture` / `axiom` | the labelled copies through the parent's final block, the final block and the driver line | about 2 min / 31 s / 12 s |
| `... faultystage [X-producer\|X-producer-b]` | a faulty producer's state at stage level | about 11 s each |
| `... full LABEL` / `... parentfull LABEL` | ONE full verifier run in the copy | about 3.5 min each (eight: 29 min) |
| `... evidence` | the 42 labelled copies (rebuilt from this run's R-all, X-forbidden and prodstage outputs) | about 4 min |
| `regression/iif_guard_r2.py CS\|CI rN` | every guard case, parent and final version, on a NEW disk image | about 70-80 s per mode |
| `regression/iif_guard_summary_r2.py rN TAG` | the summary of both modes (`guard_summary_TAG.txt`) | seconds |
| `regression/iif_records_concerned_r2.py W OUT` | the records concerned by each labelled copy, by its own decoder | seconds |
| `regression/iif_r_summary_r2.py W OUT` | one table of the R controls | seconds |
| `regression/compare_r1_r2.py` | the guard results of the first version against the final one, case by case | seconds |
| `regression/compare_r_w2_w3.py` | the driver outputs of the first version's runs against the final version's | seconds |

## What a rerun needs

- macOS, with `hdiutil` and `diskutil` (for the guard only), `git` (used read-only), `cmp`, `diff`, `sh`, and a
  `python3` (3.13 here) run with `-I`.
- The pinned toolchain `leanprover/lean4:v4.34.1` on PATH (through elan), and a CURRENT `.lake/build` of the
  repository: the isolated copy clones it copy-on-write and must not need to fetch anything (`build` checks that
  `lake-manifest.json` lists no package).
- The parent's two files as committed at `ccf81af0`, for example:
  - `git -C <repo> show ccf81af043c113bb6f9881f75bd38122aead6e2c:scripts/verify_parity.sh > <dir>/verify_parity_ccf81af0.sh`
  - `git -C <repo> show ccf81af043c113bb6f9881f75bd38122aead6e2c:scripts/plateau_terminal_sliding/KernelAudit.lean > <dir>/KernelAudit_ccf81af0.lean`
  The scripts check their sha256: `11a31169...c658c` and `01647aad...5a7`.

## How to rerun

The scripts' DEFAULT paths are those of the working layout in which they ran, a scratch folder outside the
repository. A rerun names every input explicitly. `<W>` is a new working folder OUTSIDE the repository (the script
refuses one inside it); `<repo>` is the repository root.

R:

```
python3 -I <repo>/docs/m2_independent_inventory_case_mode_fallback_evidence/regression/iif_audit_r2.py \
    --workdir <W> --repo <repo> \
    --parent-sh <dir>/verify_parity_ccf81af0.sh --parent-ka <dir>/KernelAudit_ccf81af0.lean \
    --repaired-sh <repo>/scripts/verify_parity.sh \
    --driver <repo>/scripts/plateau_terminal_sliding/KernelReference.lean \
    --label v2 --tracked-hashes '' SUBCOMMAND [ARG]
```

- Run the subcommands in this order, one at a time. Each writes one log `<W>/logs/<UTC>_<subcommand>.txt` and a byte
  copy of the script as run.
  1. `build`, `prodstage`, `stageall`;
  2. `mutants prod`, `mutants fixture`, `mutants axiom`;
  3. `faultystage X-producer`, `faultystage X-producer-b`;
  4. `full R-all`, `full X-forbidden`, `full X-axiom`, `full X-missing`, `full X-producer`, `parentfull X-producer`,
     `full X-producer-b`, `parentfull X-producer-b`;
  5. `evidence`, which needs the R-all and X-forbidden full runs and prodstage.
- In zsh, write every invocation out: the subcommand and its argument are two words.
- `--tracked-hashes ''` skips the comparison of the copied files with a list of tracked hashes. With a list
  (`sha256  path` per line) the build checks every copied file against it.

F:

```
python3 -I <repo>/docs/m2_independent_inventory_case_mode_fallback_evidence/regression/iif_guard_r2.py CS r9 \
    --base <W> --parent-sh <dir>/verify_parity_ccf81af0.sh --repaired-sh <repo>/scripts/verify_parity.sh --repo <repo>
```

- Run it the same way with `CI`, then `iif_guard_summary_r2.py r9 r9 <W>`.
- The run label (`r9` here) must be new: the script refuses an existing `guard_<mode>_<rN>` folder.

## What a rerun leaves behind

Everything stays beneath `<W>`.

R:
- `<W>/iso/`, the isolated copy, with the evidence folders of the full runs inside it (`<W>/iso/docs/iif_*_evidence`);
- `<W>/iso_pristine/`;
- `<W>/runs/` (the standard output and error of every child process);
- `<W>/logs/`, `<W>/states/`, `<W>/stage/` and `<W>/blocks/`;
- `<W>/derived/`, which holds the labelled derived copies, each with a `DERIVED_NOTE.txt`.

F:
- `<W>/guard_<cs|ci>_<rN>/image.dmg`, a 64 MiB image, detached at the end, also on failure;
- `mnt/`, empty after the detach;
- `out/` (`guard_log.txt`, which records every `hdiutil` call; `guard_results.json`; `diskutil_info.txt`; and
  `script_used.py`).

Nothing is written into the repository, and none of these working folders is placed in the evidence. Per the
commission, the mutations are kept in disposable copies.

## The runs of record (the final version, v2), as placed

R, under `regression/audit/`:
- `logs/`: the 17 logs of `iif_audit_r2.py`. Each names the sha256 of the script as run; all are `bc6c856f...`.
- `console/`: the console captures of the five chains. `rec_w3_mutants_faulty.txt` is the first attempt of the mutants
  chain, which did nothing: each invocation stopped at the usage check, because the subcommand and its argument were
  passed as one zsh word. `rec_w3_mutants_faulty_2.txt` is the run of record.
- `results/`: the results of the mutants batches and of `evidence` (`results.json` of each).
- `driver_runs/`: the standard output of every driver run, the full V7 diagnostic of every rejection included.
- `full_runs/`: the standard output and error of the eight full runs.
- `states/`: every state of the isolated copy, as a diff against its pristine files. The two labelled faulty producers
  are text inside `iif_audit_r2.py` (`FAULTY_NEW`, `FAULTY_B_NEW`).
- `fixture_run/`: the R-all run's stream and transcript, as labelled `.txt` files.
- Four further files:
  - `r_controls_summary_v2.txt`: one table of all R controls;
  - `records_concerned_v2.txt`: each labelled copy's records, decoded;
  - `compare_r_w2_w3.txt` and `compare_r_w2_w3_note.txt`: the first version's driver outputs against the final
    version's.

F, under `regression/guard/`:
- `cs/` and `ci/`: `guard_log.txt` (it records every `hdiutil` call), `guard_results.json` and `diskutil_info.txt`
  (the file-system record).
- `guard_summary_r2.txt`. It holds the F-faults table by refusal class and the full text of the final version's
  refusals in S1, S6, S7, N6 and N7.
- `compare_r1_r2.txt`: the first version's guard results against the final version's.

## The first version (v1), as placed

`regression/first_version/` holds the runs of Phase 1 on v1:
- the control scripts as they ran then;
- `audit/logs/`, `audit/results/` and `audit/console/`;
- `r_controls_summary_v1.txt`, `records_concerned_v1.txt` and `driver_first_lines_v1.txt`;
- the guard's `cs/` and `ci/` records and `guard_summary_v1.txt`.

The R-all run of Phase 1 met 14 of 15 expectations. The one not met was the control's own expectation of the scan
count, which was wrong. It was re-evaluated on the recorded output by `iif_rall_recheck.py`
(`audit/console/rec_w2_rall_recheck.txt`) and corrected in the final script.
