# OP-02 · Length-39 benchmark and length-54 preparation

**Length 54 is open.** The last verified reduction [After39](../single-right-39/After39.lean) leaves 558 lengths overall, including 18 below 65. This directory supplies a benchmark and a proposed calculation. It changes no theorem or classification. Nothing starts a production job automatically.

| From a blank grid | Verified reference | Proposed next case |
|---|---:|---:|
| Word | L repeated 37 times, then RL | L repeated 52 times, then RL |
| Move at entry | 6,222,103,544 | 9,352,001,986 |
| Position and heading | (436, −672) north | (−657, 679) south |
| Period and displacement | 2,132 and (2, −2) | 2,972 and (−2, 2) |
| Completed right turns | 158,641,408 | 172,190,464 |
| Parts / total case modules | 162 / 186 | 176 / 201 |

The [54 parameters](case54.csv) agree with the [ledger](../../TurmiteLean/Highways/SingleRight/Ledger.lean). The literal walk and the compressed generator agree at entry. A proposed grid or a checked last part alone says nothing about reachability from blank. The new chain must start at the empty state and prove every link, the strip condition, the translation and minimality.

## Check the inputs

Use a clean copy of this revision, Python 3.10 or newer, a C++17 compiler and [Lean 4.34.1](../../lean-toolchain) with Lake and leanchecker. No external Python packages are needed. Run from the repository root. For production use x86-64 Linux with cgroup v2 memory accounting, a dedicated scope with swap disabled, a local filesystem and a soft file limit of at least 32,768. Reserve RAM for other services. Other systems can check sources. The macOS fallback limits execution to one worker and lacks Linux memory telemetry.

```sh
K=studies/op02-campaign
python3 -B "$K/run.py" check
OP02_TEST_LEAN=1 python3 -B "$K/test_campaign.py" -v
```

[Input hashes](sources.sha256) cover the shared library sources, the earlier studies, generators and toolchain files. [Kit hashes](SHA256SUMS) pin this directory. The check rebuilds both source registers in memory with the [same generator](../single-right-seven/generate.py), checks group coverage and verifies the proposed list change. It does no proof work. Use a fresh absolute working directory outside the checkout. The following shell examples use `WORK` set to that path.

```sh
op02() { command python3 -Bu "$K/run.py" "$1" --work "${WORK:?}" "${@:2}"; }
op02 probe
op02 prepare
```

Use Bash for the helper. Verify the destination volume before writing. All commands that write to the workspace enforce at least 16 GiB of disk reserve at resource checks. Set `--reserve-gib` for a larger fixed allowance or export `OP02_RESERVE_PERCENT` for a percentage of total capacity. The largest of the three values applies. The probe reports the effective reserve in bytes. Check the probe against the actual machine. Preparation builds the common Lean imports once, compares both physical tapes and verifies all 161 + 175 proposed grid digests. It uses a fresh tree. A result directory becomes current only after success.

## Measure length 39

Run each command separately. Inspect system load, temperatures, clocks, memory, swap and scratch space before increasing concurrency. A worker uses one Lean thread and pairs compilation with `leanchecker --verbose` for the exact target. Each row below has four full parts (0, 53, 107, 160) of 983,040 right turns apiece. Parts run in waves. Timings include construction, replay and per-part checks. Setup, final validation, transfer and joint imports are separate.

```sh
op02 bench --workers 1 --samples 4 --block 8192
op02 bench --workers 1 --samples 4 --block 32768
op02 bench --workers 2 --samples 4 --block 8192
op02 bench --workers 4 --samples 4 --block 8192
op02 report
```

Compare wall seconds per million completed right turns at fixed sample count and block. The alternate inner block is an experiment in a separate directory. Production keeps 8,192. Optional larger comparisons use 8, 16 or 32 evenly spaced full parts. Repeat both serial runs and each power of two through the selected worker count at that same sample count. Physical cores, quotas and memory bound concurrency. Each report includes CPU time, peak single-process RSS, object bytes and sampled headroom. In a dedicated Linux scope, inspect cgroup peak memory (includes cache), writes and swap. Missing sensors or I/O counters yield null. Check external monitoring before deciding. For a parts-only estimate multiply the selected seconds per million by 172.190464. Budget separately for 22 groups, three closing modules, validation and the classification import.

## Restore and qualify the historical library

A benchmark needs no archive. Production requires the original 3,807 objects, 191,588,932,328 bytes (178.43 GiB), **distributed separately**. [parents.csv](parents.csv) covers 3,621 objects checked against [earlier evidence](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/single/evidence) and the [seven-case register](../single-right-seven/). The other 186 come from the [39 register](../single-right-39/objects.csv). Rebuilding from source is a separate reproducibility exercise. Object bytes can vary across builds. Stop on differences and investigate the source, serialization and toolchain before adopting any new register.

Use `transfer.py missing --work "$WORK"` to get pending batch numbers and source labels. For each batch set `OBJECTS` to the appropriate original library root containing `TurmiteLean` (`case` for 39, `prior` for the earlier objects). Start with batch 0. On a trusted GNU tar host with both paths accessible, the transfer for one batch is

```sh
set -o pipefail
BATCH=0
python3 -B "$K/transfer.py" list --batch "$BATCH" |
  tar -chf - -C "$OBJECTS" -T - |
  python3 -B "$K/transfer.py" receive --batch "$BATCH" --work "$WORK"
python3 -B "$K/transfer.py" missing --work "$WORK"
```

Stream uncompressed tar in manifest order. The receiver only installs registered regular files after checking sizes and SHA-256. Re-run the pending list after interruptions. Keep suspect files isolated. Allow at least 40 GiB above the library requirement and filesystem reserve, more for broad comparisons or retries. Keep independent archive capacity.

```sh
op02 qualify
op02 trial54
op02 report
```

Qualification hashes all 3,807 originals, replays Grouping, two 39 parts and one group directly from regular files, checks the standalone case, rebuilds and replays AfterSeven and After39 and compares their axiom reports. This samples historical replay. The original archive hashes anchor the rest. The 54 trial measures parts 0, 88 and 174 serially against the same historical shared imports as the eventual joint reduction. Trial objects never enter the production chain.

## Deliberate dispatch and recovery

Stop here for the operator decision. Choose the smallest worker count near maximum sustained throughput with stable cooling and spare RAM and disk. Review the trial and all required rungs. `approve54` records a decision and starts no proof. Each command below requires explicit selection with actual values.

```sh
op02 approve54 --workers "$N" --samples "$S" --note "$REVIEW"
op02 start54 --workers "$N" --samples "$S"
```

The receipt binds the kit, machine, toolchain, qualification, trial results, worker and sample counts. It records a local decision and provides no authentication. The checks require the 1/2/4 baseline, higher selected rungs, serial block comparison, matching 8,192 digests, at most 6 GiB per measured process, zero sampled scope swap and at least 4 GiB sampled headroom. Check remaining resources before every run. Guards act before each wave. Use an external memory limit and monitor thermals throughout.

`resume54` takes the same flags as `start54`. Use it after an interruption once all prior workers have exited. Each completed part needs a matching source, object, build and replay logs, exact checker target and axiom report. Incomplete work without a receipt is rebuilt. Preserve failed `.running-` directories for diagnosis. If a sealed receipt is corrupt, restore a verified copy or quarantine the whole affected run and restart it. Never edit the receipt to bypass a check. Retain the preparation, qualification and measurement directories through completion. Keep the workspace at its original path because live import links are absolute.

After all [201 modules](modules54.csv) pass, the runner checks five statements and writes `case54/complete.json`. Only then may `op02 join54` recheck the receipts and library, rebuild all three reductions and check the exact joint statement and 18 axiom reports. The candidate removes 54 by value from both existing lists. Keep the evidence, independently review the actual proofs, test restores and reconcile the classification before any publication. No command here publishes results.
