# Reproduction guide

Use the literal words exactly as written. Start with a clean checkout of [turmite-lean at 396e1322c8](https://github.com/lcww1/turmite-lean/tree/396e1322c87e13c38cc2fb4b1e0bc19c77a313e3). The study sits alongside that checkout. The scripts assume Python 3.11 or later, assertions enabled, little-endian 64-bit hosts and a fresh working directory for regeneration. Do not overwrite the archived evidence.

## Quick checks

From the extracted Study directory, set PUB to the absolute path of the pinned checkout.

```sh
sha256sum -c SHA256SUMS
python3 -B src/verify.py "$PUB"
python3 -B src/check24.py "$PUB" --bracket
python3 -B src/witness.py
```

The first Python command verifies the manifest, small cases, assignments, physical turn pairs, compact-event overlaps, later colour bound, layer crossing, record comparisons and endpoint fingerprints. It does not execute either long walk, launch Metal, rerun Golly or recheck Lean. [Audit output](audit.txt) excludes the manifest status line. The independent interval-density check runs from the opposite endpoint to the generator.

## Lean

Use the Lean toolchain named in src/lean-toolchain. The clean replay uses the pinned checkout above and the inherited Miller build driver. Allow ample memory and scratch space. The first run may fetch the dependencies. To reuse an already validated Miller tree, append `--built /absolute/path/to/miller`. The recorded run used that option.

```sh
ulimit -s 65536
LEAN_NUM_THREADS=2 python3 -B src/rebuild.py "$PUB"
```

The script compares 50 inherited and 67 new axiom reports and invokes leanchecker on the 42 inherited and 13 new study modules, in batches. The upstream and reflection checks are additional. See [kernel log](kernel.txt), [Lean declarations](src/TripAudit.lean) and [reported dependencies](src/axioms.txt).

## Physical LLRRL and the prospective check

Copy src into an empty Linux working directory. Export PUB as above. GNU C++20, OpenMP, Python, gzip and the GNU shell utilities are required. Use `bash src/regenerate.sh` there. It runs the pinned study’s three aligned segments and compares both joins. The first segment begins blank, the second begins at the previously verified 2^38 checkpoint, and the last segment is generated in reverse from the published trillion-move state. The counter replays all three in forward time and compares every block endpoint. A second pass through blocks containing early reads saves the ledger. The fit was made at one trillion moves. The additional 500 billion moves begin at the verified trillion-move state and use a new forward chain. [Before-run specification](evidence/holdout.txt)

* `firstfour.csv.gz` has headerless variable-length rows. The fields are move, x, y, heading, old colour, ring r, followed by r switch counts Y on rings 1 through r **including** this move. For k < r the switch count is odd, and trip = (Y+1)/2. Headings 0,1,2,3 mean N,E,S,W. The extension files in evidence/test include the earlier ledger and preserve the earlier assignments.
* `leaders.csv.gz` gives the unique first site per owner to make a third read, the three dates and trip numbers, the strict assignment, and a secondary contact-only assignment and lower-bound witness. The same face can have one row on each of several rings. The capacity figures count such rows, not distinct lattice faces. `limits.csv` gives per-ring congestion. `firstLastGap` is c−a. Columns for delayed starts and double payments count missing slots.
* `pairs.csv.gz` gives the actual outward and inward switches 2h−1 and 2h for each selected trip h. For rings below 22 the targeted counter resumes at a seed before the first read and follows the walk without skipping while any request remains outstanding. For higher rings the earlier full exterior log and its continuation give all switches. The compact public trace retires inner rings and cannot by itself recover every date. The audit counts exactly what it retains.
* `schedule.csv.gz` and `capacities.csv` refer to the separate **site** tests. Zero denotes a spare. The two direct assignments use actual first-four trips or actual third/fourth trips only. Witness columns exhibit a set of sites with too few eligible trips at the next lower capacity. Schedules use distinct slots on a trip. The independent checker tests capacities and lower bounds without rerunning the matching search.
* The prospective colour check uses the same visible-face definition and k=d+1 as in the [pinned study](https://github.com/lcww1/turmite-lean/tree/396e1322c87e13c38cc2fb4b1e0bc19c77a313e3/studies/return-costs). The first 30 rings are covered by comparing total possible exterior owners at the end against the switch count at the beginning. Remaining rings use all updates to the numerator and denominator. Blank peak fields in [flags.csv](evidence/test/flags.csv) mark the size argument.

For the held-out GPU check, copy work/test.seeds and work/test.end to a Mac with Metal. Compile and run in the scratch directory.

```sh
clang++ -std=c++20 -O3 -fobjc-arc -framework Foundation -framework Metal src/confirm.mm -o work/confirm
work/confirm "$PUB/studies/layer-visits/llrrl/end.bin" work/test.seeds work/test.end >evidence/test/metal.txt
python3 -B src/gpu_check.py "$PUB"
```

This checks the initial state, all 29,803 subsequent states, every ring’s switch count and all reads on rings 22 or higher. Each state is four 32-bit integers x,y,heading,zero followed by 96² row-major bytes, origin at index (48,48).

## LRRLL extension

Use separate scratch directories on the CPU and Metal hosts. Allocate space for the compressed starts plus a temporary uncompressed group. A full rerun takes hours. Use the source files from this pack and initialise BASE on each host to `$PUB/studies/return-costs`.

1. On Linux, export BASE, create work and run `bash src/cpu.sh` with clang++, zstd and Python installed. The output is a chain of 699 groups, normally 4,096 blocks of 2^20 moves each. The last block is shorter. Each seed uses the same format with a 128² board and origin (64,64). CPU starts are private scratch files. They can be regenerated from the public 3T state.
2. On macOS, create run, work and evidence. Copy run/stages, run/c0.bin and run/report0.bin from the CPU host. Export BASE and set UPSTREAM to the CPU host’s scp path to run. Run `bash src/metal.sh` with macmon and zstd installed. This reads the compressed starts as they become available. Every block is checked against the next state. The counter aggregates exact pre-turn layer visits and retains full start/end snapshots of special blocks.
3. Copy run/stages to evidence/stages. For the independent continuous check use the four numbered c*.bin and terminal*.csv pairs in evidence/stage. Compile `g++ -O3 -std=c++20 src/bracket.cpp -o work/bracket` and run `work/bracket` in the study directory. It checks all cell colours, positions, headings, layer histories and both ends of the threshold block. The entering totals come from the verified chain. Timing fields in regenerated reports will differ.

For Golly RuleLoader 5.0, use an isolated copy of the validated Turmite Golly bridge with src/bridge.py, src/generate_rule.py, src/rule_tree.py and a writable rules/ directory. Run `python3 -B src/golly_checks.py --bridge /absolute/scratch/path`. The bridge is an optional external dependency. Without it the script computes the physical reference fingerprints. Golly checks endpoint poses and nonzero colours. It does not establish visited history.

## Credits

Josh Miller’s [RRRLL framework](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660) supplies the machinery underlying the shifted-phase work. [Licence](src/MILLER-LICENSE) · [Notice](src/MILLER-NOTICE). Tim McNamara’s [parallel-crossing analysis](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/CONTINUITY.md) and [driven examples](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/DRIVEN_EXCESS.md) motivated the return problem. Liam Welsh (lcww1) supplied the physical validation, reflection, previous studies and this work, prepared with OpenAI Codex. [Licence](src/TURMITELEAN-LICENSE)
