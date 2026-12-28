# Reproducing the study

This directory is a self-contained evidence supplement to the published [west returns](https://github.com/lcww1/turmite-lean/tree/8ee2b19378e7b21439b6668a0e0a8c8f6eeaa109/studies/west-returns) study. The earlier checkout supplies the starting board, forecasts, older site data and proof dependencies. Use a fresh writable scratch volume. No run writes into an older study.

## Quick checks

From this directory set PUB to a clean checkout of lcww1/turmite-lean at `8ee2b19378e7b21439b6668a0e0a8c8f6eeaa109`. The light audit also recognizes the subsequent index commit, with a check on the study files. Python 3 with the standard library, assertions enabled. Do not use -O.

```sh
export PUB=/absolute/path/to/pinned/turmite-lean
python3 -B src/verify.py "$PUB"
python3 -B src/check23.py "$PUB" --bracket
bash src/search.sh
```

The first command checks the manifest, prior cumulative counts, selected site states, the compact finite test, the five observed returns, the two schedules, the rare LRRLL blocks, the qualification, stage continuity, terminal totals, endpoint fingerprints and forecast. It does not repeat a trillion moves. The second isolates the scalar replay of the entire crossing block. To replay all three crossing groups continuously as a separate check, compile `src/bracket.cpp` with a C++20 compiler at -O3, run the executable from the study root and compare stdout with [continuous.txt](evidence/continuous.txt). The last command rebuilds the three C++20 searches in temporary storage and compares their output.

The compact event stream in [prefix.xz](evidence/prefix.xz) retains move number, site and heading up to retirement. [finite.py](src/finite.py) reconstructs old colours, owners, and transitions of the colour predicate. It additionally executes the first 10,000 moves from blank. Event coverage outside that short prefix depends on the original chronological scan. [chronology.csv](evidence/chronology.csv) uses a longer retention schedule than [finite.csv](evidence/finite.csv). Peak ratios match at every cut. The two scans use different code on related data, not different orbits.

## Lean 4.37.0

```sh
python3 -B src/rebuild.py "$PUB"
```

The default path obtains Josh Miller's published checkout, verifies the pin and SHA256 manifest and runs the upstream replay before building this dependency chain. To reuse a clean fully replayed Miller tree, add `--built /absolute/path/to/miller`. We used this second path. A successful run checks the local modules, MillerMirror, 42 study modules including 16 in this directory and the inherited and new axiom reports. See [kernel.txt](kernel.txt) and [axioms.txt](src/axioms.txt). The executable searches and finite measurement are outside the kernel. The two schedule witnesses use kernel reduction. To regenerate their data declarations run `python3 -B src/witness.py` in a scratch copy and compare Lift.lean.

## LLRRL chronology from scratch

A Linux x86-64 machine with C++20, OpenMP, gzip, GNU coreutils, awk and Python was used. Copy src into a fresh scratch directory, enter it and keep PUB exported. The replay takes substantial CPU time. Leave several GiB free. The production run overlapped the first two commands as segments completed.

```sh
bash src/regenerate.sh
bash src/counts.sh
bash src/prefix.sh
python3 -B src/accounts.py "$PUB" --write
python3 -B src/prefixes.py work/all.csv.gz --write
python3 -B src/compact.py work/all.csv.gz --write
python3 -B src/finite.py --write
python3 -B src/gaps.py --write
dd if=work/early.seeds of=evidence/llrrl-seed.bin bs=9232 skip=$((8271957642/16777216)) count=1
python3 -B src/lift.py "$PUB" --write
```

The first forward leg starts blank and matches the public 2^38 endpoint. A second forward leg from that endpoint and a reverse leg from the public one-trillion endpoint meet at 41 × 2^34 = 704,374,636,544. The two complete states agree byte for byte, including position, heading and all 96×96 colours. The [join](evidence/join.bin) SHA-256 is `0ffa5474d409969ba2489e227328f47d4e72efecc485d33b2c926f60d63afcb7`. A separate literal one-step replay checks all 59,605 block endpoints and accumulates per-site counts. The early pass replays through 2^35 with dense logging until rings retire, matches 2,049 saved states, and checks all events on rings 22 and beyond against the first pass. Subsequent records are retained at every read on those outer rings. Counts and the final support are independently reconciled. Compare decompressed data if compression libraries differ.

## LRRLL continuation on Apple Silicon

Use a fresh external workspace with src and Xcode command-line tools, the Metal toolchain, zstd and macOS. On the M5 use the installed turmite-job launcher for the commands, declare the scratch workspace and reserve space for a continuing checkpoint chain.

```sh
export BASE="$PUB/studies/west-returns"
bash src/run.sh
python3 -B src/record.py "$PUB"
python3 -B src/survival.py "$PUB" --write
python3 -B src/check23.py "$PUB"
python3 -B src/next24.py "$PUB"
```

The CPU advances the literal state from the published seed, recording starts for each block. Metal replays from each start independently, checks the complete next board and pose, and collects pre-turn face counts. The group reports, retained brackets and summaries are included. The live chain holds all block starts, compressed and checked before discarding the temporary uncompressed copies. Timing fields vary between machines. All times in this study are physical moves.

The endpoint fingerprint script uses scalar replay. Its optional --bridge argument takes a scratch copy of the existing private Golly validation bridge, with its src and writable rules directories, and uses the pinned 5.0 RuleLoader. Endpoint checks do not establish visited history or the accumulated count entering a saved block.
