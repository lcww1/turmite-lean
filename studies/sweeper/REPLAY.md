# Reproducing the sweeper result

Start at the repository root. Make a fresh copy for each replay because the scripts write derived data. Run the checks below from the directory **containing** `sweeper`.

```sh
scratch=$(mktemp -d)
cp -R studies/sweeper "$scratch/"
cd "$scratch"
```

The quick checks run offline. The first proof build uses [fetch_model.py](fetch_model.py) to fetch the 12 original Lean modules and `RecordJoins.lean` at [fixed revisions](ATTRIBUTION.md). It checks all 13 sources and the three Lean configuration files against [upstream.sha256](upstream.sha256) before compilation. For an offline build, set `SWEEPER_SOURCES` to the absolute path of a directory containing those 13 files. For example, use the `lean` directory of a previous verified build. Install the pinned toolchain before going offline.

## Quick checks

Use Python 3.11 or newer with assertions enabled. The scripts use the standard library. Allow about 1 GB of free RAM.

```sh
(cd sweeper && shasum -a 256 -c SHA256SUMS)
sh sweeper/verify.sh
python3 sweeper/code/explore.py
```

The quick check reads a saved physical trace. It does **not** repeat the 12.7 billion steps. It compares all prepared events, reconstructs live links, regenerates the literal words, finite reverse sweeps and earlier certificate tables and compares them byte for byte. Then it checks the physical formulas at every cut of 91 cycles. No rounding is used. A nonzero exit means a mismatch or a missing dependency.

## Full replay

Install Lean 4.35.0 and a C++17 compiler. Use a fresh copy for this command. It includes the quick checks and compiles the pinned model and proof extensions.

```sh
sh sweeper/verify.sh --full
```

Run just the proof with `(cd sweeper/lean && sh build.sh)`. The final summary modules are MainProof and LastCarry. The full command additionally regenerates the three shorter gap lists from the compiled scan and compares them byte for byte. The Lean build also invokes leanchecker on the additional compiled proof modules. It compares all exported windows and stage traces with the inputs. See [the recorded declarations](data/lean-replay.txt) and [comparison output](data/validation.txt). Older imported Lean files may produce deprecation warnings. There are no package dependencies beyond the Lean toolchain.

The C++ runs are serial. The first uses direction vectors and 128-cell tiles of absolute departure counts. It checks both candidate windows including all their constrained exterior cells. The second also logs the last writer of each nonzero cell. The third uses a numbered heading, a different tile size and a packed last-departure record. It starts on blank and logs the physical interval [12,676,236,633, 12,676,734,247). The last column is the previous physical departure at that position, or −1. The first 241,814 rows establish Prefix. The final 16 cycles after cycle 150 give full follow-up for the reported cut comparisons. Allow at least 3 GB of free RAM and 1 GB of scratch space.

## Distant prediction

The quick check regenerates the prediction for cycle 1,000 from the slots, compares its digest to the recorded prediction, and checks the saved physical visits. The extra C++ program in the full replay goes from blank and saves the interval of influence of that cycle. It retains one clock, two coordinates, a colour and the previous departure clock per read. The segment-tree checker measures all gaps, distances and counts before opening the file of predictions. An active interval contributes one count across the interval and five maxima for the four signed coordinate sums and the gap. All maxima are propagated to the leaves. This is a separate measurement from the heap-based replay of cycles 60–150.

## Optional independent dynamics check

The installed Golly 5.0 bridge ran the reduced half-plane seed with actual word LRLRRR. The state contains the head and all nonzero cells on the retained side, in atlas coordinates. Its full endpoint agreed with a Python implementation at 3,490, 10,738 and 63,610 additional steps. The [records](data/golly.txt) give elapsed moves, x, y, heading, head flag, nonzero cells and SHA-256 of canonical state JSON. No history or memory ages are inferred from Golly. These optional commands assume the local bridge with its existing runtime and a fresh output location.

```sh
bridge="/path/to/Turmite Golly/src/bridge.py"
mkdir -p check
python3 sweeper/code/golly_seed.py >check/seed.json
for t in 3490 10738 63610
do
  python3 "$bridge" run LRLRRR "$t" --seed check/seed.json --output "$PWD/check/end-$t"
  python3 sweeper/code/golly_seed.py "check/end-$t/state.json"
done
```

## Origin of the sources

T.S. McNamara wrote the [original Lean model and cycle proofs](https://github.com/timClicks/turmite-autoresearch/tree/9f933d66bcbdf405a81095a7c95a655773cf95b4/experiments/archive/2026-10-rlrlll-macro-transition/lean) and [RecordJoins](https://github.com/timClicks/turmite-autoresearch/blob/7ee107391a15b6ab7bdd7b28ebbfd3288c4457c0/experiments/active/2026-12-record-speed/scripts/RecordJoins.lean). The original modules are the 12 roots named in lakefile.toml. The local [earlier exclusion](https://github.com/lcww1/turmite-lean/blob/d14ae5c7567d08bc5ef3bb40e6aa8a251edbf67f/studies/short-exclusions/sweeper/Exclusion.lean) and [field evidence](https://github.com/lcww1/turmite-field-atlas/tree/8b3bad8f5ebdf4bbe2e66519284086d2a0e702f8/data/short-sweep/exclusions) supply the blank entrance convention.

The transfer and quantitative checks here are in namespace Sweeper.Memory. See [source credits](ATTRIBUTION.md) for the division of work.
