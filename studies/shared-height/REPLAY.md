# Reproduction and limits

This folder contains the new source and compact evidence. It does not require a new trillion-move simulation to inspect the results. Use a little-endian host, Python 3.11 or later and enabled assertions. For GNU checksum tools, verify the extracted directory with `sha256sum --quiet -c SHA256SUMS`. On macOS use `shasum -a 256 -c SHA256SUMS`.

## Short checks

```sh
python3 -B src/six.py
python3 -B src/view.py
python3 -B src/golly.py
python3 -B src/golly.py --layer
python3 -B src/golly.py --west
python3 -B src/approach.py
python3 -B src/direct.py
```

The three Golly-related commands recompute expected endpoint fingerprints in Python. The independent Golly 5.0 output is in [earlyGolly.txt](evidence/earlyGolly.txt), [westGolly.txt](evidence/westGolly.txt) and [layerGolly.txt](evidence/layerGolly.txt). They cover head and nonzero cells. Golly does not supply the historical counters. To run the Golly comparisons again requires the separate local bridge described in `src/golly.py`.

For table checks and the formal replay, prepare the pinned public predecessor outside this directory.

```sh
git clone https://github.com/lcww1/turmite-lean.git ../public
git -C ../public checkout --detach 0e7e54be7e522eab6f4281a2ee1067f14f071d10
bash src/verify.sh ../public
```

The script rederives the LLRRL tables, checks the LRRLL crossing, block schedule and stored summaries and compares both GPU logs. It does not redo all physical moves. A quick comparison of the 16 individual states is available in [SIX.html](SIX.html).

For independent single-step CPU checks using only this directory, the first replay below runs **from blank**, including the later LLRRL near miss. The second runs across the LRRLL crossing from the earlier state at 20,950,711,844,864. Neither resets to an interior checkpoint.

```sh
c++ -O3 -std=c++20 src/direct.cpp -o direct
./direct > blank.txt
cmp blank.txt evidence/twelve/direct.txt
c++ -O3 -std=c++20 src/bracket.cpp -o bracket
./bracket 2084 20956389883904 > continuous.txt
cmp continuous.txt evidence/continuous.txt
```

## Lean replay

The LLRRL theorems and the separate conditional LRRLL column theorems use Lean 4.37.0. The public studies retrieve the pinned upstream code. A complete replay needs substantial time and temporary disk space. Choose an appropriate scratch volume for `TMPDIR`. Run one of the following options.

```sh
python3 -B src/rebuild.py ../public
python3 -B src/rebuild.py ../public --long
python3 -B src/rebuild.py ../public --horizon
```

The default checks the early proof through 142,867. The second adds the extension through 2,561,920, the shared-height and rescue lemmas, and the two west-column proofs. The last includes both plus the full 12,405,772-move proof. `--built /absolute/path` can reuse a previously verified Miller checkout.

The actual verification used previously checked parent modules, Lake builds for the initial chains, direct Lean compilation for the additional modules and separate `leanchecker` kernel replay for all 2,054 new modules including reports. We did not rebuild the public predecessor from scratch again. The portable driver uses the same sources in dependency order. We verified stage outputs and fresh source regeneration separately. The complete serial distribution command was not timed or repeated end to end.

| Stage | New modules, including audit | Named declarations audited | Source |
|---|---:|---:|---|
| Early | 75 | 149 | [Order](src/order) · [Axioms](src/axioms.txt) |
| Through 2,561,920 and general lemmas | 810 | 70 | [Chain](advanced/src/chain) · [Axioms](advanced/src/axioms.txt) |
| Radius-53 column, included with --long | 3 | 14 | [Second pass](west/src/SecondPass.lean) · [Two exits](west/src/TwoWays.lean) · [Axioms](west/src/axioms.txt) |
| Through 12,405,772 | 1,166 | 75 | [Order](horizon/src/order) · [Axioms](horizon/src/axioms.txt) |

All 308 named results use at most the standard Lean axioms of propositional extensionality, classical choice and quotient soundness. No simulation data enter the proof as trusted facts. Candidate checkpoints and covering intervals are checked in Lean. The 1,122 independently checked [pieces](horizon/src/pieces.csv) have hypotheses about their initial books. The [joining modules](horizon/src/cords) discharge these hypotheses by exact equality starting from the previous proved prefix. The final [joint theorem](horizon/src/Future.lean) has explicit remaining assumptions for the infinite claims.

To regenerate candidate sources in a scratch copy, follow the short-stage generator order in [SIX.md](SIX.md), then use `python3 -B advanced/src/generate.py`, `python3 -B horizon/src/generate.py` and `python3 -B horizon/src/assemble.py`. The handwritten modules and audit lists are included.

## Physical extensions

The blank starts and earlier records are documented by the [previous study](https://github.com/lcww1/turmite-lean/blob/0e7e54be7e522eab6f4281a2ee1067f14f071d10/studies/home-trips/REPRODUCE.md). The new LLRRL walk continues its 6-trillion endpoint. The LRRLL walk continues its 12-trillion endpoint. [Frozen predictions and input hashes](evidence/freeze.txt). The hardware checks compare physical blocks against their supplied successor states. Both GPU implementations receive CPU-derived starts, so the label “independent” applies to block dynamics and checking, not to generation of the starting checkpoints.

### Regenerating the long runs

Use fresh empty work directories and copy the supplied `src` directory into each. Set `PUBLIC` to the absolute path of the clean pinned repository. Use a Linux machine with C++20, Clang, GNU tools, Python, zstd, Vulkan headers and libraries, glslangValidator and nvtop. Keep the expected storage and computation time in mind. These are instructions to generate new outputs, **not** a step in the compact checks.

For LLRRL the sequential job writes 88 groups. The independent CPU counter checks raw blocks, reconstructs early reads and sparse maximum heights and feeds the Vulkan checks. Run the following in one fresh directory.

```sh
mkdir -p work/twelve work/radeon/bin original evidence/twelve
ln -s "$PUBLIC/studies/home-trips" original/study
g++ -O3 -march=native -std=c++20 src/edge.cpp -o work/continuation
glslangValidator -V src/test.comp -o work/radeon/bin/step.spv
g++ -O3 -std=c++20 src/test.cpp -lvulkan -o work/radeon/bin/check
bash src/continue.sh
bash src/audit-12.sh
python3 -B src/adjacent.py evidence/twelve evidence/twelve --write
python3 -B src/last.py evidence/twelve evidence/twelve --write
```

The production job overlapped the producer and verifier. The compact reproduction reads the six-trillion compressed peak profile with `profile_input.py` instead of private raw logs. Regeneration with that profile exactly reproduced the entire twelve-trillion height, assignment and obstruction outputs. The sparse profile can undercount supply. The checks discard an unfinished trip and use stopping times before missing higher peaks could disqualify a claimed exact peak. The later direct rerun separately verifies all 15 difficult rows through the last such group.

For LRRLL the following commands use a separate fresh directory.

```sh
mkdir -p work bin original evidence/lrrll
export BASE="$PUBLIC/studies/home-trips"
ln -s "$BASE" original/study
glslangValidator -V src/step.comp -o bin/step.spv
g++ -std=c++20 -march=native -O3 src/vulkan.cpp -lvulkan -o bin/gpu
bash src/cpu.sh
cp run/stages evidence/stages
bash src/vk.sh
bash src/crossing.sh
python3 -B src/check26.py "$BASE"
```

The actual job overlapped CPU production, Vulkan replay and Metal replay. For an Apple Metal replay use `src/metal.sh` on a Mac with macmon, zstd, the Apple compiler and Metal frameworks. In its own fresh work directory provide copies of `src`, `run/stages` and `run/report0.bin`. Set `BASE` to its local pinned study and `UPSTREAM` to an accessible path to the CPU `run` directory, which may use scp host syntax. A last partial stage has its true length. Stored per-stage timings vary between machines. See [the comparison](evidence/comparison.txt).

LLRRL and LRRLL are separate phases. Their visit rates inform distinct forecasts. The layer-26 milestone belongs to LRRLL alone.
