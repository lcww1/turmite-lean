# Reproduction and limits

**Liam Welsh (lcww1) · December 2026 · Prepared with OpenAI Codex**

All analysis uses one ant, an unbounded blank lattice and the literal five-letter words. The finite replay buffers are guarded against reaching their edges. Times are completed physical moves. A move number labels the read that begins one move earlier on the state clock. The two letters that change faces have different indices in these two rules. The report never pools their histories.

## Quick checks

Python 3.11 or later, assertions enabled. Work from this study directory with an external checkout. The GitHub pin is the study snapshot and the subsequent index commit is [here](https://github.com/lcww1/turmite-lean/commit/2c63d48c889ccc1d347fd5c3df2793979812e4fa).

```sh
git clone https://github.com/lcww1/turmite-lean.git public
git -C public checkout --detach 79ce03a8a623b609d3919b1468cee03a8a09990c
python3 -B src/small.py --union
python3 -B src/check25.py public --bracket
python3 -B src/audit.py public
python3 -B src/view.py
```

The audit recomputes the results using retained records. It does not rerun trillions of moves. The short checks are independent of the GPU kernels. To verify the joins in the two long local examples with fully continuous CPU replays, use the commands below. They require a C++20 compiler and several minutes on a fast desktop processor.

```sh
g++ -O3 -std=c++20 src/bracket.cpp -o /tmp/check-physical-25
/tmp/check-physical-25 1108 10764037283840
g++ -O3 -std=c++20 src/isolated.cpp -o /tmp/check-physical-pair
/tmp/check-physical-pair
```

The first replays 12,884,901,888 moves from stage 1108 through 1111 with no restarts and compares all board bytes, poses, first and last visits, widest gaps, totals and qualification dates. Compare [continuous.txt](evidence/continuous.txt). The second replays the two-owner example. Its starting home number is anchored to the first-four ledger. The difference of home numbers and the count of eligible deep trips are derived from the dynamics. Compare [replay.txt](evidence/pair/replay.txt).

## Proof replay

Use git, Python, elan and a normal Lean build environment with space for mathlib. The script pins the parent repository above and checks its cleanliness. It obtains Josh Miller’s pinned upstream through the earlier project’s checker or uses a verified existing build via `--built /absolute/path`. Keep each scratch project separate from regular research checkouts.

```sh
ulimit -s 65536
LEAN_NUM_THREADS=1 python3 -B src/rebuild.py public
```

The [kernel summary](kernel.txt) records the isolated rebuild and subsequent kernel replay of the final additions. [HomeAudit](src/HomeAudit.lean) queries axioms again. The script requires exact agreement with [the saved output](src/axioms.txt). The fixed numerical statements have no dependence on trajectory files. Large calculations may require several GiB of memory. [Proof guide](PROOF.md)

## Data flow and forecasts

* LRRLL continues from the six-trillion board and terminal counters. The comparison uses the [frozen forecast](https://github.com/lcww1/turmite-lean/blob/79ce03a8a623b609d3919b1468cee03a8a09990c/studies/completed-trips/forecast25.txt) and [run copy](evidence/lrrll/forecast.txt). The local pre-run log in [forecast.txt](evidence/forecast.txt) names a local staging commit, not a public commit. The public upload finished after dispatch. The forecasts match byte for byte. Tested quantities include visits counted immediately before turning, and the first landing on a new site radius. These events differ.
* CPU checkpoints are separated by 2²⁰ moves except at the end. Vulkan and Metal independently reconstruct the trajectories between checkpoints, checking the whole state each time. The GPU receives literal starts from the CPU. Agreement tests evolution given those starts. It is not independent sampling of walks. The two GPU implementations share host-side aggregation logic. An output-only correction made before the crossing changed the layer numbers printed in the crossing CSV from 24 to 25. The predicate, walk and totals already used 25. The revised programs reproduced full earlier reports on completed groups 840 and 355 respectively.
* LLRRL uses segments from blank to 2³⁸, then to 41·2³⁴, then an inverse segment from 10¹² to the same join. The inverse seeds are reordered for the forward replay. Subsequent segments end at 1.5, 3 and 6 trillion. All starts are checked and the first 1.5 trillion reproduce the published per-site and first-four ledgers. The fresh 1.5 trillion add 89,407 blocks and the final 3 trillion are in 44 groups. Blocks have length 2²⁴ except at segment ends. The AMD verifier subdivides each into 16 dispatches. CPU and GPU compare every block endpoint, switch totals per shell and exterior read totals. The earlier per-cut schedules, the 8/9 test and the visible-colour check were extended to 3 trillion. The two home-trip tests continue separately through 6 trillion.
* [Additional tests](evidence/height-tests.txt) were set during historical reconstruction after the new extension had begun. The [three-height tests](evidence/band-tests.txt) were formed from data through 1.5 trillion, before the later ledgers were combined. They are exploratory refinements. The separate [continuation record](evidence/six/freeze.txt) fixes the six-trillion test. The original expectation of 12 exact matching misses came from an incomplete historical prefix. A thirteenth already existed by move 712,660,710,175. The early 12 and the additional disjoint pair give the full deficit. The large sample is a continuation of the same deterministic history.

## Sparse certificates

The first-four CSV has no header. Rows give move, x, y, incoming direction, old colour, shell r and the cumulative switch counts for shells 1 through r. Heading indices 0 through 3 mean north through west. The home number is the first switch count rounded up after division by two. The rows used for representatives have r ≥ 2 and odd first switch count.

[walk.cpp](src/walk.cpp) records outward switches, raising a minimum recorded height in chunks of 65,536 moves. It uses the observed final third-read dates on every fully covered shell through 25. [heights.py](src/heights.py) validates these dates and the complete number of sites on each such shell. The floor cannot exceed max(1,r−2) before any shell-r third read. The saved heights CSV keeps the largest recorded height on each retained trip and the earliest date attaining it, with dates and home numbers stored as positive successive differences. This is a lower bound on true heights. It includes every eligible depth for the tested windows. Earlier trip numbers cannot acquire future peaks.

For the overall count tests it is safe to undercount M. For differences of counts a missed high visit could incorrectly admit a trip. [bands.py](src/bands.py) therefore uses only trips known to end before a hidden disqualifying peak is possible. It excludes the last observed trip and caps the home numbers before the recording floor could exceed the upper exclusion height. Thus “stopByMove” is a sufficient date. Before the threshold it counts activation events, including those at which supply is still small. A blank field denotes no observed event of that kind. The narrow two-height failures in [TwoFail](src/TwoFail.lean) have independent proofs. The first 60,000 moves are also checked directly in [small.py](src/small.py).

The plans are computational witnesses. In the plan CSV, “height” is a lower bound witnessed at “move”. “chosenHome” is the earliest unused eligible home number with one level of tolerance. The capacity-two column uses exact depth. The exact CSV gives the maximum assignment with capacity one. Obstruction dates describe Hall-deficient subsets. Overlapping obstructions must be combined by union. A home trip is distinct from an individual excursion through an outer boundary.

## Full regeneration

The package omits multi-gigabyte temporary checkpoints, build trees and toolchains. For each word independently start with a fresh Linux scratch directory containing only a copy of src and the clean pinned checkout named public. The driver assumes a little-endian 64-bit host, GNU utilities, gzip, zstd, clang++, g++ with OpenMP, Vulkan development files, a discrete GPU with adequate memory and glslangValidator. nvtop records GPU activity. Use the following in separate directories. These are substantial, hours-long computations. The commands regenerate numerical outputs, not original timestamped run logs.

```sh
bash src/regenerate.sh LRRLL
bash src/regenerate.sh LLRRL
```

For an optional Metal cross-check use a fresh macOS scratch copy of src, run/stages, run/c0.bin and run/report0.bin. Set BASE to the earlier study directory and UPSTREAM to the CPU run directory in scp syntax. Run `bash src/metal.sh` with macmon and zstd available. For cross-platform comparison check the state files and the text before the timing suffix. Test Golly separately with a private scratch copy of the frozen 5.0 bridge and `python3 -B src/golly_checks.py --bridge /path/to/scratch`. Without that bridge, the script independently checks the literal endpoint fingerprints. Golly checks whole endpoints only. It does not derive historical counters.

## Credits

Josh Miller’s RRRLL proof and model are used at revision `281f753996d91165139c4d9750fe4defdf0fe660`. [Licence](src/MILLER-LICENSE) · [Notice](src/MILLER-NOTICE). Tim McNamara’s [parallel-crossing work](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/CONTINUITY.md) and [driven examples](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/DRIVEN_EXCESS.md) motivated the return question. Liam Welsh (lcww1) supplied the physical validation, phase bridge, studies and this investigation, prepared with OpenAI Codex. [Licence](src/TURMITELEAN-LICENSE).
