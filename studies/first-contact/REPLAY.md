# Reproduction and evidence limits

Use a checkout that contains both this directory and [before-read](../before-read/). Work from `studies/first-contact`. Verification of the saved numerical evidence uses Python 3.13 with assertions enabled, Bash and ordinary Unix tools. No GPU is needed for these commands.

```sh
shasum -a 256 -c SHA256SUMS
bash verify.sh
c++ -O3 -std=c++20 src/bracket.cpp -o /tmp/llrll-bracket
/tmp/llrll-bracket 7281 79279151054848 | cmp - evidence/continuous.txt
```

[verify.sh](verify.sh) checks the prediction scores against the frozen forecast, confirms the two hardware transcripts, replays the qualifying block, the terminal blocks and the first-read shortfall, and regenerates the main profile, matching, reservation and rise tables. It checks the saved states and compressed streams. It does not simulate all the preceding moves. The original three analyses are distinguished below.

## LLRRL

The public [24 trillion endpoint](https://github.com/lcww1/turmite-lean/tree/031e0adfe74ab3852f39f6e265264e25cd15580e/studies/before-read) is the common input. The Ryzen ran forward in order. On the M5 the upper part was seeded with a saved state at 36,443,292,008,448. Rejoining from below matched the overlapping 3,794 starts and the final state of group 182. Both runs used the same forward algorithm. A separate scalar CPU implementation checked every transition between block endpoints and independently accumulated the counters. AMD Vulkan and Apple Metal replayed 1,430,512 blocks in 350 groups. All group-start batches and the site, peak, first-read and endpoint records agreed by hash. See [group checks](evidence/devices/cross-platform.txt), [start hashes](evidence/devices/seeds.sha256), [walk hashes](evidence/devices/walk.sha256) and [jobs](evidence/fortyeight/jobs).

The [previous generation scripts](../before-read/src/) document how to build the native tools. For this extension start at move 24 trillion, follow the new jobs table, use the previous group’s state, and pass floor 22 and forward direction 0 to [edge.cpp](src/edge.cpp). Each job generates starts every 2²⁴ moves. Run [walk.cpp](src/walk.cpp) with the directory holding test.seeds and test.end, output prefix, preceding site counts without a header, start and end. The physical rule is literal LLRRL. The 96 × 96 buffer has an explicit boundary check. Each raw state has four little-endian signed 32-bit fields x, y, heading (NESW = 0,1,2,3), zero, followed by the cells in increasing y then x, from −48 through 47.

[heights.csv.gz](evidence/fortyeight/heights.csv.gz) records positive differences in date and home-trip number followed by the highest recorded level for that trip. It is a sparse profile. The saving gate never exceeds 23, so every trip attaining a peak of at least 23 is represented exactly. For a trip still in progress only the peak reached so far is available. The [rise audit](src/risks.py) checks its already traversed heights against strictly earlier trips. New heights may be added on continuation. A date attached to the maximum need not be the first rise to a lower level. [firstfour.csv.gz](evidence/fortyeight/firstfour.csv.gz) contains the first four reads per site and the shell crossing counters used to identify the home trip. Tests involving lower cutoffs apply the coverage restrictions in the supplied code.

## LRRLL

The two GPU transcripts each cover 31,490,048 blocks of up to 2²⁰ moves. The first 4,303 stages used common Ryzen CPU starts. The last 3,385 used separately generated starts with the same algorithm on each machine. The GPU check compares every block endpoint with its CPU counterpart. The [manifest comparison](src/devices.py) checks 7,688 saved state hashes and 7,688 cumulative report hashes across the two hosts. Large raw block batches are retained locally. Matching transcripts do not constitute two independent blank-to-end derivations.

The [one-block checker](src/check28.py) and [continuous scalar bracket](src/bracket.cpp) cover the crossing independently of GPU code. The latter follows 12,884,901,888 moves. Golly 5.0 RuleLoader compared the board and pose on either side of the qualifying step, the bracket endpoint and the final block. The separate LLRRL checks cover both sides of the first-read deficit and the final state. [Golly](evidence/golly.txt) confirms the dynamics of these intervals. It does not measure historical visit totals. The optional `--bridge` argument in [golly.py](src/golly.py) and [shortfall.py](src/shortfall.py) requires a separate Golly bridge installation and a fresh scratch directory.

## Lean

Use Lean 4.37.0 in an isolated workspace. This is an extension of the [shared-height](../shared-height/) chain and uses the same `OldTrips` module. The proof tree here only imports that earlier chain and the new modules. Do not use the differently pinned root toolchain. [Earlier build order](../before-read/src/rebuild-later.py) gives the dependency chain and pinned base checkout. For a build with an existing dependency cache, supply a directory of checked Lean libraries including OldTrips, all preceding study modules, Miller’s formalisation and Mathlib. No compiled files from the 24 new modules should be present in that directory.

```sh
cd proof
mkdir -p .lake/build/lib/lean
python3 - "$DEPS" <<'PY'
from pathlib import Path
import sys
src = Path(sys.argv[1]).resolve()
assert (src/'OldTrips.olean').is_file()
for f in src.iterdir():
    if f.is_dir() or f.suffix in ('.olean', '.ilean', '.private', '.server', '.ir'):
        (Path('.lake/build/lib/lean')/f.name).symlink_to(f)
PY
export LEAN_NUM_THREADS=2
ulimit -s 65536
lake build
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for f in src/*.lean; do m=$(basename "$f" .lean); leanchecker "$m" || exit 1; done
```

[Verification list](proof/verification.txt) and [printed axioms](proof/axioms.txt) record the completed run. The 24 modules used previously checked dependencies. All reported dependencies are standard Lean axioms. The log of a successful numerical run is separate from the Lean kernel check.
