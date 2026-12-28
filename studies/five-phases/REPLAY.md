# Full numerical replay

The light check in [README.md](README.md) uses just Python's standard library. For full reproduction on Apple Silicon, use the public [layer-visits study](https://github.com/lcww1/turmite-lean/tree/06ca820b16e5e3e249bc2813984b2a5fb02cc5e0/studies/layer-visits) at commit 06ca820b16e5e3e249bc2813984b2a5fb02cc5e0. The following shell snippets assume fresh directories, Apple Clang with Metal and macmon. Run from inside the unpacked Study directory. In the managed M5 installation, dispatch research jobs via turmite-job and declare all scratch and result paths on TurmiteData. Set BASE to the absolute directory of the pinned layer-visits study and OUT to a new absolute path for the run. Allow 110 GiB for the combined raw runs, scratch and exported evidence, plus room for any archives. The raw chains need not be packaged.

## Five common horizons and the continuation

```sh
export BASE OUT
study=$PWD
mkdir "$OUT"
bash src/replay.sh "$BASE" "$OUT/five"
```

This uses the pinned continuation state for LRRLL. The original run generated CPU blocks concurrently with the GPU replay. The fresh wrapper generates them ahead of time. Its 128-wide fresh path was tested at 2²⁸ for all phases. Its complete stages were exercised separately. The two earlier CPU chains had smaller blocks and 96-wide seeds. The wrapper compares numerical tables, not block counts or GPU run times. Two sets of first arrival boards come from the pinned package. To regenerate those from blank, use the next section.

## All-time check up to the finite endpoint for LLRRL

```sh
bash "$BASE/src/replay.sh" "$OUT/previous"
mkdir -p "$OUT/loss/work"
cp -R "$study/src" "$OUT/loss/src"
cd "$OUT/loss"
clang++ -Wall -O3 -std=c++20 -fobjc-arc -framework Foundation -framework Metal src/deficit.mm -o work/deficit
bash src/deficit.sh "$OUT/previous/work"
for f in summary.csv refined.csv start-0.bin end-1.bin
do
  cmp "evidence/deficit/$f" "$study/evidence/deficit/$f"
done
```

The two commands can be separated if the prior 26 block files and endpoints are already available. The script uses their public names when given a path. The fallback without an argument is for the original author's split chains only. The original replay was repeated with identical summaries, refinements and small boards. The raw timing logs vary.

## Reading the deficit files

- The first four pieces contain 262,144 blocks each. The next 21 contain 131,072 each. The last contains 13,610. The block size is 262,144 physical moves except the final 69,632.
- In summary.csv each row covers (start, end]. rawUpper is the maximum inner-half bound obtained before exact CPU refinement. upper is the maximum after that refinement. blockOrMove reports a block start for a bound or the actual move for an exact refinement. outerUpper and outerUncertain use all d < R including the inner cuts. These columns are before CPU refinement.
- refined.csv lists exact worst inner-half values for the first block of every piece and any other block requiring a closer check. The first block is the sole exception for the larger set of cuts. Its full signed loss is checked for every cut by src/deficit.py.
- At time zero no cut is tested. A radius change within a block admits additional cuts. Taking the largest radius in that block can only enlarge the set being checked. For a single cut, the sum of the separate ring maxima is an upper bound even if they occur at different moves.
- The block files use little-endian x, y, heading and zero padding as four signed 32-bit integers followed by one unsigned colour byte per site. Rows have increasing y, columns increasing x, with the origin at half width on both axes. The LLRRL block uses 96 by 96 sites. The LRRLL blocks use 128 by 128.
