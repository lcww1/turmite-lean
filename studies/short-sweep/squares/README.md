# Two expanding squares from a blank lattice

Starting at the origin facing north, each of these two literal turn words builds an expanding square indefinitely. The number of distinct head positions through move t, divided by t, tends to 1/8. The fraction of the bounding rectangle visited tends to 1. These limits hold at **all physical times**, including the moves between successive complete blocks.

| Length and background phase | Literal word | First entrance used here | Pose there | First block |
|---|---|---:|---|---:|
| 14, K = 10 | `LLLRLLLLLLLLLR` | 3,232 | (−6, 10), north | 1,308 moves |
| 15, K = 11 | `LLLRLLLLLLLLLLR` | 13,302 | (−11, 15), north | 1,852 moves |

These are unconditional blank-start theorems. Lean checks the entire approach from the origin and the induction that follows. The chosen entrances need not be the earliest possible. The reflected length-15 K = 10 word `LRRRLRRRRRRRRRR` is a separate case. Its longer approach and backtracking construction remain outside this formalisation.

## What the two paths do

Use east and north as positive x and y. Each physical move turns on the current colour, increments that colour modulo word length and advances one lattice unit. The literal word starts at colour zero, so no second phase rotation is needed. The area includes the initial position, the terminal position and all sites whose colours have wrapped back to zero. All dimensions include both bounding coordinates.

At block j ≥ 0, the north-facing entrance has moved by (−2j, 2j) from the corresponding pose in the table. For first block duration d, the elapsed time since the first entrance is (d − 128)j + 128j². Each successive block takes 256 more moves. The path eventually stays outside each fixed box while reaching unbounded opposite corners. Even its head positions alone cannot repeat eventually up to translation.

The following returns coincide with the joins used in the numerical sweep. Put C(k) = 16,188k + 128k² and G(k) = 2,036k + 16k² for k ≥ 0.

| Quantity | Length 14 | Length 15, K = 11 |
|---|---|---|
| Time | 512,319 + C(k) | 519,304 + C(k) |
| Head | (128 + 2k, 125 + 2k), east | (−124 − 2k, 128 + 2k), north |
| Visited area | 64,772 + G(k) | 64,769 + G(k) |
| Width × height | (257 + 4k) × (255 + 4k) | (255 + 4k) × (257 + 4k) |
| Gap to next increase of longest dimension | 4,062 + 64k | 4,038 + 64k |

Each block here adds 2,052 + 32k fresh sites in 16,316 + 256k moves. For every t ≥ 4,540 the first walk has width exceeding height by one or two. For every t ≥ 15,154 the second walk has height exceeding width by one or two.

**The identical block increments conceal different paths.** At longest dimension 257 + 4k, the gap to 258 + 4k differs by 24 moves for every k. Once the four extrema have passed a deleted prefix, discarding it cannot change those gaps. The proof in [Landings.lean](Landings.lean) rules out even the weaker `Similar` relation that allows unrelated signs on each pairwise coordinate difference, with an optional fixed exchange of axes. This also excludes every rotation, reflection and translation of the square lattice after arbitrary choices of time origin.

## Checkpoints in the sweep

[The 16 checked rows](samples.csv) give exact positions, headings, current colours, visited counts and four extrema for each word at 10⁶ through 10¹² moves in powers of ten and at 8 × 10¹² moves. Heading codes 0, 1, 2, 3 mean north, east, south, west. The `old` column gives the current physical colour before the next departure.

| Time | Area at length 14 | Box at length 14 | Area at length 15 | Box at length 15 |
|---:|---:|---|---:|---|
| 100,000,000,000 | 12,500,349,324 | 111,807 × 111,805 | 12,500,348,450 | 111,805 × 111,807 |
| 8,000,000,000,000 | 1,000,003,124,940 | 1,000,004 × 1,000,002 | 1,000,003,124,066 | 1,000,002 × 1,000,004 |

The inputs combine the prospective sweep samples with the two computed square query tables. The four colours at 10⁶ and 10⁷ were added during this check. Every field in the table is checked against the formal dynamics. Each requested time falls partway through a repeated strip. The proof accounts for completed blocks, completed strip copies and the exact number of moves in the last partial copy. The large-time results are consequences of the induction.

## How the proof works

1. [Approach](Approach.lean) begins on the entire blank plane. [Short14](Short14.lean) and [Short15](Short15.lean) replay explicit prefixes in chunks of at most 128 steps. The auxiliary tape stores unreduced departure counts. [Palette](Palette.lean) proves compatibility with the literal modular rule for every move. [Packed](Packed.lean) disallows overflow in the bounded executable checks.
2. Move the cuts away from the original zero-based seams. The four strip starts, in north, south, east, west order, are (1, −5, 0, −2) and (−2, 0, −1, 6). Each strip is four cells wide. The first two coordinates are x cut positions and the last two are y cut positions. At these cuts each of the eight strip traversals in a block takes 32 moves with matching entry and exit directions. Nine rigid parts separate the traversals. The entire 17-part reference block is checked. All needed initial counts in its band are restored at the translated or copied sites for the next block.
3. [Area](Area.lean) identifies the number of first departures through time t with the length of a duplicate-free list containing exactly the physical head positions at times 0 through t. It evaluates t + 1 departures to count the terminal head site correctly. [Counted](Counted.lean) transports these counts through each strip. [Measured14](Measured14.lean) and [Measured15](Measured15.lean) give the exact return formulas.
4. [Window](Window.lean) restricts the admissible cells between successive face records. [Windows14](Windows14.lean) and [Windows15](Windows15.lean) certify the four attained extrema and exclude any more distant point. These files contain the `snapshot` theorems for the checkpoints. [Sample](Sample.lean) handles the incomplete strip. [Crossing](Crossing.lean) proves the time-offset test used in the tail comparison.
5. [Results](Results.lean) collects the all-time conclusions. [Asymptotics](Asymptotics.lean) expresses convergence by an eventual integer error bound for each requested precision. [Density](Density.lean) proves that, eventually for every positive integer m, the unvisited fraction is at most 1/m and both dimensions diverge.

The two modules named `Short` also prove a separate finite-seed consequence. Every cyclic policy whose repeated word starts `LLLRLLLLL` admits infinitely many pairwise inequivalent prepared paths. Its seed is a finite coloured field with a north-facing head. The proof of inequivalence across the two *blank* paths is separate. The stronger comparison of the two whole parameterised seed families remains a written argument.

## Reproduce the check

Use Lean 4.34.1 with its bundled standard library and `leanchecker`, Bash, and Python 3.10 or newer with assertions enabled. From this directory run the following command with a new output path.

```sh
bash build.sh /path/to/new-check
```

[build.sh](build.sh) checks the manifest, regenerates nine concrete modules in memory, then compiles all 32 modules serially and replays them with `leanchecker`. Compiled files and `build.log` go to the supplied output directory. The script rejects warnings, missing axiom reports and dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. On the research mini, start the script through the installed job launcher with the output declared. The [recorded build](verified.log) includes the local supervisor's elapsed times and peak child memory. The supervisor is independent of the proofs.

The code adapts the [earlier two-axis strip framework](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/squares). Eleven framework modules are unchanged. The other two, Packed and Finite, use eight-bit counter slots and the corresponding bound in place of the earlier three-bit slots. The concrete generators supply proposed packed states, masks and formulas. Finite obligations are reduced in Lean with `decide +kernel`. No Python result, external simulation, snapshot or reachability assertion is assumed by the proofs.
