# LRLL from one painted cell

TurmiteLean · 30 December 2026 · Transfer prepared with OpenAI Codex

**The LRLL head path has no eventually translating tail with nonzero drift** when the ant starts at the origin facing north with index 3 at (−1,0) and 0 everywhere else. Indices 0 through 3 select L, R, L, L respectively. East and north are positive. The proof transfers Henrique Balieiro’s RLRR Start05 certificate. It leaves blank LRLL open.

[Physical transfer](Transfer.lean) · [Endpoint proof](Frames.lean) · [Exact boxes](Cycles.lean) · [Exclusion](Exclusion.lean) · [Paint control](SeedControl.lean) · [Checks](CheckLRLL.lean) · [Axiom reports](axioms.txt)

## Reproduce

Use a checkout containing this study, Python 3.9+ and Lean 4.34.1. The root Lake build omits this standalone study. From the repository root on macOS or Linux, run

```sh
work=$(mktemp -d) && python3 -B studies/prepared-lrll/replay.py "$work/build"
```

The script uses the default Elan toolchain directory. For another installation, set `LEAN434_BIN` to the directory containing the pinned `lean`, `lake` and `leanchecker` binaries. Choose a new output directory outside the checkout. The example writes to `$work/build`. The replay needs no network access or previously built project modules. On macOS the script stops if memory pressure rises above normal. Retry in a fresh output directory when pressure returns to normal.

1. Verify the [input manifest](SHA256SUMS), stage the 39 project modules and simulate four cycles.
2. Build the coverage dependencies with Lake, then compile the other modules in sequence. The adapted common proof retains upstream deprecation and simplifier warnings.
3. Compare 37 axiom reports with [the recorded output](axioms.txt). Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
4. Run `leanchecker --fresh -v CheckLRLL` to replay the proof and its imports with Lean’s kernel. Inspect `CheckLRLL.log`, `fresh.log` and `cycles.csv` in the output directory.

## Statements

In namespace `TurmiteLean.Highways.PreparedLRLL`, `path` abbreviates `Memory.walk lrll seed`. At time t the walker has completed t moves. Each move reads the old index, turns, increments that site modulo four and moves one unit. `physical_mirror` reflects the whole physical state, including the tape, into RLRR with the paint at (+1,0). `encode_orbit` identifies that walk with the source model. `board` and `read_turn` give exact index preservation and opposite turns. The four negative tests reject east-side paint, index 2, blank and the rotated word RLLL as instances of this correspondence. They give no dynamical classification for those inputs.

The [seedControl theorem](SeedControl.lean) compares the painted LRLL walk to blank LRLL. At time 1 they read indices 3 and 0 respectively at (−1,0). Both indices give L. The positions and headings agree for all times 0 through 17. At time 17 the ants revisit (−1,0) and read 0 and 1. After move 18 the painted ant is at (−1,−1) facing south and the blank ant at (−1,1) facing north. This finite check shows why a short pose trace can miss an omitted seed.

For k ≥ 0 the certified start time is 5515 + 1228k + 64k(k−1). The cycle lasts 1228 + 128k moves. Entrance and landing face west at (−22−2k, −13−2k) and (−24−2k, −15−2k) respectively. No earliest onset is asserted.

| Offsets from the entrance | Attained x range | Attained y range | Columns × rows |
|---|---|---|---|
| 0 ≤ i < duration | [−23−2k, 20+2k] | [−20−2k, 21+2k] | (44+4k) × (42+4k) |
| 0 ≤ i ≤ duration | [−24−2k, 20+2k] | [−20−2k, 21+2k] | (45+4k) × (42+4k) |

`ExactBox` requires containment and separate witnesses for all four sides. Balieiro's summary gives the half-open box. To include the landing, `entrances` recovers the pose component of his all_laps induction using the checked certificate. The next entrance adds one western column. The [published table](https://github.com/henriquebalieiro/langton-ant-10-squares/blob/cb53a50c7883b03c2c9322c4ca758ef62019e901/four-colours/README.md#the-starts) includes that position, so adjacent closed intervals share one head position. The duration still counts moves. These rectangles say nothing about filling their interiors.

`crossings` uses unit steps from a negative entrance x to a positive maximum. Together with arbitrarily late eastward excursions, the coverage library's widening theorem yields `no_highway` for TranslatedTail. `no_fixed_lag` states the same exclusion in Memory.Highway form. The [finite check](walk.py) identifies four cycles by first entries into five predicted western columns, then checks their clocks and both boxes. It compares reflected positions, incoming headings and old indices at every time through move 11,195 using a separate RLRR implementation. Only the Lean proof establishes the formulas for every k.

## Sources and credit

* Henrique Balieiro, [Four-colour Langton ants and one painted cell: 89 squares that grow for ever](https://zenodo.org/records/25671873), 26 December 2026. [Pinned source](https://github.com/henriquebalieiro/langton-ant-10-squares/tree/cb53a50c7883b03c2c9322c4ca758ef62019e901/four-colours). Copyright © 2026 Henrique Balieiro, [MIT](upstream/LICENSE). [Start05.lean](upstream/Start05.lean) is byte-identical to the original. The numerical comparison follows the published Start05 table, also recorded in [row 5](https://github.com/henriquebalieiro/langton-ant-10-squares/blob/cb53a50c7883b03c2c9322c4ca758ef62019e901/four-colours/squares.csv#L6). In [FourColourAnt.lean](upstream/FourColourAnt.lean) only lines 253 and 775 change `using` to `using!` for Lean 4.34.1 compatibility. The original lists Lean 4.20.0. Frames.lean adapts the construction of Valid from FourColourAnt.sound. Balieiro credits Benjamin Gundersen for the folding idea and reports using Claude and Antigravity under his direction.
* Liam Welsh, [TurmiteLean](https://github.com/lcww1/turmite-lean/tree/a6b406580dd1595932b36d98f105065f26c10b3c), [MIT](LICENSE). This is the dependency revision. The study uses [coverage](../coverage), [Memory.Common](../short-powers/Memory/Common.lean) and the generic proofs from [Delayed.Reflection](../delayed/Reflection.lean). Symmetry.lean isolates the latter in a local namespace. The replay compares their bodies byte for byte. The generic reflection uses Memory.Common. It omits the delayed word family and has no dependency on the related Miller window or lower-bound proofs. See the [delayed study credits](../delayed/README.md#origin-and-credit) and [repository reuse terms](../../REUSE.md).
* Earlier work includes Corvid's [square-ring experiments in Tim McNamara’s project](https://github.com/timClicks/turmite-autoresearch/tree/e56a649706e0209c734ec5cc7a9ae3b0a064cba2/experiments/archive/2026-10-square-ring-fillers) and Liam Welsh's [349-cell LRLL construction](https://github.com/lcww1/turmite-field-atlas/blob/17c990d939456961c884397c49de729d5695d153/data/short-sweep/two-trillion/crosscheck/report.md) and [infinite families of finite seeds](https://github.com/lcww1/turmite-field-atlas/blob/17c990d939456961c884397c49de729d5695d153/data/short-sweep/eight-trillion/squares/Main.lean). No priority claim is made.

Claude Code and agy reviewed public source material for this transfer. The Lean statements and replay logs are the evidence for the proof.
