# LRRLL first qualification of layer 27

**Liam Welsh (lcww1) · 29 December 2026, UTC · Prepared with OpenAI Codex**

Move **40,793,387,052,172** was the 2,117,151st visit. It arrived 39,628,049,373 moves earlier than our primary forecast, an error of **−0.0970490%**. The transfer estimate just passed. The pooled estimate missed.

| Model in the [pre-run forecast](https://github.com/lcww1/turmite-lean/blob/f04080c2d499fcbd7c41d5228011400d263193bc/studies/shared-height/forecast27.txt) | Predicted move | Observed minus predicted | Relative error | Within ±1% |
|---|---:|---:|---:|---|
| LRRLL, primary | 40,833,015,101,545 | −39,628,049,373 | −0.0970490% | Yes |
| LLRRL transfer | 40,389,770,689,458 | +403,616,362,714 | +0.9993034% | Yes |
| Four other phases pooled | 39,982,689,102,860 | +810,697,949,312 | +2.0276224% | No |

Each forecast equals the target count times the exposure divided by the observed count at that exposure. The score is observed divided by the unrounded prediction, minus one. Move columns are rounded to the nearest integer. A single crossing does not establish predictive accuracy at other heights.

## What the count measures

The blank walk starts at (0,0) facing north. Each one-based move uses the old colour to turn, increases it modulo five, then advances one square. East and north are positive. Before the turn the face is (x + [heading south or west], y + [heading east or south]). Its layer is the larger absolute coordinate. The qualification criterion is strictly greater than 78,400 times the layer plus 350. Site radius and face layer are different quantities.

| Visit | Physical move | Incoming site | Heading | Old colour |
|---:|---:|---|---|---:|
| 2,117,150 | 40,793,208,961,537 | (10,26) | South | 2 |
| **2,117,151** | **40,793,387,052,172** | **(0,−27)** | **West** | **1** |
| 2,117,152 | 40,793,387,052,177 | (0,−28) | South | 4 |

The last two visits are five moves apart. The gap from the cutoff to qualification is **178,090,635 moves**. On the qualifying read the face was (1,−27). The ant turned right and arrived at (0,−26) heading north.

## Reproduce it

Run from the extracted Study directory with Python 3 and assertions enabled. Use the [pinned baseline](REPRODUCE.md). No external Python packages or GPU are required.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B src/check27.py ../baseline/studies/shared-height --bracket
python3 -B src/golly.py --layer
```

The first script replays every move of the 1,048,576-move block starting at 40,793,386,090,496, checks the complete end state and recomputes the scores. The second reproduces the endpoint fingerprints in [crosschecks.csv](evidence/crosschecks.csv) by scalar replay. Golly 5.0 independently matched the head and full nonzero grid immediately before and after the move, and at block end. [Golly results](evidence/layerGolly.txt). Golly does not supply the historical visit totals.

For a longer check, compile the C++20 verifier with assertions enabled. It starts at 40,789,027,160,064 and runs **12,884,901,888 moves without resetting the walker or counters**. It checks the three group endpoints, every layer statistic and both ends of the short bracket.

```sh
c++ -std=c++20 -O3 src/bracket.cpp -o bracket
./bracket 3909 40793386090496 > replay.txt
cmp replay.txt evidence/continuous.txt
```

The [Ryzen trace](evidence/continuous.txt) and [M5 repeat](evidence/m5-bracket.txt) agree. Radeon Vulkan and Apple Metal used separately compiled replay kernels with the same CPU-provided block starts. Their crossing blocks were byte-identical. This witness takes the starting board and cumulative histogram as inputs. It does not certify the entire trajectory from blank in Lean.

The LRRLL baseline is the [shared-height study](https://github.com/lcww1/turmite-lean/tree/f04080c2d499fcbd7c41d5228011400d263193bc/studies/shared-height). See the [project licence](TURMITELEAN-LICENSE).
