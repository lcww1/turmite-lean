# LRRLL first qualification of layer 26

**Liam Welsh (lcww1) · 29 December 2026 · Prepared with OpenAI Codex**

The 2,038,751st pre-turn visit to face layer 26 was **move 20,956,390,820,350**. The preceding move was visit 2,038,750, exactly the cutoff. On the qualifying move the ant was at (−27, 6), facing west, reading colour 1. Its pre-turn face was (−26, 6). It turned right, leaving the head at (−27, 7) facing north.

We numbered moves from one. For an incoming heading d the pre-turn face has coordinates x + [d is south or west], y + [d is east or south]. Its layer is the larger absolute coordinate. Qualification requires strictly more than 78,400 × 26 + 350 visits.

| Rate used for the [pre-run forecast](https://github.com/lcww1/turmite-lean/blob/0e7e54be7e522eab6f4281a2ee1067f14f071d10/studies/home-trips/forecast26.txt) | Predicted move, rounded | Observed minus predicted, rounded | Relative error | ±1% |
|---|---:|---:|---:|---|
| LRRLL | 20,970,291,886,777 | −13,901,066,427 | −0.0662893% | Pass |
| LLRRL | 21,009,387,881,286 | −52,997,060,936 | −0.2522542% | Pass |
| Other four phases pooled | 20,652,003,635,794 | +304,387,184,556 | +1.4738869% | Miss |

The score is observed divided by the unrounded forecast, minus one. Only the pooled estimate missed. One successful forecast does not establish convergence of the visit rate.

## Reproduce the crossing

From the extracted folder, run with Python 3.11 or later and assertions enabled.

```sh
python3 -B src/check26.py evidence/initial --bracket
python3 -B src/golly.py --layer
```

The first command replays all 1,048,576 moves starting at 20,956,389,883,904 with 2,038,749 prior visits. It checks the entire final board, pose and count, and scores all three forecasts. The second checks the three saved endpoint fingerprints using Python. Separately, [Golly RuleLoader 5.0](evidence/layerGolly.txt) agreed on every nonzero cell and the head immediately before and after the crossing and at block end. Golly did not count historical visits.

For the longer independent continuous CPU replay, use a little-endian machine and a C++20 compiler with assertions enabled. This covers 12,884,901,888 moves in one uninterrupted walk. It checks both ends of the short block and all three stage endpoints including the layer histories.

```sh
c++ -std=c++20 -O3 src/bracket.cpp -o verify
./verify 2084 20956389883904
```

[Short result](evidence/crossing.txt) · [Continuous result](evidence/continuous.txt) · [Initial layer totals at 12 trillion](evidence/initial/evidence/lrrll/terminal.csv)

These are local witnesses. They take the saved earlier state and pre-existing visit count as inputs. The larger study links the counts to the 12-trillion checkpoint with the CPU walk and two GPU replays. Both the Radeon Vulkan and Apple Metal checks used the CPU-generated starts. The GPU implementations independently checked each block against its successor.
