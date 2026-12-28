# Three more westward records and the first unsafe turn test

**Liam Welsh (lcww1) · 28 December 2026 · Prepared with OpenAI Codex**

[Mathematical results for LLRRL](PROOF.md) · [Numerical checks](audit.txt) · [Kernel checks](kernel.txt) · [Published predecessor](https://github.com/lcww1/turmite-lean/tree/41c63d555c02fd9a36d413032c216eb57f8af5b6/studies/five-phases)

The two literal words have different starting phases. The measured extension below uses **LRRLL**. The new criterion for logarithmic growth concerns **LLRRL**.

## LRRLL at 1.5 trillion moves

The north-facing blank walk ended at (−2, 2), facing south. Its furthest site radius was 50. Layer 22 qualified at **1,437,477,716,149**. Qualification means the first pre-turn face visit strictly above 78,400 × 22 + 350, using one-based moves. The qualifying read was colour 4 at (−6, −22), heading north. The upper-right corner of the face to the left of that heading was (−6, −22).

| Frozen at 750 billion | Predicted move rounded | Observed minus predicted | Relative error |
|---|---:|---:|---:|
| LRRLL endpoint rate | 1,437,338,365,660 | +139,350,489 | +0.0096950% |
| Other four phases pooled | 1,436,271,604,132 | +1,206,112,017 | +0.0839752% |
| LLRRL first qualifying time | 1,441,280,410,894 | −3,802,694,745 | −0.2638414% |

All passed the [prespecified ±1% test](evidence/lrrll/forecast.txt). Errors use the unrounded rational predictions. The winning forecast was about one part in 10,315 early. These estimates share evidence and do not represent independent trials.

The qualifying block began at 1,437,476,834,304 with 1,725,148 visits. An independent scalar [replay](src/check22.py) found visits 1,725,150, 1,725,151 and 1,725,152 at moves ending in 6144, 6149 and 6150 respectively, and matched the entire block endpoint. The inherited count comes from the preceding CPU and Metal chain. At the final endpoint, layer 22 had 1,800,339 visits. Layer 23 had 960,290 of 1,803,551. The [next forecasts](forecast23.txt) place qualification near 2.817 trillion. No later run is included.

## Why the west strip lasts

| Radius | First arrival | Pose, facing west | LLRR repeats | First break offset |
|---:|---:|---|---:|---:|
| 48 | 1,012,698,762,083 | (−48, 27) | 22 | 90 |
| 49 | 1,126,522,413,181 | (−49, 28) | 23 | 94 |
| 50 | 1,147,372,237,575 | (−50, 29) | 24 | 98 |

Radius 48 met the [published test](https://github.com/lcww1/turmite-lean/tree/41c63d555c02fd9a36d413032c216eb57f8af5b6/studies/five-phases). Offsets start at zero on landing. Relative to the prior record translated one west and one north, the first differing turn was 86 and the first differing position was 87. The first break from the repeated four turns came at 90 on colour 0 at (−47,−18). The other two landings are confirmations of the pattern. In each of the three record boards, 28 cuts passed the earlier five-phase flow test, including cuts 0 through 24.

[Full transition table](evidence/survival.csv) · [Lean transfer](src/Transfer.lean) · [Evidence check](src/survival.py)

At time T on landing at (−r, r−21) put n = r−26. At T+4n+2 the outer column has 2n+2 consecutive ones followed by a zero. Colours 1 and 2 both turn right. One more read changes a 1 into a 2 without spoiling the turn. A second extra read would change the 2 into a 3.

In all 18 transitions from radius 32 through 50, the top and the stopping zero were untouched between preparation and the final approach. In 13 there were no intervening reads of the column at all. In five there was exactly one extra ascending passage over part of the strip, starting 145, 153, 205, 181 and 761 moves before the next landing for r = 34, 35, 36, 38 and 44 respectively. Each visited row from 31−r through r−26 was read once. At r = 47 there were 264,560,742,754 intervening moves without a touch.

On the final approach the walker reads the top 1 facing west and turns north. It reads a 0 above and turns west into the new column. Lean proves this transfers the strip to n+1 under the observed visit bounds, a west-facing return, a blank cell above and a blank next column. It does not prove the return or those bounds for all future radii.

At 1.5 trillion moves x = −50 holds 50 ones from y = 29 down to −20, with a zero at −21. The [next test](evidence/next.txt) is a west-facing arrival at (−51,30), 25 LLRR groups and a break at 102. The arrival time remains open.

## Reproduction

The CPU generated a single trajectory on the M5. For each of 715,256 extension blocks, Metal recomputed the evolution from the starting state and checked every cell, position and heading against the CPU chain. Blocks had 2²⁰ moves except the final partial block. Metal counted visits by face and flagged new records, crossings and every block reading x ≤ −47. A scalar CPU walk refined the flagged blocks and wrote the witnesses. The Python audit replays the complete qualifying block and the three blocks with west-edge visits, including 542 such reads. The endpoint and histograms are included. The bulk chain remains outside this pack.

For the historical part, Metal replayed 2,861,023 blocks of up to 2¹⁸ moves through 750 billion. It checked 96-wide states widened to 128 through 2³⁸ and 128-wide states thereafter. CPU refinement logged all 4,212 reads with x ≤ −32. From 377,957,122,048 onward we compared the historical reports byte for byte with the earlier run. The finite evidence and the conditional theorems are separate.

Use a clean checkout of [turmite-lean](https://github.com/lcww1/turmite-lean/tree/231b437491eb9401e117a2c39a59dbdb70f7afe7) at commit `231b437491eb9401e117a2c39a59dbdb70f7afe7`. From the unpacked Study folder set PUB to its absolute path. Run these with assertions enabled.

```sh
python3 -B src/verify.py "$PUB"
python3 -B src/rebuild.py "$PUB"
```

The second command needs Git, Lean via Elan and network access. With a previously replayed clean pinned Miller checkout, append `--built /absolute/path/to/miller`. We rebuilt the dependencies and ran the Lean 4.37 kernel on the Ryzen, checking 24 modules then the two supplemental modules separately. The combined driver includes both sets. All 20 new axiom reports use at most propext, Classical.choice and Quot.sound. No new axiom is assumed about the observed trajectory.

For the independent LLRRL numerical test use a fresh scratch folder. The light audit cross-checks the saved table. These commands regenerate the larger scalar run.

```sh
c++ -std=c++20 -O3 src/stress.cpp -o "$SCRATCH/stress"
"$SCRATCH/stress" 4294967296 "$SCRATCH/tight.csv" >"$SCRATCH/stress.txt"
cmp "$SCRATCH/tight.csv" evidence/tight.csv
cmp "$SCRATCH/stress.txt" evidence/stress.txt
```

For the complete LRRLL extension use Apple Silicon, Metal, macmon and a fresh destination. Allow 15 GiB for the extension or 25 GiB including the optional history. Follow local launcher and archive policy. Run `bash src/replay.sh "$PUB" /absolute/new/path` and append `--history` to regenerate the earlier walk at width 128 throughout. The consolidated wrapper was syntax-checked. The reported runs used component scripts and existing historical checkpoints. The full chains were not generated a second time with the consolidated wrapper.

## Credit

- [Josh Miller](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660) supplied the underlying RRRLL development, phase weights, local window inequality, site clock and diagonal estimates. [MIT licence](src/MILLER-LICENSE) · [Provenance](src/MILLER-NOTICE).
- [Tim McNamara](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/PROOF.md) developed the shifted-start parity, expanding-ball and matching arguments and bounded unpaid extension.
- [Liam Welsh](https://github.com/lcww1/turmite-lean) supplied the literal walker, reflection, previous record studies, crossing and layer infrastructure, and this extension. [Licence](src/TURMITELEAN-LICENSE). The new material was prepared with OpenAI Codex.
