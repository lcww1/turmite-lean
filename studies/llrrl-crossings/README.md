# LLRRL · From a landing square to an origin cut

Liam Welsh (lcww1) · 28 December 2026 · Prepared with OpenAI Codex

**The unconditional logarithmic upper bound remains open.** The new results connect two ways of measuring the same walk. They also let us use good cuts observed at different times. Lean proves that failure of logarithmic growth would require arbitrarily large blocks of cuts to fail throughout entire stretches of the walk.

**If the archived trillion-move counts are correct, all inner-half cuts are good through radius 50 at first landings.** The run reached radius 36. Given those measured face counts, [through_fifty](Forward.lean) guarantees every inner-half cut at the first arrivals at radii 37–50, however long those arrivals take. The kernel checks the implication. It takes the radius bound and the two measured clock bounds as explicit inputs. No trajectory beyond the trillionth move is used.

[Comparison table](comparison.csv) · [Tests](tests.md) · [Replay](#replay) · [Earlier board criterion](../llrrl/) · [M5 data](../layer-visits/llrrl/)

## What the two runs say

The starting board is blank, the ant faces north and the first turn is left. Read the old colour, turn, increment modulo five, then move. Time T counts physical moves. R(T) includes the landing at time T. Site and face counters use pre-turn times 0 through T−1. At a first landing of radius R, put d = ⌊(R−1)/2⌋, m = ⌊R/2⌋ and B = (2R+1)².

| Sufficient test | Passing record radii through 36 |
|---|---|
| At least 99B exterior reads I or, separately, at least 40B exterior crossings C | 22–36 |
| At least 40B crossings inside the landing square | 28–36 |
| At least 40B crossings changing borders in that square, Aₘ | 28–36 |
| Aₘ > 20F + 140 where F counts sites of colour 4 | 18 and 20–36 |
| C > 20F + 140 | 12–36 |
| C > 140 with nonpositive scores on every inner-half cut | 8–36 |
| At least 98B + 7 visits to faces of radius ≥ d+1 | 24–36 |
| Aₘ ≥ 40B using only the latest earlier M2 prefix available | 30–36 |

The M2 data give exact site counts at 34 first landings. Landing coordinates in both archives are physical. Their totals and positions agree with the M5 records. All 42,393 site-count rows agree modulo five with the M5 boards and all absent sites have colour zero. Independently summing border crossings reproduces 483 archived totals. All 342 inner-half scores on the 36 M5 boards are strictly negative. The Python range stops before ⌊(R+1)/2⌋, giving exactly the cuts 2j < R. Therefore every one of those cuts is good. For example, at radius 19 the value Aₘ = 5,769 falls below 20F + 140 = 5,780, even though all ten cuts there are good.

At radii 35 and 36 we have lower bounds. The exact M2 columns in [comparison.csv](comparison.csv) are empty there. At 35 the radius-34 history alone gives 797,834 border crossings around the later landing (−35,8). At 36 it gives 848,360 around (0,−36). The respective targets are 201,640 and 213,160. The later M5 layer sums independently imply at least 9,608,343 and 13,172,332 exterior reads. These are retrospective comparisons on one trajectory. The new record positions were known when choosing the centres.

## What Lean proves

### Two centres, one clock

Use physical x east and y north. In the existing [phase-one correspondence](../llrrl/study/PhaseOne.lean), the reflected coordinates are (−x,−y). The starting phase in Miller’s RRRLL model is **one at every site**. His finite-start upper theorem requires a different initial condition. A crossing here is a physical right turn at old colour 2 or 3. At n reads it occurs 2⌊n/5⌋ + max(0,n mod 5 − 2) times.

For an origin cut j, H counts visits to faces of radius at least j. I and C count reads and crossings at sites whose farther incident face has radius strictly greater than j. In physical coordinates the site ring is max(|x|,|x+1|,|y|,|y+1|). Hence H(j+1) ≤ I(j) ≤ H(j). The [board score](../llrrl/study/Board.lean) S = 5C − 2I sums the values 0, −2, −4, −1, +2 for the five colours. For the M2 price Z = 8I − 19C on **the same set**, [Record.lean](Record.lean) gives

> 4S = C − Z. A good cut, 99C ≤ 40H, is equivalent to 4C ≤ 5Z + 40(H − I).

Around a landing p, Aₘ counts crossings between different face rings among the first m borders. The ring of a face is its distance from the four faces touching p. The larger ring incident at z equals the Chebyshev distance from z to p. Some crossings in the square stay at the same ring. For j+m < ‖p‖∞ the whole square lies in the origin exterior. [earlier_crossings](Link.lean) gives Aₘ(p,u) ≤ C(j,T) even for a shorter prefix u ≤ T. No earlier landing at p is needed.

### A single count and a moving choice of cuts

[Threshold.lean](Threshold.lean) proves the planned counting argument. If I(d) ≥ 99B or C(d) ≥ 40B, every cut 0 through d is good. The bound B can be replaced by any upper bound on the number of sites read. If all scores up to d are at most 2X then

> H(d,T) ≤ (49/50)ᵈ T + 49X + 350.

Either I(d) > 49X + 350 or C(d) > 20X + 140 now gives d ≤ log(T)/log(50/49). One can always take X = F. On the measured inner halves X = 0 works. A successful test on a shorter prefix can still bound a comparable later radius.

For the literal blank walk, the following statements are equivalent in Lean.

1. R(T) = O(log T).
2. [Broad](Witness.lean). For some fixed positive integer k, C(⌊R/k⌋) ≥ 40B at every sufficiently large first record. This allows k to vary between candidate proofs. The specific half-radius test is stronger than required.
3. [Often](Witness.lean). At every sufficiently large first record, some earlier or current prefix satisfies the score and count test at a depth d with R ≤ k(d+1) for a fixed k.
4. The [positive density of good cuts](../llrrl/study/Density.lean) and, equivalently, the [M5 layer condition](../llrrl-layers/src/LayerTest.lean) for phase one. See [Link.lean](Link.lean).
5. [BoundedGaps](Sweep.lean). Fix positive integers k and w and a threshold b. For every r > b with r+w reached, and each j with k(j+w) ≤ r, at least one cut in [j,j+w) is good at some time when the running radius belongs to [r,r+w). The constants must work for all such windows.

For necessity, a missing crossing threshold bounds T above by 1400(R+1)²(28/3)^(d+1) using the M5 diagonal estimate. [Range.lean](Range.lean) absorbs the logarithm of the area for sufficiently shallow cuts. In the reverse direction [sweep](Sweep.lean) selects increasing cut blocks and **decreasing** radius intervals. Passing to an earlier horizon cannot increase a visit count. This preserves the contraction even when the successful cuts never occur together. If b + 695 + (k+2)nw ≤ R(T), then n ≤ log(T)/log(99/98).

### What remains to prove

[Approach.lean](Approach.lean) spells out the contrapositive of the window argument. If the upper bound fails, then for every choice of k,w,b there is a window as above in which **every** cut fails at **every** time in that radius interval. Throughout it, H < 99F and

> 2H + 198(H − I) < 99S, and Aₘ(p,u) + 40(H − I) < 20S

for every earlier prefix u and every square with j′+m < ‖p‖∞, where j′ is the cut being tested. A single violation of the second strict inequality pays for that cut. HistoryTest uses the current first landing as centre. We prove only sufficiency for this test. It would give Θ(log T), exclusion of a translating highway and arbitrarily wide late first-return excursions. No proof forces such a violation uniformly. Finite shell searches with externally supplied entries do not establish how the continuous walk must supply them.

### How far the measured clocks reach

Write N(d,T) for the number of distinct sites counted by I. [Forward.lean](Forward.lean) proves that for any earlier time t ≤ T it suffices for a good cut at T that

> H(d,t) ≥ 95 N(d,T) + 4 N(d,t).

At a previously unread site with n reads by T and c crossings, the clock gives 5c ≤ 2n+2. Integrality yields 495c ≤ 200n+190, including the four small cases n < 4. With a prior read count m the bound is 495c+2m ≤ 200n+198. Sum these bounds and use I(d,T)−I(d,t) ≤ H(d,T)−H(d,t). This pays for possible future changes of colour, including sites that revert to zero.

Inside site radius a, at most (2a+1)²−4d² sites can contribute when d ≤ a. At first arrival at 50 the reads have radius at most 49. The [trillion-move endpoint](../layer-visits/llrrl/terminal.csv) has radius 36. H(23) = 1,371,542 exceeds 952,411, enough for all cuts through 23. H(24) = 731,376 exceeds 724,315, enough for cut 24. At radius 51 the same frozen test needs 762,315 on cut 24 and 742,911 on cut 25. H(25) was 389,286. Neither shortfall predicts a bad cut. Future visits can increase both totals.

## Replay

Use a fresh checkout of this study’s [registered revision](../verification/studies.csv), with Python 3.10+, Git and elan. From this directory run

```sh
python3 -B verify.py
python3 -B check.py
```

The first command checks the archived comparison and prospective arithmetic. To check the [source and data hashes](SHA256SUMS) separately, run `shasum -a 256 -c SHA256SUMS` from this directory. It does not simulate the trillion moves. The second also builds Miller’s pinned development, the earlier local studies and these proofs with Lean 4.37.0. For a clean, already built copy at the specified revision, use `python3 -B check.py --built /path/to/rrrll-finite-starts`. That option uses the checkout’s dependencies and compiled upstream modules. The checker rebuilds local sources in a temporary directory, compares [59 axiom reports](axioms.txt) and replays local modules with leanchecker. The repository’s default build checks a separate library. The Lean theorems import no CSV files or assumptions about a simulation.

[Data provenance and column definitions](data/README.md) · [Evidence checker](verify.py) · [Proof checker](check.py)

The work uses [Josh Miller’s finite-start development](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660) and the [earlier local reflection](../lllrr/), [cut](../llrrl/) and [layer studies](../layer-visits/). Tim McNamara’s [shifted-start analysis](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/PROOF.md) informs the uniform background and payment approach. [Miller licence](../layer-visits/src/MILLER-LICENSE) · [Notice](../layer-visits/src/MILLER-NOTICE) · [Project licence](../../LICENSE)
