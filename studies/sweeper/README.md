# Exact memory bounds for the two sweepers

**Liam Welsh · 21 December 2026 · research note and Lean proofs**

This study builds on **T.S. McNamara** (Tim, [timClicks](https://github.com/timClicks)), who developed the [five-stage sweeper and its Lean proof](https://github.com/timClicks/turmite-autoresearch/tree/9f933d66bcbdf405a81095a7c95a655773cf95b4/experiments/archive/2026-10-rlrlll-macro-transition/lean) and derived the [leading memory profiles](https://github.com/timClicks/turmite-autoresearch/blob/7ee107391a15b6ab7bdd7b28ebbfd3288c4457c0/experiments/active/2026-12-record-speed/PROOF.md). Here Liam Welsh proves exact formulas and transfers them to the reflected blank walk under explicit finite hypotheses. [Contributions and source credits](ATTRIBUTION.md)

[Explore the cuts](memory.html) · [Proof and assumptions](PROOF.md) · [Reproduce the results](REPLAY.md) · [Lean statements](lean/MainProof.lean) · [Final transfer](lean/LastCarry.lean)

To check the proofs from the repository root with Python 3 and Lean 4.35.0, run `(cd studies/sweeper/lean && sh build.sh)`. The first build downloads McNamara’s pinned sources and checks their SHA-256 digests. [Offline builds and full replay](REPLAY.md)

**Lean now proves all three formulas from the walk itself.** Every cycle from 60 onward has the stated extrema for the number of live writes and their distance from the ant. The longest gap is determined at every cut. This is unconditional for Tim McNamara’s prepared seed. The blank walk uses the finite replay checks described below.

| Evidence for the initial state | Conclusion proved in Lean |
|---|---|
| Prepared seed as defined | All three formulas from cycle 60 |
| Blank half-plane entrance alone | Exact count and radius extrema from cycle 107. Gap formula from cycle 109, offset 3,395, and every cut thereafter |
| Entrance plus the preceding 241,814 matched events | All three formulas from cycle 60 and exact permanent live-set agreement from prepared cut 1,864 |

At the entrance, **578** live writes have maximum radius **256**. The last of those writes is used at offset **10,434**. At the next cut the maximum gap falls to **7,228**, too short for any remaining write from before the entrance. This is an exact endpoint for those old writes. Both walks may already agree on their ages earlier. [Last crossing and transfer](lean/LastCarry.lean)

## The two clocks

In the blank-start `LRLRRR` walk, set the clock origin to **12,676,236,633**. From that point the observed positions, headings and colours agree with Tim McNamara's prepared `RLRLLL` sweeper after a fixed change of coordinates. The first visit to a cell already coloured in the seed can use a write that our ant really made. In Tim's experiment the same colour was supplied at the start. Those writes must be counted differently.

The seed has **167** first reads of planted nonzero colours. At the last one both ants read 1 at (1540, 956) in atlas coordinates. The blank ant had written there at 12,676,236,452. The prepared ant had never visited it. That one cell accounts for the difference of one in the live counts. Immediately after that read, **every remaining live site has the same age, time to next use and distance in both walks, forever**, subject to the two finite replay checks below.

A cut at time t follows t moves and precedes read t. A nonzero write at a is live if its next read b exists and a < t ≤ b. G is the **whole** gap b − a. R measures Manhattan distance from the current head.

| Quantity | Final unequal cut on prepared clock | Blank and prepared values there | First permanent agreement on blank clock |
|---|---:|---:|---:|
| Position, heading, read | None from clock zero | Match throughout | 12,676,236,633 |
| R, greatest distance | 623 | 33 and 31 | 12,676,237,257 |
| L, live writes | 1,863 | 155 and 154 | 12,676,238,497 |
| G, longest active gap | 1,863 | 2,044 and 1,884 | 12,676,238,497 |
| Complete live records | 1,863 | One extra live record | **12,676,238,497** |

The path comparison starts at the prepared walk's own start. There is no claim about a first appearance of a sweeper in some other phase or frame. The radius can already agree while extra writes remain nearby. [Cut evidence](data/onset.csv) · [All 167 first reads](data/planted-reads.csv)

## A sharper quantitative result

Tim's [December proof, §§7–8](https://github.com/timClicks/turmite-autoresearch/blob/7ee107391a15b6ab7bdd7b28ebbfd3288c4457c0/experiments/active/2026-12-record-speed/PROOF.md) gives square-root growth and leading profiles for the prepared seed. We obtain the following **exact cycle extrema** using his five-stage construction. For cycle n ≥ 60 let q be the remainder after division by three. The rows also apply to the blank walk after the clock shift.

| Phase q | Smallest L | Largest L | Smallest R | Largest R |
|---|---:|---:|---:|---:|
| 0 | 4n + 158 | 8n + 271 | n + 31 | 2n + 66 |
| 1 | 4n + 143 | 8n + 266 | n + 31 | 2n + 63 |
| 2 | 4n + 150 | 8n + 251 | n + 30 | 2n + 62 |

In **cycle 107**, which starts at the previously certified half-plane entrance, L runs from **578 to 1,107** and R from **137 to 276**. The longest gap stays at **10,556 moves**.

In **phase 1**, the longest gap briefly falls from a line of slope 72 to one of slope 48. The interval lasts exactly **167 cuts**, starting 303 moves before cycle end and ending 136 moves before it. Three different links set the maximum during this interval. This 167 is a duration. The number of first reads above counts cells. We have no argument relating the two.

| Phase | Cut offset j in cycle n | Longest gap G |
|---|---|---:|
| 0 | All | 72n + 2,780 |
| 1 | Before 24n + 764 | 72n + 2,708 |
| 1 | 24n + 764 through 24n + 778 | 72n + 2,684 |
| 1 | 24n + 779 through 24n + 881 | 48n + 1,996 |
| 1 | 24n + 882 through 24n + 909 | 48n + 1,836 |
| 1 | 24n + 910 through 24n + 945 | 48n + 1,908 |
| 1 | From 24n + 946 | 72n + 2,924 |
| 2 | All | 72n + 2,852 |

Thus **liminf G/√t = 8√3** and **limsup G/√t = 12√3**. A fixed clock shift leaves these limits unchanged. Counting the live sites measures which currently written colours must survive an erasure. The result places no lower bound on the size of a compressed description.

## A prediction for cycle 1,000

We saved every predicted integer and its [file digest](data/forecast-1000.txt) before launching a separate blank replay to move 12,689,640,015. A second program derived all three measurements directly from the physical departure history, using a segment tree. It matched **75,246 of 75,246 values**, including the precise start, length and depth of the gap dip.

| Cycle 1,000 | Minimum | First offset | Maximum | First offset |
|---|---:|---:|---:|---:|
| Live cells | 4,143 | 25,049 | 8,266 | 20,551 |
| Radius | 1,031 | 10,258 | 2,063 | 20,544 |
| Whole gap | 49,836 | 24,882 | 74,924 | 24,946 |

[Prediction](data/prediction-1000.csv) · [Measured ranges](data/observed-1000.txt) · [Physical trace](data/far.csv.gz)

## Strength of the evidence

* **Kernel proofs.** [MainProof](lean/MainProof.lean) and [LastCarry](lean/LastCarry.lean) collect the results. The former reduction assumptions on the gap and count tables are discharged by constructing new tables from the certified dynamics. No externally generated table is trusted for completeness.
* **Literal replay.** The two finite blank-start hypotheses are checked outside Lean. The exact last unequal radius and the numerical values on the final unequal cuts are replay measurements. The permanent live-set threshold and equality of all three measures from prepared cut 1,864 are Lean theorems under both hypotheses.
* **Independent checks.** The prior interval and slot programs remain as separate checks. They match all 319,138 cuts of cycles 60–150 and the saved cycle-1,000 test. The Golly checks concern three reduced-seed endpoints. The limiting constants quoted above are mathematical consequences of the exact formulas. The formal statements use integer times and measures.
* The [earlier entrance record](https://github.com/lcww1/turmite-field-atlas/tree/8b3bad8f5ebdf4bbe2e66519284086d2a0e702f8/data/short-sweep/exclusions) remains correct. At move 12,676,237,591 the rectangle matched but the required exterior still contained 281,226 extra painted cells. They do not interfere with any of the observed reads before the full half-plane condition holds at 12,676,478,447.

These are extensions of Tim's result. Priority relative to other unpublished work is open.
