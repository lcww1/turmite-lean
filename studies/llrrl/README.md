# Can Miller’s logarithmic proof cover LLRRL?

**Liam Welsh (lcww1) · research note · 28 December 2026**

Prepared with OpenAI Codex. [Download the interactive record viewer](REPORT.html) · [Lean statements](study/Board.lean) · [Verification log](results/verification.txt)

**Partly.** The reflection, logarithmic lower bound and local estimate carry over. The remaining problem is an upper bound. We reduced it in Lean to a colour count on the board when the ant first reaches each new distance. All **272** required counts across the first **32** records passed, with room to spare. Proving a uniform bound at arbitrarily large records remains open.

Open the downloaded `REPORT.html` in a browser to inspect any of the 32 first-arrival boards offline. GitHub displays the HTML source. The proof and data links in the viewer work from a local checkout.

## The test to try to prove

Run `LLRRL` from the origin, heading north, all sites colour zero. Turn on the old colour, advance that colour cyclically, then move. In atlas coordinates x increases east and y north. Let R(T) be the greatest Chebyshev distance of the ant from the origin through move T, including the last landing. At the first arrival at a new site radius R, use the board **after** that move and **before** the next read.

1. Give each site (x,y) ring number `r = max(|x|, |x+1|, |y|, |y+1|)`. This uses the two incident faces. The offset is part of the convention.
2. For each integer d ≥ 0 with 2d < R, keep only sites with r > d. These are the exterior of that cut. One can use just the square [−R,R]², since all other colours are zero.
3. Sum the contributions of the current atlas colours to get S.

| Atlas colour | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Contribution to S | 0 | −2 | −4 | −1 | +2 |

**Sufficient conjecture.** There is one natural number b such that **99 S ≤ R + b** at every such record and cut. The viewer uses b = 0. Even a counterexample to b = 0 would leave the theorem with a fixed larger b available. A finite number of exceptions can always be absorbed.

[`board_conclusion`](study/Board.lean) proves that this conjecture implies all three conclusions below for the blank walk.

- R(T) is Θ(log T).
- There is no eventual translational highway of nonzero drift in the atlas sense.
- The earlier `DeepRead` conclusion holds. There are arbitrarily late first returns to a site outside any prescribed finite set, with a nonzero colour read, arbitrarily large waiting time and an excursion outside any prescribed finite set of offsets. The base site may vary. This does not assert returns to the origin.

The colour score is useful because a record board alone is enough to check the proposed inequality. No per-site visit counters, return history or highway detector are needed. The record time still has to be established by following the trajectory.

## What Lean establishes

### Why the finite-start upper bound stops here

Reflecting `LLRRL` gives `RRLLR`. In Josh Miller’s `RRRLL` this means **phase one at every site**. Miller uses east/south coordinates. Combining east–west reflection with the axis conversion sends (x,y) to (−x,−y), swaps east and west headings and preserves north and south. Local colour is (absolute phase + 4) mod 5. There is no time offset. [PhaseOne.lean](study/PhaseOne.lean) proves this relation for the entire evolving board, equality of radii and failure of the finite-start premise. The earlier `LLLRR` bridge used phase zero.

Miller’s general lower estimate still gives R(T) ≥ c log T eventually for **every** c < 1/log(28/3), using natural logarithms. His local window estimate also survives. At phase one no edges start marked and the only possible exceptional face is home.

### How the board controls distance

At a fixed time T, write H(d) for the number of pre-turn times on faces of radius at least d among the first T moves. Write I and C for reads and crossing turns on sites of rings r > d. These crossings are left turns in `RRLLR`, hence right turns on local colours 2 and 3 in `LLRRL`. The exterior tables use a one-based index, so CSV column `d` in `prefix.csv`, `layers.csv` and `tails.csv` equals the mathematical cut d **plus one**.

- [`local_time`, `I_le` and `reach`](study/PhaseOne.lean) give 20 H(d+1) ≤ 49 C + 140, I ≤ H(d) and R(T) ≤ d + 1 + H(d).
- [`snapshot_eq`](study/Board.lean) proves S = 5 C − 2 I. This is Miller’s per-site clock summed over the exterior. The table above gives the effect of 0 to 4 reads modulo five. A full cycle contributes zero.
- Call a cut good if 99 C ≤ 40 H(d). Then [`contract`](study/Rings.lean) gives H(d+1) ≤ (98/99) H(d) + 7. On any other cut H can only decrease. With G good cuts below R(T), [`iterate` and `obstruction`](study/Density.lean) imply **G ≤ log(T)/log(99/98) + 695** unconditionally for T ≥ 1. In particular, along a sequence where R/log T tends to infinity, the fraction of good cuts would have to tend to zero.
- At any failed cut, 2 H(d) < 99 S. Consequently **2 R < 2 d + 2 + 99 S**. With the proposed bound, failure is impossible for 2d + b + 2 ≤ R. This gives R ≤ 2 G + b + 2 at first records. Applying it at the first time each maximum was attained covers all later horizons until the next record.

This is a sufficient test. The board need only satisfy a bound on the **sum over the exterior**. The signs of individual rings may cancel. The theorem does not assume monotonicity of the board score in time.

### A second sufficient test on individual rings

For one ring write i for its own reads and c for its own crossings. It has n = 8r − 4 sites. [Rings.lean](study/Rings.lean) proves 5c ≤ 2i + 2n and hence **99c ≤ 40i forever once i ≥ 99n**. The average over sites suffices regardless of how uneven the visits are. Only the first 99n − 1 local reads can ever cause a failure.

It would therefore suffice to establish 99c ≤ 40i before that threshold on rings r ≥ 5 at site records. Even the fixed cutoff can be relaxed. [`outer_conclusion`](study/Checks.lean) permits an unbounded number of inner exceptions if a fixed positive fraction of the outer rings, up to an additive constant, satisfy the test at each record. This route and the board criterion each suffice separately.

## What was measured

One continuous deterministic walk, through **2³⁶ = 68,719,476,736 moves**. The second half followed the [saved test plan](study/holdout.txt). It is a continuation of the same walk, so there is no statistical independence claim.

| Test | Through 2³⁵ | Through 2³⁶ |
|---|---:|---:|
| Maximum site radius | 31 | 32 |
| Largest crossed face radius | 30 | 31 |
| Rings ever violating 5c ≤ 2i | 1–13 | 1–15 |
| Rings ever violating 99c ≤ 40i | 1–4 | 1–4 |
| Rings with no relaxed failure, now past the permanent threshold | 5–23 | 5–24 |
| Maximum 5C − 2I after at least one exterior crossing | −13 | −13 |
| Maximum 5C − 2H(d) after at least one exterior crossing | −13 | −13 |

[Record boards](results/boards.csv) · [Per-ring scores at records](results/site-records.csv) · [First failures and threshold times](results/events.csv) · [All-prefix ring extrema](results/holdout/rings.csv) · [Exterior extrema](results/holdout/tails.csv)

- **First site records.** All 272 inner-half exterior scores were strictly negative. Of the 515 nonempty ring observations, all passed the relaxed test. All 201 still below threshold passed even the exact test. Only ring 1 ever had a positive exact score at a record, with values +1, +3, +3 and +5 at site radii 12, 14, 19 and 32. These were all after its permanent relaxed threshold.
- **Radius 32.** First reached at move **48,764,618,011** at (−32,−3). The full-board score was −3,557. Cut d = 15 scored −2,558. The first face-radius-31 crossing was earlier at move 48,301,457,833. Face records and site records are different events.
- **Every prefix.** At move **23**, ring 1 had six crossings in 14 reads. Its exact score was +2 and its relaxed score +34. Lean checked the counts and all earlier exact comparisons by kernel reduction. The peak at move 28 is later. A single-ring failure does not refute a whole-exterior bound. Both exterior maxima of −13 occurred at T = 9 for cut d = 0. Before the first crossing an exterior score is automatically nonpositive. For r ≥ 5 the largest relaxed score after any crossing was −64, at ring 6, T = 11,132, with 144 crossings in 358 reads.
- **Prospective continuation.** Rings 14 and 15 first violated the stricter condition at moves 56,456,381,187 and 57,938,228,570. Ring 24 reached 18,612 reads at move **36,874,563,648**. Ring 25 finished with 18,366 of 19,404 required reads. It could still fail until another 1,038 reads occur. Ring 32 had 66 reads and zero crossings.
- **Endpoint.** The final site at 2³⁶ was (2,−4), facing north. R is the maximum over the walk.

### Checks and limitations

On the M5 Pro, a serial C++ walk in Miller coordinates tracked all exterior maxima through 2³⁵. It rescans any block whose new crossings could set a record even if the negative read costs were ignored. An early pilot undercounted three expanded reads at radius 27 by omitting an adjacent layer in a block. The corrected scanner includes both the incident radius and the pre-turn face radius plus one. Its full rerun matched Metal on **708** maxima and first times. The pilot is excluded.

A separate CPU walk generated whole-board checkpoints in atlas coordinates every 262,144 moves. Two Metal kernels replayed the blocks with every move included and reduced integer maxima in chronological order. Each full 2³⁶ pass compared **262,143** intermediate successor states and the terminal board and pose with the CPU. The finite arrays have boundary guards. No wrapping or frontier hit occurred. A third scalar implementation checked individual-ring maxima, first times and the board through 2³⁵. For the full run, CPU replay refined the blocks containing new site records, first failures and threshold crossings. [verify.py](study/verify.py) independently sums the saved pixels. The second half does not have a separate serial rescan of all extrema. The large numerical traces are computational evidence outside Lean.

The pinned comparison matched all 50 of Tim’s `RRLLR` exterior maxima at 2³⁰ including times, crossings and read counts, plus time, face coordinates and home-tail counts on 299 first-hit rows. The longer run extends this particular horizon by a factor of 64. Tim’s driven-square construction permits repositioning between inputs. Its quadratic excess cautions against inferring a uniform inequality from local clocks alone. Our proposed bound depends on continuity from a blank board and on stopping at site records.

## Reproducing the study

The files below are relative to this note. The first two commands require no network. The last two rebuild the formal proof and regenerate the numerical evidence respectively. Run each in an appropriate scratch workspace. Keep the original evidence read-only. Use a new output path for every replay.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B study/verify.py
python3 -B study/verify_lean.py
bash study/replay.sh /absolute/path/to/new-run
```

- Lean 4.37.0 via elan, Git, Python 3, network access and enough space for Mathlib are needed for a clean build. The proof driver checks both pinned trees. Here it reused a previously replayed Miller build after checking revision, source hashes and `lake build Growth`. It rebuilt the local library, checked 41 modules and `MillerMirror`, then checked the five study modules with `leanchecker`. All [26 reports](study/axioms.txt) list only `propext`, `Classical.choice` and `Quot.sound`. [Kernel summary](results/kernel.txt)
- Full numerical replay uses clang++, Foundation and Metal on Apple Silicon. Allow 8 GiB of scratch for the run. [replay.sh](study/replay.sh) runs the component commands in order. To compare with Tim’s pinned `results` directory pass `python3 -B study/verify.py results --tim /path/to/2026-12-rrrll-shifts/results`. The third-party CSVs are not bundled.
- `boards.csv` lists rows from north to south with west-to-east colour strings. Preserve leading zeros. `site-records.csv` records only rings with at least one read. `records.csv` and `layers.csv` give the separate face-record series through 2³⁵ in Miller coordinates. Blank maxima mean no crossing yet. In `events.csv` a time of zero means the event has not occurred. The second half’s `block-clocks.csv` uses elapsed steps from the split. The 9,232-byte endpoint files contain four little-endian 32-bit integers (x,y,heading,padding) and the 96×96 colour bytes, x fastest, origin at index (48,48), headings N,E,S,W = 0,1,2,3. `viewer.py` regenerates the standalone HTML from an unpacked writable copy.

## Credit and next question

- [Josh Miller’s Wander project](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660) supplies the formal model, mixed-rule lower bound, site clock, local window theorem and logarithmic estimates. The project documents AI generation under Miller’s direction. [MIT licence](study/MILLER-LICENSE) · [provenance](study/MILLER-NOTICE)
- [Tim McNamara’s phase-shift investigation](https://github.com/timClicks/turmite-autoresearch/tree/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts) supplies the exterior tests, record data, the 99:40 relaxation and the contrast with driven squares. See [matching and weights](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/PROOF.md) and [driven excess](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/DRIVEN_EXCESS.md).
- [Liam Welsh’s earlier reflection and walker](https://github.com/lcww1/turmite-lean/tree/9b4d631c229ab18913abc1131300162fc13b6da5/studies/lllrr) supply the atlas semantics, radius and connection to the return-excursion results. [Licence](study/TURMITELEAN-LICENSE)

The contribution here is the phase-one Lean bridge, disjoint-ring threshold, counting of successful cuts, record-board sufficient condition, and independent numerical extension. No priority claim is made.

**Next proof target.** Only colour 4 gives a positive contribution. For the inner-half cuts, try to charge two units per exterior colour-4 site against the exterior sites of colours 1, 2 and 3, worth 2, 4 and 1 respectively. The proof can tolerate unmatched weight up to (R + b)/99. Investigate what the last continuous approach to a first landing enforces. Any candidate accounting rule should be checked against the four positive ring-1 records and the driven-square counterexample.
