# LLRRL and the five uniform phases

**Liam Welsh (lcww1) · 28 December 2026 · Prepared with OpenAI Codex**

[Published baseline](https://github.com/lcww1/turmite-lean/tree/ba3cd0c4813e60fae2bbc3763b9fcbe2d9bc9513/studies/llrrl) · [Inspect the colour assignments](VIEW.html) · [Lean checks](kernel.txt) · [Numerical checks](measurements.txt)

## Main conclusion

We have two routes to logarithmic growth. For LLRRL, one assignment of colour contributions suffices for every required cut at a first arrival. For all five phases, it suffices to find **one** sufficiently busy face layer a fixed fraction of the way out at every sufficiently large distance record. Lean checks both implications. The all-time hypotheses are open for the four shifted starts. Miller’s finite-start proof already settles the unshifted control.

## A common bound, even when a colour test fails

[Uniform.lean](src/Uniform.lean) relates each reflected rule on our blank walker to a north-facing start of Miller’s RRRLL with the same phase at all sites. It proves equality of the maximum site distance R(T), transfers Miller’s logarithmic lower bound and proves the starting parity used by the window estimate. In the all-marked case each nonhome face begins with four marks, hence even parity.

Let B(r,T) be the time **on face layer r itself** before the first T moves, counted at each arrival before the read. Face labels are the atlas upper-right corners of the squares to the left of the incoming heading. The site radius R(T) includes the landing at time T. Let w be the initial Miller weight of each site.

[Collar.lean](src/Collar.lean) proves the following unconditional estimate for all r and T.

    B(r,T) ≤ (49/50)^r T + 19,600 w r + 350

To see why the error is linear in r, surround the layer by the faces within j layers on either side. For j < r this region omits home. The incident sites fit in the difference of two squares, with at most 16 r (j+1) sites. Miller’s window estimate bounds time in the region by 49/50 of the time in the next region plus 49/100 of the starting weight there on incident sites and 7. The affine allowance 392 w r (j+50) + 350 absorbs the cost at each expansion. After r expansions the remaining time is at most T.

Since visits are integers, any layer with **B(r,T) > 19,600 w r + 350** satisfies r ≤ log(T)/log(50/49). [LayerTest.lean](src/LayerTest.lean) proves that if every sufficiently large first site record has such a layer with R ≤ k r for fixed k, the maximum site distance is Θ(log T), the walk has no nonzero translating highway, and the existing deep first-return conclusion holds. The layer can vary. No single exterior colour inequality has to hold. A sufficiently large record with no such layer would defeat this approach at the tested scale.

### Five-phase trials

At 2³² moves the zero-allowance board test failed on 252/256, 289/289 and 256/256 inner-half cuts for LRRLL, RRLLL and RLLLR respectively. A further trial comparing outer-half time with the worst positive exterior score still failed at the final LRRLL and RRLLL records. See [design](src/design.txt) and [results](panels/transfer.csv). These exploratory tests motivated the different one-layer criterion.

We selected r = ceil(R/4) after inspecting those data. We then [fixed the quarter-radius test](src/plan-layers.txt) and ran each rule through 2³⁴ = 17,179,869,184 moves. The first 2³² records and grids matched the initial scans. The five runs reproduced the times, face coordinates and home-tail counts of all 1,940 corresponding first-hit rows in Tim McNamara’s 2²⁸ comparison.

| Reflected rule | Miller word | w | Maximum site radius at 2³² → 2³⁴ | Last failing R | Additional passes |
|---|---|---:|---:|---:|---:|
| LLLRR | RRRLL | 0 | 27 → 29 | 5 | 2/2 |
| LLRRL | RRLLR | 2 | 27 → 30 | 17 | 3/3 |
| LRRLL | RLLRR | 4 | 31 → 34 | 29 | 3/3 |
| RRLLL | LLRRR | 6 | 33 → 35 | 24 | 2/2 |
| RLLLR | LRRRL | 3 | 31 → 32 | 20 | 1/1 |

All 11 additional records passed. The three LLRRL records were already in the published trajectory. The other eight extend our comparison panel. These are dependent observations on deterministic walks. The smallest additional ratio was at RRLLL radius 34, with 22,694,727 visits to layer 9 against a threshold of 1,058,750. The [raw counts](layers.csv) include every early miss. The column labelled prospective indicates T > 2³², including the three previously known LLRRL records.

The most useful challenge is LRRLL. At R = 31 its quarter-layer count was only 777,385 against 627,550. First determine whether long gaps between visits to the selected layer can allow several new records. A more robust target is the best layer anywhere in the interval from one quarter to one half of R. Lean permits that choice.

## The LLRRL continuation

The physical CPU walk continued from the published 2³⁶ endpoint to **2³⁸ = 274,877,906,944 moves**. Its final position was (0,−6) facing north. We observed two more first site records.

| R | First move | Atlas landing | Full score | Score at d = 16 | Visits at r = 9 |
|---|---:|---|---:|---:|---:|
| 33 | 101,523,242,158 | (−3,−33) | −3,646 | −2,682 | 413,777,167 |
| 34 | 186,701,292,427 | (−34,7) | −4,029 | −2,931 | 760,952,326 |

Layer 9 requires over 353,150 visits. All 306 inner-half cuts at all 34 first site records have strictly negative scores. Across all prefixes, the largest exterior scores after a crossing were still −13 for both ways of counting reads. Individual-ring strict failures extend to ring 15. Relaxed failures remain confined to rings 1–4. Rings 5–26 have passed throughout and have reached the permanent threshold. Rings 25 and 26 reached it at moves 72,740,336,228 and 141,288,897,014. Ring 27 has 20,624 of the required 20,988 reads. The first visit to a site and the first crossing of a face layer are separate events.

[Record boards](expansion/boards.csv) · [Face visits](expansion/visits.csv) · [Ring events](expansion/events.csv) · [All-prefix exterior extrema](expansion/tails.csv)

### A small counterexample to two hops

At a site record R let q = ceil(R/2). The atlas ring number of a site (x,y) is the largest absolute value of x, x+1, y and y+1. This site ring differs from a face layer. Colour 4 needs two units, and colours 1, 2 and 3 provide 2, 4 and 1 respectively. A payment from y to x is allowed when

    ring(y) ≥ min(ring(x),q).

This ensures that for every tested cut d < q, any positive contribution in the exterior gets its payment from the same exterior. Within the outer region the sources can be farther in. Each unit can be used only once. [Payments.lean](src/Payments.lean) proves that any such allocation makes all the required exterior sums nonpositive and that the all-record version would finish the logarithmic proof. The theorem itself imposes no bound on distance.

One hop joins distinct sites that share an accessible face. A matching without the radial constraint worked within two hops on all 34 records. Requiring the source to be at least as far out everywhere failed within two hops on records 17, 19 and 34. The capped rule above resolved the first two. It passed the first 33 records within two hops. **The next record refuted that prediction.**

Here is the complete local witness at R = 34. Rows run from y = 5 down to y = 1 and columns from x = −1 to x = 3.

    20440
    04400
    44400
    32120
    13204

The central site (1,3) is colour 4 on ring 4. All 14 eligible neighbours within two hops have colour 0 or 4. They supply nothing. The seven nearby sites that could pay are all too far inward. The three-hop assignment uses both units at (−2,3), a colour-1 site of ring 4. [Patch.lean](src/Patch.lean) proves for **any** board with this patch at radius 34 that a qualifying allocation must use a source outside the two-hop neighbourhood of the centre. The appearance of the patch at the stated time is a numerical observation. The Lean file uses Miller coordinates for the focus (−1,−3) and reflects the colours back to the atlas.

Across the 34 boards, 19,430 units were assigned and individually checked. Three hops sufficed, with the third hop needed at record 34. No claim is made that a fixed distance always suffices. Tim’s matching argument allowed payment across a cut and enlarged the region to account for it. This counterexample concerns the extra radial requirement at a site record. It does not contradict Tim’s result for his own test.

[All assignments](matching/payments.csv) · [Unpaid demand and distances](matching/matching.csv) · [Deficient sets](matching/hall.csv)

### Verification and scope

Two Metal passes replayed 1,048,576 consecutive blocks of 262,144 moves each from the blank start. Each pass matched the complete CPU board, site and heading at every intermediate boundary and at the endpoint. First arrivals, threshold times and first failures were refined on CPU inside the relevant blocks. The full series agrees with the published early tables. The five-rule panels were separate scalar CPU replays. The offline checker independently computes distances from the incident face labels and checks all unit slots, deficient sets and board sums. An early version of the offline check assumed no pre-turn visits on face R before a site record R. RRLLL and RLLLR showed why this was wrong. The corrected check preserves the last exterior count and checks the full histogram where available. No trajectory was changed.

The separate mathematical checks used Lean 4.37.0 and the Miller and Welsh pins in the published baseline. We rebuilt the local library and rechecked the earlier bridge and the new modules, including a separate kernel replay of the patch proof. All 21 new axiom reports contain only propext, Classical.choice and Quot.sound. The numerical trajectories are outside the Lean kernel.

## Reproduction

From a copy of this directory, verify the archived data with Python 3.10 or newer. The optional proof rebuild needs Git, elan, network access and space for Mathlib.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B src/verify.py .
python3 -B src/rebuild.py
```

For a fresh trajectory run, use `bash src/replay.sh NEW_OUTPUT BASELINE` on Apple Silicon with clang++, Metal and macmon. BASELINE points to `studies/llrrl` at the linked published revision. Allow 16 GiB of temporary space. The wrapper assembles the individual commands used here. We reused the validated 2³⁶ block files and an already replayed Miller checkout. The fresh wrapper regenerates the early block chain. Use `python3 -B src/transfer.py prospective PATH_TO_TIM_RESULTS` from a writable copy to repeat the original face-row comparison. Download VIEW.html to inspect the assignments offline. GitHub displays its source. The relative links work from a local checkout.

## Credit and next steps

- [Josh Miller’s Wander proof](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660) supplies the model, lower bound, site clock and window theorem. [MIT notice](src/MILLER-LICENSE) · [AI provenance under Miller’s direction](src/MILLER-NOTICE)
- [Tim McNamara’s shifted starts](https://github.com/timClicks/turmite-autoresearch/tree/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts) supply the off-face observation, the expanding-ball argument, matching idea, weights and baseline data. The present bound expands an entire layer, and the allocation enforces all inner-half cuts simultaneously.
- [Liam Welsh’s Lean walker and earlier LLRRL work](https://github.com/lcww1/turmite-lean/tree/ba3cd0c4813e60fae2bbc3763b9fcbe2d9bc9513/studies/llrrl) supply the physical semantics, finite boxes, return results and board criterion. [Licence](src/TURMITELEAN-LICENSE)

The next target is the one-layer lower bound on visits, especially for LRRLL. For LLRRL, measure the total shortage at bounded distance as well as the first failure. The published board proof permits some positive score, so a small uniform unpaid amount could suffice even if a fixed short matching eventually fails.
