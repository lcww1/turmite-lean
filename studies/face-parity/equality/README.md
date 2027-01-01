# Seventy more blank-start highway exclusions

Liam Welsh · 1 January 2027 · [80 literal proofs](BoundaryCases.lean) · [70 additions](Additional-70.csv) · [Replay](#reproduction)

Josh Miller’s [Homing Ants](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) proves logarithmic growth when the maximum average prefix price θ is strictly below one. At **θ = 1**, retaining the unused credit at sites with an odd number of crossings gives a square-root upper bound. That suffices to exclude every eventual nonzero translation of the head positions, including the Atlas definition.

The [Atlas ledger at 6bb08998](https://github.com/lcww1/turmite-highway-atlas/blob/6bb08998e95e84edc54bcc263c8bbe8bc52af1d1/data/coverage/rules.csv) contains 52,126 finite-only rows after the previous 134 exclusions. **70 of those 52,126 now have literal Lean exclusion proofs.** The [roster](theorems.csv) identifies the Lean declaration for each literal. The [comparison](Equality-80.csv) records statuses at that earlier revision.

| Length | θ = 1 | Already excluded | Newly proved |
|---|---:|---:|---:|
| 1–8 | 0 | 0 | 0 |
| 9 | 1 | 0 | 1 |
| 10 | 2 | 1 | 1 |
| 11 | 2 | 0 | 2 |
| 12 | 2 | 1 | 1 |
| 13 | 3 | 0 | 3 |
| 14 | 14 | 1 | 13 |
| 15 | 26 | 0 | 26 |
| 16 | 30 | 7 | 23 |
| **Total** | **80** | **10** | **70** |

All ten overlaps already have even cyclic runs as their proof basis. All 360 mixed pairs with θ < 1 already have exclusions. Thus 430 mixed mirror pairs meet the extended criterion and zero have a recorded highway. These 70 proofs move the Atlas from 4,045 to **4,115 excluded** and from 52,126 to **52,056 finite only**. The 9,364 highway rows remain unchanged.

### Two long searches resolved

| Atlas literal | Miller orientation | Binding prefix | Tim McNamara’s 100-billion-move receipt |
|---|---|---:|---|
| `LLLLLLRLR` | `RRRRRRLRL` | 9 | [78 × 77, budget stop](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highways-unresolved-rules-1e10-1e11/results/h1e11/chunk_28.csv#L10) |
| `LLLLLLRLRL` | `RRRRRRLRLR` | 9 | [61 × 61, budget stop](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highways-unresolved-rules-1e10-1e11/results/h1e11/chunk_20.csv#L12) |

Both source files matched the [Atlas SHA-256 manifest](https://github.com/lcww1/turmite-highway-atlas/blob/6bb08998e95e84edc54bcc263c8bbe8bc52af1d1/data/coverage/evidence/sources.json). The first nine reads at one site cost 0 for six Rs, 5/2 for L, 4 for the R between Ls and 5/2 for L. The total is exactly 9. The extra R in the second word costs zero. These are the only two new rows with a 100-billion-move McNamara long-sweep receipt. Neither proof depends on a search.

## The extension

Use Miller’s blank board, any starting pose and a mixed literal word W with an even number of Ls. Count a room by its northwest corner in his east/south coordinates. Pair successive Ls in the literal order. At pair k’s closing let O and I count the Rs so far outside and inside pairs. All prefixes meet the new test when every closing satisfies

* **General** — O ≥ 3(I + k).
* **Separate** — 9O ≥ 26k when every pair is LL followed by R, including wraparound of that R.

Increasing a prefix by an outside R decreases price minus length. From a pair’s first L to its second the difference increases. Thus it suffices to check the closings. The price at each closing is 2uk + 4I, where u is 5/2 or 22/9 respectively. Through length 16, equality in the separate branch is impossible because 9 would have to divide k. The 80 equality cases all use the general table.

**Claim.** For every time T, let d be the current room distance in the infinity norm. Put b = 3/2 for general words and 23/9 for separate words. If θ ≤ 1, then

> T ≥ (u − 1)d(d + 1)/2 − bd.

Consequently the maximum room distance M(T) through time T satisfies M(T)² ≤ 2T + 9. For the 80 cases the stronger simple inequality is **3M(T)(M(T) − 1) ≤ 4T**. This follows by applying the claim at a time attaining the maximum.

### Why the bound holds

1. **A site with an odd crossing count has credit.** For v reads at a site, let p(v) be Miller’s total price. Even L count preserves the pairing through wraparound. His prefix theorem gives p(v) ≤ v for every v. If the site is ajar, meaning that it has supplied an odd number of Ls, the next price is at least u. Applying the inequality to v + 1 gives v − p(v) ≥ u − 1. The next read need never occur.
2. **Count distinct sites along one axis.** Choose a coordinate with absolute room displacement d. A crossing between room coordinates k − 1 and k uses a site with that coordinate k. Each separating line has an odd total number of crossings, so some site on it is ajar. Different parallel lines require different sites. For 0 ≤ j < d, discard the first j lines from home. Each of the remaining d − j sites touches a room at distance at least j + 1. This counts the far-side room even when the departure was on the near side. The argument works for either sign.
3. **Keep the credit in each cut inequality.** Let Vⱼ count departures at distance at least j among moves 1 through T. Use Miller’s table estimate on the reachable-colour rooms at distance ≥ j + 1. They are uncharged on blank and exclude home. It bounds Vⱼ₊₁ by the paid price plus b. All paid reads are at sites touching this region. Every read of such a site is at distance ≥ j. Grouping by site and retaining the credit above yields

   > Vⱼ − Vⱼ₊₁ ≥ (u − 1)(d − j) − b.

4. **Sum over j from 0 to d − 1.** Each inequality is a separate lower bound on the number of departures in a single layer. These layer counts are disjoint, even though the site sets used to prove the inequalities overlap. The sum of these layer counts is at most T, which proves the claim.
5. **Transfer to positions.** The head is a corner of its room. At all times through T it is within M(T) + 1 of its starting position. If the positions translated by a nonzero lattice vector every p > 0 steps from N onwards, then at T = N + kp one coordinate would differ by at least k from its value at N. This implies k ≤ 2(M(T) + 1), impossible for large k. The [published walker transfer](https://github.com/lcww1/turmite-lean/tree/0cd7bc4133dc38b270885f8316db51aa4316c7a7/studies/face-parity/atlas) identifies the literal Atlas orbit, preserving the initial phase, heading and clock.

The new formal statements concern blank starts. At equality this argument supplies neither a logarithmic upper bound nor a positive limiting home density. No cyclic shift, reduced root or assumption about eventual colour repetition is used.

## What remains outside the proof

In the R-first mirror of each finite-only Atlas rule, 26,119 have odd L count, 25,236 exceed unit price even over the entire cycle, 701 have a cycle average at most one but fail a prefix, and 70 pass at equality. The other orientation starts with L and already exceeds one on the first read whenever the parity test applies. The two computations in [the census](check.py) use pair counts and exact rational prefix prices. These failure categories describe the test, with no dynamical conclusion for the remaining words.

**Dropping the prefix test is unsound.** Checking both orientations, [36 distinct recorded highways](Cycle-controls.csv) pass a full-cycle-only test. One is [LLRLLRLLLLLLLL](https://github.com/lcww1/turmite-highway-atlas/blob/6bb08998e95e84edc54bcc263c8bbe8bc52af1d1/rules/14/LLRLLRLLLLLLLL.md). Its mirror has full average 13/14 and prefix maximum 13/6. The Atlas forward-ray checker reproduced its least period 18, displacement (−1, −1), position onset 38 and full-event onset 55. Its trace agreed byte for byte with the Atlas.

**[The next 19](Closest.csv).** The smallest failed prefix maximum among the remaining finite-only rules is 22/21. Six length-14 words attain it over the full cycle. Another 13 attain it at prefix 14 before their average falls below one. Those comprise seven length-15 and six length-16 words. Each has three LL pairs by read 14, so a uniform L price would have to fall to at most 7/3. A finite-start example prevents this change within the current requirement that each completed entered run pays for itself, with phase-zero R free.

Start at (0,1) facing east in Miller’s coordinates. For any chosen L phase i, set the following eight sites to i and all others to phase zero.

```
(0,1) (1,1) (1,2) (0,3) (−1,3) (−2,2) (−2,1) (−1,1)
```

The first L enters a set of seven rooms. The following stays last 3, 3, 2, 3, 2, 3 and 3 moves. The last move returns to the outside room. Each of the seven rooms initially touches exactly two of the eight sites, so it is uncharged. All 20 departure sites are distinct. The run needs 19 units paid by eight Ls including entry and twelve free Rs. Hence even a phase-specific L price must be at least 19/8 at each chosen phase. Six such prices cost at least 57/4 > 14. The [finite-start checker](ring.py) verifies all 114 choices across the 19 words. This is a limitation of this pricing argument. It makes no claim that the seeded configuration occurs from blank.

A useful next question is whether blank-start constraints or accounting across successive runs can compensate for the excess at prefix 14. The 13 with a passing cycle are the first group to examine because their final R reads restore the deficit. All 19 remain open under this method.

## Verification and provenance

Josh Miller supplied the room model, the tables and the prefix estimates. [Josh’s general table](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/proof/AllFollow.lean#L248) supplies the paid-time bound used by all 80 equality cases. The new proof keeps the credit at every odd-crossing site and sums the resulting layer inequalities. It builds on the [earlier interface-credit argument](https://github.com/lcww1/turmite-lean/blob/0cd7bc4133dc38b270885f8316db51aa4316c7a7/studies/face-parity/DECAY.md) and the Atlas walker transfer. Codex developed the extension for Liam Welsh. Claude Code independently checked the home argument and suggested summing layers. Antigravity (agy) checked the telescoping calculation, raised the distinctness and boundary issues addressed above, and reviewed the pricing obstruction.

The Lean modules prove [line parity](Boundary.lean), [site accounting](Account.lean), [the distance estimate](Growth.lean) and [literal nontranslation](BoundaryCases.lean). This is a statement about the blank word walker and uses no hypothesis from Truchet reconstruction. Each of the 80 literal conclusions has a corresponding price and mirror proof. The roster comparison, the counterexample checks and completeness through length 16 use separate programs. See Miller’s [licence](LICENSE) and [provenance notice](NOTICE). Lean 4.37.0 and leanchecker replayed all six modules. All 167 axiom reports matched the expected list of propext, Classical.choice and Quot.sound. See [the axiom list](axioms.txt).

## Reproduction

Run from the root of this branch with Git, Python 3, Elan and shasum. Use unused sibling paths. The root build uses Lean 4.34.1. The interoperation check uses Miller’s pinned Lean 4.37.0 and Mathlib. It rebuilds the 29 TurmiteLean dependencies, then checks the two bridge modules and four equality modules in a fresh directory.

```sh
set -e
lake build
git clone https://github.com/josh150/homing-ants.git ../homing-ants
git -C ../homing-ants checkout --detach 676973e9749ace20fe60731800acd8915ff425cd
(cd ../homing-ants && lake exe cache get && sh replay.sh)
d=studies/face-parity/equality
python3 -B "$d/replay.py" ../homing-ants
curl -fL https://raw.githubusercontent.com/lcww1/turmite-highway-atlas/6bb08998e95e84edc54bcc263c8bbe8bc52af1d1/data/coverage/rules.csv -o ../atlas-before-equality.csv
python3 -B "$d/check.py" ../atlas-before-equality.csv
python3 -B "$d/ring.py"
```

The census checks the input digest, both orientations of every word, both price tests, the full finite-only audit digest and the generated tables and declarations. It preserves every phase and uses the Atlas status at the pinned revision. The optional `--write` flag regenerates the tables, literal declarations and expected axiom list.

To reproduce the [period-18 control](period18.csv), run the following with a C++17 compiler and a fresh sibling path.

```sh
git clone https://github.com/lcww1/turmite-highway-atlas.git ../atlas-control
git -C ../atlas-control checkout --detach 6bb08998e95e84edc54bcc263c8bbe8bc52af1d1
c++ -std=c++17 -O3 ../atlas-control/tools/replay.cpp -o ../cycle-test
../cycle-test LLRLLRLLLLLLLL 18 -1 -1 55 > ../period18-check.csv
diff -u studies/face-parity/equality/period18.csv ../period18-check.csv
diff -u ../atlas-control/data/traces/LLRLLR.csv ../period18-check.csv
```
