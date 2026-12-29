> This note describes the initial proof and six-trillion scan. [Later results](LLRRL.md) extend the proof and include the twelve-trillion walk. The interactive viewer shows the most recent proved range.

# Why six LLRRL trips needed three heights

**Liam Welsh (lcww1) · 29 December 2026 · Prepared with OpenAI Codex**

[Explore all 16 moves](SIX.html) · [Lean conclusions](src/AllSeven.lean) · [Old trips](src/OldTrips.lean) · [Numbers](evidence/events.csv) · [Axiom reports](src/axioms.txt)

## What is settled

For the literal blank LLRRL walk, both whole-exterior count bounds hold at **every height through move 142,867**. The local three-height comparisons hold for **every time at starting heights 1 through 7**. The preceding study proved heights 1–3. This study adds 4–7 and classifies exactly when a third height is needed in those four groups. No long-run output or assumed recurrence enters the Lean proofs.

At heights 4–7, the one-height and two-height comparisons both fail in just two intervals. Their start and end moves are inclusive. These are failures of shorter sufficient tests. Both original inequalities hold throughout both intervals.

| Test | Start height | Both shorter tests fail | Length | Trips with activations | Tightest three-height margin |
|---|---:|---:|---:|---|---|
| A | 5 | 5,336–5,539 | 204 | 327 | 0 on 5,340–5,359 |
| B | 7 | 46,098–62,240 | 16,143 | 2,648, 2,672, 2,952, 3,233, 3,401 | 5 on 51,809–52,703 |

The six trip numbers identify **when new faces appeared**, not the full duration of the shortfalls. The intervals touch 10 and 878 home-trip numbers respectively. [Events for A](src/Band5x0.lean) · [Events for B](src/Band7x1.lean) · [All six trips](evidence/six-trips.csv) · [Minimum margins and recoveries](src/Rescue.lean)

## The clock and the two claims

One ant starts north at (0,0) on the unbounded blank square lattice, x east and y north. Move i reads the state at time i−1, turns on the old colour, increments it modulo five, and advances one site. For pre-turn heading h the current face is (x + [h south or west], y + [h east or south]). Its height is the largest absolute coordinate. A site belongs to the farther of its two incident faces of even coordinate sum. Its shell is that face’s height. Activate the face on the first third read at any of its owned sites. Count each activated face once.

A home trip starts when the current face leaves (0,0). A trip becomes eligible only when the next one starts. It has one peak, the highest face it visited, regardless of repeated climbs. Let F(k) count activated faces in shells strictly beyond k. Let M(k) count eligible home trips reaching at least k. The two proposed bounds at each time and every k ≥ 1 are

* A. F(k) ≤ M(k) + 2.
* B. 2 F(k+1) ≤ M(k).

In a width-w comparison count only trips peaking at k through k+w−1. For A charge one place per face in shells k+1 through k+w. For B charge two per face in shells k+2 through k+w+1. A local allowance of two at k=2 handles the small exception proved in the [previous study](https://github.com/lcww1/turmite-lean/tree/0e7e54be7e522eab6f4281a2ee1067f14f071d10/studies/home-trips). It cannot be spent repeatedly. Lean uses d=k−1 and p=0 for A or p=1 for B.

## What the third height does

At every time in the two shortfalls the third shell is empty. [FrontierCases](src/FrontierCases.lean) proves that the walk cannot skip over such a shell. The first two shells already contain the whole exterior demand. Extending the comparison adds exactly the trips peaking at k+2 and adds no demand. The result is an exact test of whether those trips cover the deficit at width two.

| Critical move | Faces | Trips required | First two heights | Additional trips | Three-height margin | All eligible trips |
|---|---:|---:|---:|---:|---:|---:|
| 5,340 | 19 | 19 | 17 | 2 | 0 | 19 |
| 51,809 | 37 | 74 | 61 | 18 | 5 | 81 |

At move 5,340 the two trips are 291 and 303. At 51,809 the 18 trips peaked at 9. [Their complete identities](evidence/reserves.csv) are certified as equalities of sets by `actual7` and `actual9`, not merely lower counts. [Closing](src/Closing.lean) shows that a new face is necessary to enter a shortfall. A new home departure that makes a previous trip with peak k or k+1 eligible is necessary to leave it. The first interval ends when departure 337 credits trip 336, peak 6. The second ends when departure 3,526 credits trip 3,525, peak 7. At those moves the two-height counts reach 19 and 82 respectively.

### How much earlier history must be available?

At move 51,809 the newly activated face is (−10,−4). The ant first read its site (−10,−4) on move 38,673, trip 2,229. Miller’s reflected site is (10,4), and his pixel starts at one. Of the 18 height-9 trips, 11 predate trip 2,229, one is that trip, and six come later.

| Pool for choosing 74 distinct trips | Available | At least this many height-9 trips strictly before 2,229 | At least this many at or before 2,229 |
|---|---:|---:|---:|
| Peaks 7–9 | 79 | 6 | 7 |
| All peaks ≥ 7 | 81 | 4 | 5 |

For example, excluding the 11 strictly earlier trips leaves only 70 in the full pool of 81. Reaching 74 needs four back. All four minima are attained by sets of the required size. [The theorem](src/OldTrips.lean) concerns aggregate selection. It does not assign particular trips to particular faces, and does not establish a minimum amount of physical computer memory.

## What remains open

There is no proof here that either original bound holds indefinitely at all heights. [Adjacent](src/Adjacent.lean) gives a narrower sufficient test. At starting heights of at least 8, consider only new activations in the first two shells while the first comparison falls short and the pair is below its permanent threshold. If the trips peaking at k+1 can cover their own shell and the shortfall at k, no third height is needed. It suffices to establish this uniformly for one fixed test. [AllSeven](src/AllSeven.lean) derives the corresponding global bound, unbounded home departures and Θ(log t) growth under that hypothesis. Failure of the two-height criterion would leave the global claim open.

In a retrospective scan of the six-trillion record, A required this comparison at 23 activations and B at 54. All passed, with smallest spare margins of four at move 500,543 and three at move 1,531,790 respectively, both at k=12. [Scan](evidence/historical/adjacent.csv). The scanner counts exact heights conservatively and does not use the last observed trip. These are finite computational checks.

## Verification

The [counter](src/TripReplay.lean) proves by induction that the cumulative counts equal the formal sets of earlier trips. [Checkpoint transitions](src/Passage.lean) start from the literal walk, with every transition checked by the Lean kernel. Python proposes snapshots, never axioms. Monotonicity on [closed intervals](src/Intervals.lean) covers the times in between. Finite shell capacity permits a permanent stop. [Prefix](src/Prefix.lean) bounds all higher shells simultaneously, including unvisited ones. [Order](src/order) lists the new modules.

For a short independent replay run these from the extracted study directory with Python 3.11 or later and assertions enabled.

```sh
python3 -B src/six.py
python3 -B src/golly.py
python3 -B src/view.py
```

The first checks all 142,867 moves directly against the four CSV tables. The second checks 41 endpoint fingerprints. [Golly 5.0](evidence/earlyGolly.txt) independently matched every pose and nonzero cell, including immediately before and after the 16 activations. Golly does not check historical counters. The third checks the self-contained viewer.

For a full formal replay use an external checkout of the public study. The command rebuilds Miller’s pinned development and all predecessor studies in a temporary directory, then compiles the new modules, checks the axiom reports and runs leanchecker. It takes substantial disk space and time. An already verified Miller checkout can be supplied with `--built /absolute/path`. Full replay is separate from the short Python checks.

```sh
git clone https://github.com/lcww1/turmite-lean.git public
git -C public checkout --detach 0e7e54be7e522eab6f4281a2ee1067f14f071d10
python3 -B src/adjacent.py public/studies/home-trips/evidence/six evidence/historical
python3 -B src/rebuild.py public
```

To regenerate the candidate Lean sources in a scratch copy, use `python3 -B src/certify.py`, then `python3 -B src/certify_bands.py`, `python3 -B src/outer.py` and `python3 -B src/witness.py`. All generated sources needed for verification are already supplied.

Liam Welsh (lcww1) · Prepared with OpenAI Codex. The proof builds on Josh Miller’s RRRLL model at revision `281f753996d91165139c4d9750fe4defdf0fe660`, via the [reflected phase-one bridge](https://github.com/lcww1/turmite-lean/tree/0e7e54be7e522eab6f4281a2ee1067f14f071d10/studies/llrrl), and on questions motivated by Tim McNamara’s [shifted-phase crossing research](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/CONTINUITY.md). See the [project licence](src/TURMITELEAN-LICENSE), [Miller licence](src/MILLER-LICENSE) and [notice](src/MILLER-NOTICE).
