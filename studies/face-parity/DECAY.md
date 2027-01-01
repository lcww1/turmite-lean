# How long does it take a homing ant to reach a new room?

Liam Welsh · 1 January 2027 · [80 literal pairs](decay.csv) · [Verification](#verification)

Josh Miller’s [Homing Ants](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) gives two ways to bound the time an ant spends far from home. His [comparison of the short proof with face parity](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/SHORT-PROOF.md#5-against-liam-welshs-face-parity) suggests keeping the distance to the next mark when counting moves beyond a cut. That removes the additive error. A second argument uses Miller’s main tables and the next two reads of a single site to remove the additive term from the **distance** bound at his stronger rate.

For example, on blank **RRRLL** the second argument lowers the proved upper bound on room distance at a trillion moves from **1,346 to 1,097** using the same rate 44/45. This is a comparison with Miller’s published explicit distance formula. Neither number is a measurement or a claim of optimality.

| Blank-board estimate | Short prices, η < 1 | Main tables, θ < 1 |
|---|---|---|
| Time at home H(T) | ≥ (1−η)T | Miller’s (1−θ)T − 3 |
| Departures at distance ≥ k | ≤ ηᵏT | Miller’s θᵏT + 3/(1−θ) |
| Maximum room distance M(T), T ≥ 1 | ≤ log T / log(1/η) | ≤ log T / log(1/θ) |
| Mirror pairs through length 16 | 80 | 360 |

Both distance bounds have stronger finite-time forms below. The main prices give a better exponential rate on the overlap. The new main-table proof uses a special stopping time, so the two time estimates in its column retain Miller’s constants.

## Conventions

Use the R-first orientation here. Start on the square grid with every site at phase zero. Read, advance the site’s phase modulo the literal word length, turn, then move one unit. The room is the unit face on the right of the incoming edge. R stays in that face. L crosses to its diagonal neighbour. The first room is home. The room labels are translated copies of one another and distance is the maximum absolute coordinate difference between labels. A head coordinate can differ from its room label by one.

Write Vₖ(T) for the number of times **before** moves 1 through T that room distance is at least k. Thus V₀(T) = T and H(T) = T − V₁(T). M(T) includes the arrival after move T. A mirror exchanges letters and sides, preserving every phase. TurmiteLean starts north at the origin and works first in the L-first orientation, so its code uses right turns for crossings. Miller's model allows any initial pose.

Assume a mixed word with an even number of Ls. Pair the Ls in order within the word. Mark a site when it has read an odd number of Ls. Marks are consistent across wraparound. In all schemes an R costs 4 if marked and 0 otherwise. The two prices for L are evaluated **before** reading.

| Charges | First L of pair | Second L |
|---|---:|---:|
| Miller’s shorter argument | 3 | 4 |
| [Welsh’s face reserve](README.md) | 4 | 3 |
| Miller’s main argument | u | u |

For a price schedule let p(v) be the cost of the first v reads of one site. The largest p(v)/v for 1 ≤ v ≤ word length bounds every longer prefix as well, by splitting off full copies. For the main argument this maximum is θ. Here u = 22/9 if the word is **separate**, meaning each pair is adjacent and followed by R, including across wraparound. Otherwise u = 5/2.

For either short schedule the test that the maximum is below one is identical. At the end of pair k write I and O for the R counts inside and outside pairs so far. The cost is 7k + 4I in 2k + I + O reads, so the test is **O > 5k + 3I at each pair end**. Between pairs only zeros are added. Within a pair every charge is at least three, so when its endpoint average is below one, each earlier average inside that pair is smaller. Thus the two maxima agree on the passing class. Call this common value η.

## 1. Pay for entry and keep the reserve

On the reachable checkerboard a crossing toggles one mark and changes occupancy on both incident faces. Thus an occupied non-home face has an odd number of marked corners. This parity argument is used in Miller’s [finite-start proof](https://github.com/josh150/rrrll-finite-starts/blob/281f753996d91165139c4d9750fe4defdf0fe660/PROOF.md). His [prior-work notes](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/README.md#prior-work) also credit Hao Ke.

Use Miller’s distance cuts. For j ≥ 1 keep the face reserve Dⱼ only in rooms at distance at least j. There it counts corners through the first mark in reading order, starting with the current site. Elsewhere Dⱼ is zero. Select each site incident to a reachable room at distance at least j.

For every move, the indicator of departure inside the cut plus the new reserve is at most the old reserve plus the Welsh fee if the site is selected. Inside the cut this follows from the original one-move estimate, and on leaving we may discard the arrival reserve. Outside with no entry both terms on the left vanish. **On entry** the new reserve is at most four. When the crossing erases a mark, the cleared corner is fourth in reading order, and one of the first three must be marked. Thus the crossing itself pays for entry even though the old reserve was zero.

Selection depends only on the site. All reads there count towards Vⱼ₋₁. Summing and keeping the unused site credit gives

> Vⱼ(T) + Dⱼ(T) + sum of selected site balances ≤ η Vⱼ₋₁(T).

A site at phase i has balance ηi − p(i), with surplus discarded at wraparound. The initial balance is zero. Lean uses η = a/d and scales by d. Its [account theorem](../../TurmiteLean/Highways/FaceParity/LocalDecay.lean) allows any finite list of distinct sites and masks unselected sites. The reserve and the balances occur in the **same inequality**.

Drop the nonnegative terms and iterate to get Vₖ(T) ≤ ηᵏT, including the home estimate at k = 1. At any positive distance k the reserve is at least one, so 1 ≤ ηᵏT on a hit by T. Taking logs gives the first distance bound. The exact fractions improve ten of the earlier 21 home coefficients and preserve the other eleven.

## 2. Every crossed layer leaves credit

Stop on first arrival at distance m > 0. The room just entered has no previously crossed corner. Its only mark is the new entry mark, fourth in reading order. Hence **Dⱼ = 4 simultaneously for every 1 ≤ j ≤ m**.

The two incident reachable faces at a site differ in radius by exactly one. Indeed the radius changes by at most one and has opposite parity on the two faces. Each site therefore belongs to a unique interface. The parity of the number of marked sites on interface h equals the indicator of being at distance at least h. A crossing there toggles both. All start at zero.

For the cut at j choose one distinct marked site from each interface j through m. At a marked site the next read costs at least three, so its present balance is at least 3−η by the next prefix inequality. Set i = m−j+1. At this stopping time,

> d(Vⱼ + 4) + (3d−a)i ≤ a Vⱼ₋₁.

Start at Vₘ = 0 and work inward. Define N₀ = 0 and

> Nᵢ = ceil((d(Nᵢ₋₁ + 4) + (3d−a)i)/a).

Any hit of distance m by T requires **T ≥ Nₘ**. Even omitting the site balances gives T ≥ $4\sum_{i=1}^m \eta^{-i}$. This improves finite bounds without changing the exponential base. The idea of keeping credit on distinct interfaces arose while studying records of the unshifted RRRLL ant. No search or hypothesis from that work is used here.

[Record.lean](../../TurmiteLean/Highways/FaceParity/Record.lean) proves the interface parity, simultaneous credit, fresh-room reserve and rounded recurrence. [LocalDecay.lean](../../TurmiteLean/Highways/FaceParity/LocalDecay.lean) constructs the required plan for any literal passing the prefix test with 0 < a < d. [Examples.lean](../../TurmiteLean/Highways/FaceParity/Examples.lean) instantiates both orientations for 80 pairs. Lean certifies the selected ratios as bounds. Exact maxima and enumeration completeness through length 16 are checked separately in Python.

## 3. At Miller’s main prices, stop one move earlier

This argument covers **RRRLL**. Its short ratio is 7/5, so Sections 1 and 2 do not apply. Use Miller’s table estimates instead. His [general](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/proof/AllFollow.lean) and [separate](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/proof/SepFollow.lean) `time_le_paid` lemmas apply at any time, even mid-stay. On blank they bound time in a set of active-colour rooms excluding home by the fees paid inside and on entry, plus 3/2 or 23/9 respectively. Use **b = 23/9** for both.

Let move t+1 first reach distance m > 0. Look at the prefix of **t** moves. The site z about to be read is a corner of the destination. It has never switched rooms, since any earlier crossing there would have visited the destination. It is unmarked. The next read there must be L because R stays in place in the room graph. After that L the site will be marked, so the following read at that site would cost u or 4. These are prices in the site word, independent of whether the site is actually read again.

If z has had v reads, Miller’s prefix bound, valid past wraparound, gives

> p(v) + 2u ≤ p(v+2) ≤ θ(v+2).

Thus **θv − p(v) ≥ B = 2(u−θ) > b**. In particular v is positive. The same site touches every set of rooms at distance at least j for 1 ≤ j ≤ m, because the destination belongs to all those sets.

Each paid read is at a site touching the set. All reads at such sites are made at distance at least j−1. Retain the saving B at z in Miller’s sum over sites, and use nonnegative savings elsewhere. At time t this gives

> Vⱼ + B − b ≤ θ Vⱼ₋₁, and B ≤ θ Vⱼ₋₁.

The second inequality uses nonnegativity of the amount paid. Put P = (B−b)/(1−θ). Then Vⱼ + P ≤ θ(Vⱼ₋₁ + P). Iterate for j = 1 through m−1 and use the second inequality for j = m. Since B + θP = b + P, for **M(T) > 0** we obtain

> $b+P \leq \theta^{M(T)}(T-1+P)$.

For T ≥ 1, (T−1+P)/(b+P) ≤ T, giving M(T) ≤ log T / log(1/θ). If M(T) = 0 this last inequality holds directly. For RRRLL, θ = 44/45 and P = 17, hence

> $176/9 \leq (44/45)^{M(T)}(T+16)$ whenever M(T) > 0.

[FirstHit.lean](homing/FirstHit.lean) proves the shifted inequality, the logarithmic bound and the five-letter instance in Miller’s model, with both orientations and arbitrary starting pose. This argument does not give the corresponding all-prefix time inequalities with zero error at θ. Neither proof covers the four cyclic shifts of the blank RRRLL clock. No result here asserts a new highway classification, a return to a specified site or a lower growth bound.

## Verification

The two developments use different Lean versions. Each proof works directly with its own walker. Both retain unused credit.

**TurmiteLean.** From the root of this branch with Lean 4.34.1, run

```sh
lake build
python3 -B studies/face-parity/check.py
python3 -B studies/face-parity/decay.py
python3 -B studies/face-parity/walks.py
```

The two checkers audit the main Lean theorems and run fresh kernel replays. The last script independently walks each of the 360 R-first words for 4,096 steps, checking 1,307 first hits in total. It checks the two trillion-move caps by integer powers. Simulation plays no part in the proof.

**Homing Ants.** Use a separate checkout of [Miller’s package](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) with its own Lean 4.37.0 and pinned Mathlib. Run from this repository, choosing an unused sibling directory.

```sh
git clone https://github.com/josh150/homing-ants.git ../homing-ants
git -C ../homing-ants checkout --detach 676973e9749ace20fe60731800acd8915ff425cd
(cd ../homing-ants && lake exe cache get)
sh studies/face-parity/homing/check.sh ../homing-ants
```

The script builds Solution, compiles the extension, checks the three axiom reports and runs `leanchecker` on FirstHit. The extension imports the proved modules through Main. It does not import the placeholder challenge. Both developments report only `propext`, `Classical.choice` and `Quot.sound` for the audited conclusions.

**Credit.** Josh Miller’s room cuts, price schedules, tables and formal proofs are essential to this work. The second development adapts parts of his site sum and colour restriction under the accompanying [MIT licence](homing/LICENSE) and [notice](homing/NOTICE). His authorship and AI provenance are described in [Homing Ants](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/README.md#credit). The extension was developed with OpenAI Codex under Liam Welsh’s direction. Claude Code and Antigravity (agy) reviewed the arguments. This is AI-assisted work with kernel checks, with no claim of independent human review or priority.
