# How the fifth visit rules out a pair of squares

**LRRRL · Liam Welsh · Lean 4.34.1 · 1 January 2027**

Take a clockwise square and mark one corner. Look only at visits 5, 10, 15, … to that corner. Count a visit when the ant arrives along the incoming edge of the square. Let I be the number counted.

**If any counted visit is followed by another multiple of five at that corner, there is an exact minimum number of skips on the whole square.** The later multiple need not be internal. No equality or average condition on the four visit counts is needed.

| Allowed final histories | Minimum skips for fixed I ≥ 1 |
|---|---:|
| Any final phases | max(6, 2I + 3) |
| All four visit counts congruent to 1 modulo 5 | max(8, 2I + 4) |

For instance, a square with six skips and all final phases one must receive every multiple of five except possibly the last from outside. If two such squares touch at the marked corner and that corner has at least ten visits, **neither square can supply the fifth arrival**. But their two incoming edges exhaust the possibilities.

The minima describe the free-excursion model below, over all allowed counts. They do not assert that each fixed vector of counts attains the minimum. Lean proves both lower bounds and both infinite families of witnesses.

## 1 · A complete local history

Label the clockwise circuit 0 → 1 → 2 → 3 → 0. At each corner, start with the first letter of LRRRL and repeat cyclically. Each visit includes both arrival and departure. Right turns preserve membership of the edge in this face. Left turns toggle membership. A **skip** is a right turn using neither edge of the square.

Start with an exterior arrival and end with an exterior departure. Each internal step forces the next visit. After an exterior departure, allow any exterior re-entry. The visits between entry and exit form a group. A real trajectory with fixed departure axes and complete fresh histories restricts to such a schedule. Allowing the exterior freedom makes impossibility useful even though a witness might fail to extend to a real trajectory.

Write nᵢ for visit counts, eᵢ for steps from i to i+1 modulo four, qᵢ for skips at i, and Q for their sum. Set

- Lᵢ = 2⌊nᵢ/5⌋ + 1 if the remainder is positive, and 2⌊nᵢ/5⌋ otherwise.
- G = (L₀ + L₁ + L₂ + L₃)/2.
- Mᵢ = G − eᵢ.
- 2qᵢ = 2nᵢ − Lᵢ − eᵢ₋₁ − eᵢ.

Each non-skip group has two left turns, so G counts these groups. At a free boundary an even number of vertices are in phase zero. Each non-skip group toggles this status twice. A start at phase zero encounters another phase-zero corner before return. A start at phase four resets its own corner, stopping the group by the return at latest. Thus a group crosses at most four edges, each at most once. **Mᵢ counts non-skip groups that miss edge i.** The skip formula follows because a left turn uses one internal edge and a right pass uses two.

Let k = ⌊n₀/5⌋. If 5j is the first internally entered multiple of five at corner 0, write A = k − j + 1. Set A = 0 when I = 0. Thus A ≥ 2 is exactly the hypothesis in the opening statement. When k = 3, A = 3 means visit 5 was internal and A ≤ 1 means visits 5 and 10 were both external.

## 2 · Three edge tests

The number of traversals of each edge supplies three more tests.

    X = 3M₀ + 4M₂
    Y = 2M₀ + 2Q + q₀ + 3(q₁ + q₃)
    Z = 3M₀ + 2M₁ + 2M₂

| Condition | Any final phases | All final phases one |
|---|---:|---:|
| A ≥ 2 | X ≥ 12 | X ≥ 23 |
| A ≥ 3 | Y ≥ 19 | Y ≥ 26 |
| I ≥ 2 | Z ≥ 14 | Z ≥ 26 |

The three constants in the last column are individually sharp. There is one particularly useful intermediate case. **At final phases (1,1,1,2), A ≥ 2 requires X ≥ 20.** The 2 is on the predecessor of the marked corner.

For two clockwise faces touching at 0 each multiple of five must enter from exactly one face. So

    I₁ + I₂ = k,      max(A₁,A₂) = k.

These are necessary conditions. The second follows because one face supplies visit 5 when k is positive. If k ≥ 2 and both faces have at least six skips, their combined number of skips is at least max(14, 2k + 8) when both finish at phase one. Indeed one has A ≥ 2, and each face with A ≤ 1 has I ≤ 1, so six skips suffice for its individual lower estimate 2I + 4. This needs no average hypothesis from the [earlier parity theorem](../lrrrl-parity/README.md). See also the [six-skip theorem](../lrrrl-six-skips/README.md).

### Two examples

Here n and e are in circuit order. Every row has Q = 8 and k = 3.

| Pair | n | e | Test | Consequence |
|---|---|---|---|---|
| First | 16,11,11,11 | 7,8,9,6 | X = 20 | A ≤ 1 |
| Same pair | 16,11,16,11 | 9,8,7,10 | Y = 25 | A ≤ 2 |
| Second | 16,11,16,11 | 7,10,9,8 | Z = 25 | I ≤ 1 |
| Same pair | 16,11,11,11 | 9,6,7,8 | X = 22 | A ≤ 1 |

In the first pair neither face supplies visit 5. In the second pair each face can supply at most one of visits 5, 10 and 15. This recovers both obstructions by arithmetic on the edge counts.

## 3 · Proof and sharpness

The phase vector has four base-five digits. For each vector track min(A,3) and min(I,2). The graph has 2,118 reachable states. A complete group can cross a multiple of five at corner 0 at most once. Increase I exactly on an internal crossing. Increase A at that crossing and at every later crossing, internal or external.

For each of Q, Q − 2I, X, Y and Z, assign an integer to each reachable state. Start at zero and require

    value(next) ≤ value(current) + cost of the group.

Induction bounds the terminal value above by the accumulated cost. The cost for Q − 2I uses **every** crossing counted in I, even after the state counter saturates. The stored potential is shifted up by eight. Zero in the packed row identifies an omitted state. Lean verifies initialisation, closure, termination and all transition inequalities for each represented row and entry. It checks the terminal thresholds over all relevant states. Python supplies candidate values. The kernel checks their sufficiency independently of the generator.

The witnesses below are strings of exterior entry corners, one digit per group. Every intervening step is forced.

| Final phases | I | Entry string |
|---|---:|---|
| Unrestricted | 1 | 0000300000 |
| Unrestricted | ≥ 2 | 30002122 · (231011) repeated I−2 times · 2003 |
| All one | 1 | 0000113000000 |
| All one | 2 | 0000320003333 |
| All one | ≥ 3 | 30002122 · (231011) repeated I−3 times · 213122200033 |

The prefix leaves phases (1,1,4,3) with I = A = 1 and Q = 5. The six-group repeat restores those phases, adding one internal multiple and two skips. The respective suffixes give the claimed minima. Lean proves the repetition by induction.

## 4 · Formal scope and verification

From the repository root with Lean 4.34.1, Lake and Python 3 installed, run

~~~sh
sh studies/lrrrl-fifth/verify.sh
~~~

The script regenerates and compares the certificate and interval proofs, then builds in a temporary directory. The only Lean library dependency is Std. The build prints the axioms of the main results. The union of the lists is propext, Classical.choice and Quot.sound.

- [Model.lean](Model.lean) defines the local group semantics. [Checked.lean](Checked.lean) verifies the transitions against [Table.lean](Table.lean) by kernel reduction.
- [Fifth.lean](Fifth.lean) proves the phase-one bounds and the potential invariant for arbitrary paths. [Witness.lean](Witness.lean) proves sharpness by induction and checks the edge constants.
- [Pair.lean](Pair.lean) proves the pair tests assuming the two covering identities. [Other.lean](Other.lean) proves the unrestricted bounds, the corresponding skip witnesses and the mixed-phase pair exclusion.

The geometric restriction of an ant trajectory to this model, recovery of the statistics from visit and edge counts, and derivation of the covering identities are arguments in this note outside Lean. This standalone study makes no assumption about Truchet reconstruction. It leaves highway existence and logarithmic growth open.

Codex implemented the formalisation. Claude Code and Antigravity (agy) assisted with mathematical review.
