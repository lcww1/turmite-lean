# A parity theorem for two clockwise LRRRL squares

**Liam Welsh (lcww1) · 1 January 2027 · Lean 4.34.1**

Two clockwise squares sharing one corner cannot generally attain the [six-skip bound](../lrrrl-six-skips/README.md) simultaneously. For example, at 16 visits per vertex the least combined number of skips is **20**. At 21 visits it is **28**.

## Statement

Label the two directed circuits 01230 and 04560.

        1 → 2
        ↑   ↓
    6 → 0 ← 3
    ↑   ↓
    5 ← 4

Start each site fresh under the repeated word LRRRL. A visit includes its arrival and departure. A **skip on a face** is a visit to one of its vertices that uses neither incident edge of that face. In particular a right turn at 0 passes on one face and skips the other. Write Q for the sum of the two face skip counts.

A schedule starts by an exterior arrival and ends by an exterior departure. Between these events every step within the patch is forced. After a departure to the exterior allow arbitrary re-entry at one of the six outer vertices. Each of them has one exterior incoming edge. No exterior arrival at 0 is possible.

Let k ≥ 2. Each vertex i receives 5kᵢ + 1 visits, with k₀ = k. Assume

- k₂ + k₅ = 2k,
- k₁ + k₃ + k₄ + k₆ = 4k.

Thus the opposite pair and the four side vertices each have the same average visit count as the centre.

| k | Least Q over these schedules |
|---|---:|
| Odd | 6k + 2 |
| Even | 6k + 4 |

The lower bound holds for every distribution satisfying the two averages. For every k the minimum is attained with **equal** visit counts at all seven vertices. This does not require attainment for each unequal distribution.

[Parity.lean](Parity.lean) proves both assertions as `Parity.parity`. The theorem is about this local free-excursion model. A square-grid ant turning a quarter turn on every visit has fixed departure axes at each site, by checkerboard parity. Restricting a trajectory to a patch of this orientation gives a local schedule when the start, end and freshness hypotheses hold. This geometric observation is outside the Lean formalisation. An optimal schedule need not extend to an actual exterior trajectory. The result leaves open both highway existence and the logarithmic upper bound.

## Why the search is finite

Let D count skips at 2 and 5 together. At a vertex of a face, the sum of the incident edge counts is 8kᵢ + 1 − 2qᵢ, where qᵢ counts its skips on this face. This follows by counting one edge per left turn and two per right pass. Alternating around each face cancels the edge counts. The correction terms cancel between faces by the two average conditions. The 3k right turns at 0 each skip one face. Consequently

**Q = 6k + 2D.**

For each face count the left turns at its three vertices other than the opposite vertex, and subtract twice the number of right passes at its opposite vertex. Let P be the sum over both faces. A left turn at 0 contributes twice. At the required finish the counted left turns total 12k + 6 and the opposite passes total 6k − D. Hence **P = 6 + 2D**.

A **group** consists of the consecutive patch visits from one exterior arrival to the next exit. P is nondecreasing at group boundaries. To see this, consider a single face. The parity of the number of its phase-zero vertices records whether the current edge belongs to it. Each left turn toggles both, including a transfer at 0. A run starting on that circuit at phase zero therefore meets another phase-zero vertex before returning. A start at phase four leaves phase zero waiting at its own vertex. The run has at most four steps. Each opposite pass has two left-turn endpoints elsewhere on its face, paying for that pass. This also explains the fuel bound in the model. A transfer through 0 can return to 0 only after entering the new circuit at phase four. The next transfer then uses phase zero and must stop elsewhere. A group uses at most 3 + 4 + 3 steps, or eleven visits.

[Model.lean](Model.lean) represents free boundaries by seven base-five digits. A wrap is the advance from phase four to phase zero. The tally counts wraps at every site, both skip statistics, and P. The kernel checks every group from every phase vector satisfying the two face parities. It checks termination, nonnegative group charge, preservation of the parities and two accounting identities including partial-period corrections. [Accounting.lean](Accounting.lean) telescopes the identities by induction. In particular, fuel failure is excluded on reachable paths.

Any violation would have D ≤ 1 and P ≤ 8 throughout the free boundaries. Keep only the phases, P, D, the class of the central wrap count (zero, odd or positive even), and H, the combined opposite wrap count minus twice the central wrap count modulo six. H must finish at zero.

[Masks.lean](Masks.lean) supplies a candidate set of these states. Each phase vector has a mask with 324 positions indexed by

    ((P × 2 + D) × 3 + central class) × 6 + H.

The phase number has site 0 as its least significant base-five digit. Its ten-bit dictionary index selects a mask. [Rules.lean](Rules.lean) groups transitions by their index displacement. [Sound.lean](Sound.lean) checks that each rule covers every required source bit and proves that the shifted mask test implies inclusion of the destination bit. [Lower.lean](Lower.lean) uses closure and induction on arbitrary paths. The initial bit is present. At seven final phases equal to one and H = 0 the following three bits are absent.

| P | D | Central class |
|---:|---:|---|
| 6 | 0 | Odd |
| 6 | 0 | Positive even |
| 8 | 1 | Positive even |

This excludes D = 0 for positive k and D = 1 for positive even k.

## Attainment

[Upper.lean](Upper.lean) records exterior entry sites for seven templates. Lean computes all intervening visits. For k = 2, 3, 4 it checks individual schedules. For j = 5, 6, 7, 8 it checks a prefix, a repeatable middle and a suffix. The middle begins and ends at the same free phase vector and adds twenty visits per vertex and 24 combined skips. Repeating it m times gives k = j + 4m. Induction proves the upper bound for all k ≥ 2.

## Verification

From the repository root with Python 3 and the repository Lean toolchain installed, run

~~~sh
sh studies/lrrrl-parity/verify.sh
~~~

This runs a separate Lake build in a temporary directory. It defaults to four worker threads. Set LEAN_NUM_THREADS to adjust concurrency. The only Lean library dependency is Std. The build is computationally substantial. [generate.py](generate.py) splits the 78,125 phase vectors into 625 intervals and emits the Lean proof joining them. The kernel verifies the intervals, their coverage, the transition rules, the candidate invariant and the witnesses. No trust in Python or the certificate search is required. The final file prints the theorem's axioms.

This is a standalone study with no Truchet reconstruction hypotheses. Codex implemented the formalisation. Claude Code and Antigravity (agy) assisted with mathematical review.
