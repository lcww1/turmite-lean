# LLRRL and the first read that could break the bound

**Liam Welsh (lcww1) · 29 December 2026 · Prepared with OpenAI Codex**

[Proof of the pre-read test](proof/src/BeforeRead.lean) · [All 1,960 decisions](evidence/twentyfour/precheck.csv) · [Recovery trace](evidence/recovery.txt) · [Reproduction](REPRODUCE.md)

## Results at a glance

- **Unconditional in Lean**. Both global home-trip inequalities hold at every height at every completed time through **38,724,000 moves** from blank. The previous limit was 12,405,772. The classification of the six exceptional trips now holds for every future time at starting heights 4–17 for A and 4–16 for B.
- **Conditional in Lean**. A failure of either global inequality requires an earlier warning detectable on the board before a particular read, using only three counts of earlier trips and two shell counts. A separate test requires one comparison at the opening of each shell. It would prove recurrence and logarithmic growth with a weaker bound on home trips.
- **Computed through 24 trillion moves**. Neither global inequality failed. After the formal prefix there were 1,960 relevant activations and 21 openings of the next shell. No warning occurred. The two temporary shortfalls on trip 489,180,528 cleared well before the next shell opened.
- **Open**. We do not yet know whether either original inequality holds at every height indefinitely. We have no dynamical proof that every future warning is avoided.

## Clock and claims

The ant starts at (0,0) facing north on a blank board. East and north are positive. A step turns on the old colour in LLRRL, adds one modulo five and moves. A row labelled move u describes the read at completed time u−1. The face before a step is (x + [south or west], y + [east or south]). Its height is its Chebyshev norm. An R switches to the other incident face, an L stays on the same face. The higher of the two faces owns the site. The first owned site to receive a third read activates its owner. In the reflected Lean phase-one model, the pixel before that third read equals 3. The physical old colour is 2.

A home trip starts on departure from the home face. Only a trip with a strictly smaller number than the current one is eligible. It gains eligibility when the next departure certifies its peak. Write F(k) for the number of activated owners above height k, and M(k) for the number of eligible trips peaking at height k or higher.

| Bound | Claim at every k ≥ 1 | Lean notation with d = k − 1 |
|---|---|---|
| A | F(k) ≤ M(k) + 2 | `Allow 2 d t` |
| B | 2 F(k+1) ≤ M(k) | `Enough d t` |

The [previous study](https://github.com/lcww1/turmite-lean/tree/f04080c2d499fcbd7c41d5228011400d263193bc/studies/shared-height) proves that either uniform claim would imply continued home departures and logarithmic growth in physical time. A local test failing would require checking the global claims separately.

## Look one move ahead

For each shell s ≥ 19, consider A at k = s−1 and B at k = s−2. Let n and m count owners already active on shells s and s+1. Let g, f and h count eligible trips with peaks exactly s−2, s−1 and s. All quantities are measured **before** the read. A site triggers a check if it has been read exactly twice and its owner is still absent. [Birth.lean](proof/src/Birth.lean) proves that this board test exactly identifies a one-owner increase, and that no eligible peak count changes on this move.

| Trigger | Check before reading |
|---|---|
| New owner on s, next shell empty | n+1 ≤ f+h and 2(n+1) ≤ g+f |
| New owner on s, next shell already occupied | n+1 ≤ f and 2(n+1) ≤ g |
| First owner on s+1 | n ≤ f and 2n ≤ g |

A read can trigger checks for two starts. The additional credit from the adjacent height lasts only while the next shell is empty. This is a sufficient rule for both inequalities. The two comparisons are alternatives evaluated on the same walk, with no joint assignment of a trip to two faces.

[BeforeOpening.lean](proof/src/BeforeOpening.lean) proves the local induction. [OpeningEnd.lean](proof/src/OpeningEnd.lean) joins it to the unconditional prefix. [BeforeRead.lean](proof/src/BeforeRead.lean) proves the pre-read equivalence and a tighter necessary condition. At the first possible breakdown of this rule, the available A budget before a new owner is exactly n, or the B budget is exactly 2n or 2n+1. The remaining possibility is an opening with an unpaid first-height shortfall. The theorem `before_failure` puts at least one such warning **strictly before** any global failure. It does not assume the ant will return home again.

**Closest approaches after the formal prefix.** In the actual pre-read decisions the lowest A budget less n was 6, at move 8,550,909,267. The lowest B budget less 2n was 11, at 3,659,420,653. The new owner requires 1 and 2 respectively, leaving minima of 5 and 9. At openings the smallest margins were 6 on A at shell 35 and 11 on B at shell 27. All historical counts used at these 1,960 decisions were within the exact portion of the sparse record. [Summary](evidence/prereads.txt) · [Pre-read audit](src/precheck.py).

## When the two missing trips arrived

| Move | Event | Owners at 28 | Earlier peak-27 trips |
|---:|---|---:|---:|
| 8,550,909,263 | First shortfall | 26 | 25 |
| 8,550,909,267 | Second shortfall | 27 | 25 |
| 8,550,909,387 | Triggering trip became eligible at peak 28 | 27 | 25 |
| 8,662,085,816 | Trip 495,541,327 gained eligibility | 27 | 26 |
| **8,906,545,757** | Trip 509,525,565 restored equality | **27** | **27** |
| 11,307,596,598 | Shell 29 opened | 27 | 38 |

The seven earlier peak-28 trips covered the temporary gap. The triggering trip could not contribute to either check, and its eventual peak of 28 did not repair the peak-27 count. The two later peak-27 trips did. The recovery preceded the opening by **2,401,050,841 moves**. An independent one-step replay from blank produced [the same transcript](evidence/m5-recovery.txt) on the Ryzen and M5. These dates are computational results.

## A second route to logarithmic growth

At the first activation of a shell s ≥ 6, check for **4s eligible trips peaking exactly at s−5**. Each shell can hold at most 4s owners. Those eligible trips remain available forever and distinct shells use different peak heights. Summing gives F(k+4) ≤ M(k) for k ≥ 1. [FirstShell.lean](proof/src/FirstShell.lean) proves that this suffices for renewed departures and logarithmic growth. This route need not establish A or B. [Cleared.lean](proof/src/Cleared.lean) and [Cleared20.lean](proof/src/Cleared20.lean) certify shells 6–20 unconditionally. The remaining condition starts at shell 21.

[Opening data](evidence/twentyfour/arrivals.csv) support the comparison at all 36 observed openings from 6 through 41. The closer peak s−4 falls short twice. At shell 34 the count was 122 against 136, and at shell 35 it was 120 against 140. At shell 41 the counts were 178 at peak 37 and 276 at peak 36, against 164. A shortfall in a full-shell capacity test does not imply a real debt on the walk. Lower bounds from the sparse profile are flagged where the count need not be exact.

## What the extra 12 trillion moves changed

The extension preserved the 2,537 earlier representatives and added 136, giving 2,673. All 175 new A comparisons and 176 new B comparisons in the adaptive band scan passed at width one. The smallest new first-height margins were 9 for A and 34 for B. The slight differences in counts between this scan and the pre-read scan arise because one tests multiple band starts per activation and stops at capacity. The recorded three-height capacity evidence now covers A starts through 36 and B through 35. The stronger restricted matching still has 13 unmatched representatives. [Audit log](evidence/llrrl.txt) · [Matching obstructions](evidence/twentyfour/obstructions.csv).

Shell 40 opened at **13,786,941,753,281** with margins 17 and 47 on the preceding shell. Shell 41 opened at **22,319,354,550,880** with margins 25 and 48. Those are face-shell events for LLRRL, distinct from the LRRLL visit threshold. The endpoint at 24 trillion was (0,0) facing north. Golly independently agreed on the pose and all 4,209 nonzero cells after replaying the final 12,369,920 moves from a supplied seed.

## The next question

For a fresh owner, which features of its first two reads force the required trip credit before the third? The smallest cases to pursue are the pre-read margins above, including the site at (27,3). The first-opening test offers a parallel target. Investigate why peaks at s−5 have been plentiful even at shells 34 and 35, where one height nearer the frontier would have failed to cover capacity.
