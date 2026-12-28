# What remains to prove for LLRRL

Liam Welsh (lcww1) · 28 December 2026 · Prepared with OpenAI Codex

For the north-facing ant from blank, write T for completed moves, R for the greatest site radius reached and d for a cut. The ring of a site (x,y) is max(|x|, |x+1|, |y|, |y+1|). Sum over sites with ring strictly larger than d. Let I_d count their reads, C_d their right turns and S_d their signed loss. Using Josh Miller’s clock in our reflected phase gives

    S_d = 5 C_d − 2 I_d.

The contributions of colours 0 through 4 are 0, −2, −4, −1, +2. Positive S means insufficient credit. The two results below have different strengths.

## Where a loss could start

[Margin.lean](src/Margin.lean) shows that a turn outside cut d changes S_d by +3 on old colour 2 or 3 and by −2 otherwise. A read elsewhere leaves S_d unchanged. Thus nonpositive scores at every time and every cut are equivalent to having a reserve of at least three before each affected right turn. This formulation also checks d ≥ R before admission, so the induction has no radius-change exception. From a solvent prefix the first failure requires a reserve of exactly zero, one or two. If this safety property holds, Lean gives logarithmic radius, no highway and arbitrarily deep return reads in the sense of the earlier project.

[Prior.lean](src/Prior.lean) rules out a first loss on the **first affected right turn** for any d. If C_d is still zero, the read must be colour 2 and there were at least two exterior reads, leaving at least four units before the right turn and at least one after. In addition, a failing read of colour 2 requires a distinct exterior site already in colour 4. These statements apply to arbitrary times of the literal blank walk.

[Comparison by cut](evidence/gates.csv) checks the first affected right turn against the earlier face log. For all 27 cuts reached by such a turn in the sample, the first read from the next face layer came exactly one move later. The minimum reserve immediately before an affected right turn occurred at the first one for seven cuts and strictly later for twenty. At cut 9 it fell from 128 to 80. At cut 24 the minimum of 170 came 134,033,608 moves after the first turn. The first-turn lemma removes one case from the search. It does not constrain the entire future minimum.

The older [trillion-move pass](https://github.com/lcww1/turmite-lean/tree/41c63d555c02fd9a36d413032c216eb57f8af5b6/studies/five-phases/evidence/deficit) bounded scores for active cuts d < R. The new [scalar pass](evidence/stress.txt) tested **all affected cuts** at every right turn through 2³² moves, starting from blank. Of 4,677,323,052 right-turn and cut pairs the minimum reserve was 16 at move 9 for old colour 2 and 19 at move 13 for old colour 3. No right turn in that sample affected a dormant cut. One move can count at multiple cuts. A value of −10000 in a group with zero observations is a sentinel.

[Direct inspection](src/small.py) resolves two apparent problems. At move 23 the first ring alone has +2, the second −18 and the whole exterior −16. A ring-by-ring sign argument already fails. At move 534 the ant reads 1 at (−1,−4), facing west, and turns left. The new radius 5 admits cut 4 at zero. Its exterior is still untouched. This is different from exhausting credit on a right turn.

## A weaker condition suffices and is necessary

[CrossingBudget.lean](src/CrossingBudget.lean) · [Vanishing.lean](src/Vanishing.lean)

At cut d charge the loss S_(d+1) **beyond the next ring** against the number Y_d = C_d − C_(d+1) of right turns **on** ring d+1. Count d as passing when S_(d+1) ≤ K Y_d + b for fixed natural numbers K and b. Let G be the number passing among 0 ≤ d < R. Miller’s local window bound gives the contraction

    (50 + 10K) C_(d+1) ≤ (49 + 10K) C_d + 140 + 10b.

At skipped cuts the count cannot increase. Consequently G ≤ log(T) / log((50 + 10K)/(49 + 10K)) + 3(140 + 10b) + 11 for T ≥ 1.

**budget_iff** proves R(T) = Θ(log T) exactly when some fixed K,b,k,a give R ≤ kG + a at every first site record. **vanishing_iff** shows that this is also equivalent to the existence of a fixed positive integer q such that for each natural m, all sufficiently large first records satisfy m S_(d+1) ≤ Y_d at all d < floor(R/q). The cutoff may depend on m. No ratio is taken when Y is zero. This converse uses the earlier [crossings result](https://github.com/lcww1/turmite-lean/tree/231b437491eb9401e117a2c39a59dbdb70f7afe7/studies/llrrl-crossings).

**The open step** is to establish one of these conditions for unbounded time. A finite prefix cannot do that.

## A test for proposed proofs

[Drive.lean](src/Drive.lean) · [Reproduction](src/adversary.py) · [Trace](evidence/driven.csv)

Consider a relaxed half-plane x ≥ 0, initially blank. A digit j starts an east-facing ant at (0,2j+1). Stop on exit to x = −1 and retain the colours. Use the 26 inputs `00000010000122112222132222`. All 108 physical reads stay in two columns and eight rows. From y=0 upwards they finish as follows.

| Column | Colours | Reads | Right turns | Net loss |
|---|---|---:|---:|---:|
| 0 | 44444433 | 80 | 34 | +10 |
| 1 | 24444442 | 28 | 12 | +4 |

Column 1 alone demands 12 units. Its credit is 8 and column 0 provides only 2 further units. Even giving all that inward credit leaves a shortfall of two. Disjoint translates eight rows apart repeat the loss under free input. Lean checks the bounded flights using the walker’s turn and movement functions, the final charge and the arithmetic of repeated copies. Python checks the trace independently with unrestricted coordinates. The breadth-first search in [strip.cpp](src/strip.cpp) uses arguments `4 2 1`.

The prescribed launches omit the interior walk. This example rules out a proof that assumes arbitrary boundary inputs and just one inward column of funding. It neither refutes solvency of the blank walk nor contradicts the crossing budget. Next, characterize which entrance sequences and intervening updates are compatible with actual returns. Failing that, bound how much excess a realizable return can leave per crossing.
