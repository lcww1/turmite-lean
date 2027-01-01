# An optimal score on four consecutive LRRRL blocks

Matching all 159 visit comparisons would require a score of **856**. The eight squares can contribute at most **845** in total. The gap divided by the sum of the absolute weights is **11/1916**, the largest possible for any independent linear score on these comparisons.

## The local problem

Each row below specifies a fresh clockwise square. Number the corners clockwise from 0. Each block consists of two successive rows. The crossings count departures to the next corner.

| Square | Visits | Crossings | Maximum |
|---|---|---|---:|
| 0 | 11,11,16,11 | 7,6,7,6 | 158 |
| 1 | 11,11,11,11 | 4,5,4,5 | 0 |
| 2 | 11,16,11,16 | 7,6,7,6 | 145 |
| 3 | 16,16,16,16 | 9,10,9,10 | 187 |
| 4 | 16,11,11,11 | 7,6,7,6 | 240 |
| 5 | 11,11,6,11 | 4,5,4,5 | 117 |
| 6 | 6,6,6,6 | 2,1,2,1 | 0 |
| 7 | 11,6,11,6 | 4,5,4,5 | −2 |

Each corner starts at the first letter of LRRRL. A left turn changes interior status and a right turn preserves it. Interior departures force the next clockwise corner. Exterior re-entry can be anywhere. Start and end outside. At a corner with n visits and p incoming and q outgoing crossings, there are ℓ = 2⌊n/5⌋+1 left turns for these profiles. Of them (ℓ+q−p)/2 start outside, fixing all four quotas by arrival status and turn.

Within a block join corners 1 and 3 of the first square to 3 and 1 of the second. Between successive blocks join corner 2 of each square to corner 0 of the opposite slot. The two squares at each contact must supply exactly one interior arrival at each visit number. The model imposes no other global timing constraint.

## Proof

1. [Model](Model.lean) checks the 14 contacts and 159 positions. For any signed list of weights, matching makes the sum of the local scores equal the sum of the weights.
2. [Primal](Primal.lean) lists the chosen weights with zero-based visit indices. [Grid](Grid.lean) proves that their action on histories agrees with the local weight arrays. [Core](Core.lean) checks suffix bounds by covering every allowed next step and the terminal case. Six tables give the nonzero bounds. The other two scores vanish. This proves **Four.obstruction**.
3. [Pools](Pools.lean) gives 219 weighted words, each a list of individual corner visits. Lean checks legality and a total multiplicity of 137,952 per square. [Bounds](Bounds.lean) verifies that each paired arrival total differs from 137,952 by at most 792.
4. For arbitrary weights w, every local upper bound dominates its weighted average. Multiplying the discrepancy at each position by its weight and summing bounds the deficit by (792/137952) Σ |wᵢ|. In [Optimal](Optimal.lean), **Four.optimal** proves the integer inequality 1916 (demand − sum of bounds) ≤ 11 Σ |wᵢ|. **Four.sharp** proves equality for the displayed bounds and rules out a smaller total. Lowering even one bound by one would violate the inequality, so each is attained.

The same averaging argument applies to real weights by linearity. Lean treats integer weights. Optimality is confined to these comparisons and independent square bounds. The [two-square study](../lrrrl-two-square-conflict/) shows why more general tests can matter. Neither study decides whether an ant develops a highway.

## Rebuild

Run `sh verify.sh` here with Python 3 and Lean 4.34.1. It regenerates the tables in a temporary directory, compares them with the saved sources and runs Lake. The kernel checks the certificates. No optimisation software is needed.
