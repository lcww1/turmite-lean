# What a repeated passage has to pay for

**Liam Welsh (lcww1) · LLRRL · 28 December 2026 · Prepared with OpenAI Codex**

## Coordinates and prices

Use the blank physical walk at (0,0) heading north, x east, y north, and the literal five-letter word LLRRL. Time T is the number of completed moves. A log row labelled move i describes its input at T = i−1. The [earlier reflection proof](https://github.com/lcww1/turmite-lean/tree/8ee2b19378e7b21439b6668a0e0a8c8f6eeaa109/studies/llrrl) identifies this with Josh Miller's RRRLL on uniform phase one. Physical site (x,y) maps to (−x,−y) in Miller's notation and phase c maps to (1+c) mod 5. The uniform shift is outside the finite-start theorem. Only the transferred local results are used.

The pre-turn face is (x + [S or W], y + [E or S]). Reading a site switches faces on physical R (old 2 or 3), and keeps the same face on L. The two possible faces have even coordinate sum. Their Chebyshev radii differ by one. The larger radius is the site's ring. This radius is separate from the site radius R used for first records.

After n reads the net loss is 5 times the right-turn count less 2n. In residue order 0 through 4 the values are 0, −2, −4, −1, +2. Define S_d as their sum on rings strictly greater than d. Let Y_d count all switches on ring d+1. Let C_d count switches on rings greater than d. Then C_d = Y_d + C_(d+1).

## A test on a single board

[Ports](src/Ports.lean) · [Orientation](src/Orient.lean) · [Local costs](src/Credit.lean) · [Accounting](src/Accounts.lean)

Assign each read site to its farther face. Use distinct owners on rings greater than d. For a physical face (x,y), list its ports in the order (x,y), (x−1,y), (x−1,y−1), (x,y−1). Begin at index 3 for the left side, 1 for the right side, 0 for the bottom, 2 for the top. The x test wins ties. Call the cyclically ordered ports A,B,C,D. All sites assigned to this face lie in A,B. At a diagonal one of those ports is spare. C,D strictly face out.

Charge each face the positive parts at A,B plus the negative parts at C,D. Every positive price is included and extra positive prices are harmless. A negative price can only be used by the unique nearer face and lies in the required region. Thus S_d is at most the sum of charges. Each charge is ≤4. A positive charge requires both of these facts.

* At least one of A,B ends at literal colour 4.
* At least one of C,D ends outside {1,2}.

Call the number of distinct owners satisfying both tests V_d. Use the read support to select the owners, including sites now back at zero. **S_d ≤ 4 V_d** at every stop, including during a passage. This is [from_board](src/ByColour.lean). The inequality may be loose. A flag need not mean positive charge.

## What the colours imply about history

[Exposed](src/Exposed.lean) · [Signals](src/Signals.lean) · [Recovery](src/ByColour.lean)

For a flagged face other than the currently occupied one, either C or D has switched at least once, or a specific pair of passages occurred. If neither has switched, each has at most two reads. The weak outward colour then forces one to be untouched. The local induction in Frame.classify leaves only three possibilities for a completed visit.

1. At most two reads on each of A,B.
2. Exactly three on each, after an A to B traversal on old colours 2,2.
3. A direct A to B traversal on 2,2 followed by another on 3,3.

Only the third can supply an input of final colour 4. The two traversals can be far apart in time, but neither A nor B is read in between. These are the two parallel pairs in Tim McNamara's terminology, one at each site. The claim concerns the first such pair of traversals, and allows later visits. The history-based count in [ReturnCount](src/ReturnCount.lean) and V_d differ by at most one face.

## A proved way to cover the repeated passages

[Detour](src/Detour.lean) · [Payment](src/Payment.lean) · [Disjoint gaps](src/DisjointGaps.lean)

In the local coordinate along the side increasing from B towards A, the walker exits the first passage at level −1 and enters the second from +1. Staying preserves the level. A switch changes it by at most one. Two distinct intermediate switches must take it from −1 to 0 and from 0 to +1, away from A,B.

For a face at radius d+2 require both flanking switches (first B and second A) on ring d+2. Suppose **no intervening switch occurs on ring d+2 or farther out**. The intervening walk starts and ends on face radius d+1. Its first and last switches are different by the detour theorem. Each has to cross ring d+1. At a fixed cut, if two such intervals share a switch, their first B times must coincide, since a later first B would lie inside the other gap. The common time determines the same face. The kernel checks disjointness and the sum over all faces.

Let P_d count flagged faces with such a gap. Then **2 P_d ≤ Y_d**, and

    S_(d+1) ≤ 2 Y_d + 4 (V_(d+1) − P_d).

This pays for a particular class of returns. The remaining count includes opened faces, deeper owners, the possible current face and interrupted gaps. It is not yet controlled uniformly by this argument.

[Five observed cases](evidence/payments.csv) · [All their moves](evidence/passages.csv)

The five distinct completed unopened examples detected while the relevant rings were monitored all meet the condition. They occur at face radii 2, 4, 6, 10 and 28. The first return uses moves 76 and 77, between 74–75 and 78–79. The fifth uses 8,271,957,631 and 8,271,957,639. After a cut retires we make no claim to have found every subsequent passage.

## The growth question

[Colour criterion](src/ByColour.lean) · [Finite retirement and contraction](src/Sharp.lean)

At a first site record of radius R, count the cuts 0 ≤ d < R with V_(d+1) ≤ Y_d. Call this count G. The theorem Colours.return_iff says R(T) is Θ(log T) exactly when some fixed natural k,a satisfy R ≤ kG + a at every first record. Equivalently, for some positive q and every natural m, all sufficiently large first records have m V_(d+1) ≤ Y_d throughout d < floor(R/q). This uses the earlier inward estimates in the reverse direction.

We tested the stronger inequality **17 V_(d+1) ≤ 2 Y_d**. The factor was chosen after seeing the largest ratio in an initial scan. It is a retrospective finite bound. Combined with the transferred Miller window inequality this implies

    930 C_(d+1) ≤ 913 C_d + 2380.

Sharp.lean proves the implication and the sufficient condition for logarithmic growth if the inequality holds at all first records. The numerical verification through one trillion moves is separate. It does not prove that premise for all time.

## The driven example with one more column

[Original case](https://github.com/lcww1/turmite-lean/tree/8ee2b19378e7b21439b6668a0e0a8c8f6eeaa109/studies/west-returns) · [Witnesses](src/Lift.lean) · [Tail bounds](src/Silent.lean) · [Replay](src/lift.py)

Retain the 26 prescribed entrances at x=0, with rows 2j+1 for successive digits of 00000010000122112222132222. Preserve all 108 exterior reads and forbid any other east entrance. Put the controller one column farther in. It starts at (−1,y) heading east on any even y, initially on a blank half-plane. After a west exit to x=−2 it may choose another even row. Otherwise every move is compulsory. Stop just after entrance 26 returns to (−1,4,W), before reading it. Relocation is not a physical move. The controller has more freedom than a single blank-orbit trajectory.

| Controller starts | Moves | x=−1 net | x=0 net | x=1 net | Joint net | Credit available on x=−1 |
|---:|---:|---:|---:|---:|---:|---:|
| 198 | 554 | −17 | +10 | +4 | −3 | 39 |
| 202 | 562 | −13 | +10 | +4 | +1 | 39 |

The second schedule inserts four starts at row 16 before the final input. They change row 15 from 2 to 4, row 16 from 0 to 4, and row 17 from 0 to 2. The net change is +4 while gross credit stays fixed. This separates the cost of the controller column itself from what its negative-price sites can supply. The original two columns together demand 14 net, so all the schedules here provide more than enough gross credit. Simply adding the signed cost of a further column does not guarantee a nonpositive balance.

### Why the signed cost is unbounded even for these same 26 entrances

Before the final controller input of the 198-start witness, row 15 in the added column has colour 2 and all rows above it are blank. The final input never reaches that high. Four east starts at row 16 read rows 17,17,15,15 as their second sites. All four leave west immediately on the second move. The three colours in increasing row order change from (2,0,0) to (4,4,2). The same input pattern is now available two rows higher. The new support stays connected to the preceding rows.

After n such groups the number of starts is 198+4n, the physical length is 554+8n, the signed loss is 4n−3 and gross credit remains 39. **The signed balance can be arbitrarily large even while the entire original exterior trace is fixed.** The proof in [Padding](src/Padding.lean) checks the local four-start tile with the literal turn function and proves the accounting recurrence by induction. The alignment of the tile with the starting witness and the disjointness from the final input are the explicit argument above. [Independent replay](src/padding.py) checks the seam and all 108 outer reads for n=0 to 32, and at n=100 and 500. The construction relies on externally reset starts. It makes no claim of reachability on the physical blank walk.

### How the minima were checked

Each visit to x=−1 reads an even row then a neighbouring odd row. An east departure from an odd row outside 1,3,5,7 is forbidden. Project onto rows 0 through 8. Keep their nine residues, progress through the word, and the numbers m,n of downward and upward spills. The 26 return rows are fixed by the exterior trace. Any noncentral input stays outside the nine central rows or violates the projection. No central return can be interrupted.

* [Minimum starts](src/minimum.cpp) uses a shortest-path search with componentwise dominance. [Independent search](src/lower.cpp) enumerates 3,230,989 states without that dominance rule, minimizing central starts for each exact key. It uses a budget of 227 and computes a relaxed upper bound on the best signed score at every affordable pair of tail costs. Even the relaxation cannot start below 198 or go positive below 202. The exact witnesses meet both bounds.
* For a hidden even row with k inputs, put r(k)=2 floor(k/5)+min(2,max(0,k mod 5−2)) and l(k)=k−r(k). At the bottom, r(k) spill farther away and the adjacent odd row has j=m+l(k) reads. Silence requires r(j)=m. At the top interchange r,l. The independent search maximizes the two residue prices plus the optimum for the remaining rows. With zero inputs and zero incoming spills, skip an empty gap by translation. Positive k strictly decreases the remaining budget. The model ignores timing when bounding the tails, which only enlarges the feasible set. The bounded search includes any additional silent inputs before termination.
* [Gross credit](src/funding.cpp) minimizes the sum of negative parts in magnitude with no start cap. The proved bounds for the tails are 2m+3(m mod 2) below and 4 floor(n/3)+2(n mod 3) above. In tripled units the linear part is 6m+4n and the correction is 9(m mod 2)+2(n mod 3). Keep the two residues in the central key, use the nonnegative linear weights on transitions, then add the correction and central credit at termination. Higher cost at the same key cannot improve any continuation. The search settled 1,851,353 states. Its minimum lower bound is 39, attained by both physical witnesses. The weight cutoff 180 exceeds three times the attained value and cannot omit a better path.
* Lean checks the two full physical schedules, equality of the exterior codes, their scores and the tail inequalities under the silent balance equations. Each exterior digit encodes x, y, heading and old colour in base 320, with bounds checked by the runner. Python compares the actual exterior tuples to the public example. The exhaustive optimization and reduction to the central graph are computational and mathematical arguments outside the kernel.

An arbitrary controller is still not a physical walk on the inner half-plane. Reconnecting its exits to subsequent starts is the outstanding constraint.
