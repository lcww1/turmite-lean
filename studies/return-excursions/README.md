# When do long excursions force old reads?

[LLLRR application](../lllrr/) · By reflection of Josh Miller’s finite-start theorem, all four conditions below hold for every valid finite seed of LLLRR.

Take any finite seed, any heading and a nonempty word containing both L and R. At each departure read the old colour, turn, advance that colour and move. A **return** here requires just the same lattice site. The heading and the rest of the board can change.

The following conditions are equivalent.

1. For every time cutoff N and radius R there is a trip beginning after the cutoff that returns to its starting site and goes more than R lattice units from it in at least one coordinate.
2. Nonzero reads have unbounded ages at arbitrarily late times. Age is the number of moves since the preceding departure from the same cell.
3. For every cutoff and length there are two later starts with the same heading that agree on at least that many turns and eventually disagree.
4. The head path has no eventual translation of positive period and nonzero displacement.

The site in (1) may vary from trip to trip. In fact one can require the trip to be a **first return** to that site, end on a nonzero read, exceed a specified duration and avoid any chosen finite set of base sites. Only the base site is subject to the last restriction. These quantifiers differ from recurrence to a single fixed site.

## Proof and quantitative forms

* [Wide.lean](Wide.lean) uses arbitrary finite lists of forbidden offsets. A square is one such list, and every finite list fits inside a square. If all departures of a segment stay in m sites, its length is at most **4m nᵐ** for a word of length n. The tape outside those sites is constant during the segment. Repeating a local state would repeat a full state, contradicting the mixed-word escape theorem. Apply this bound to the [remote first returns](../short-powers/Memory/Remote.lean) of a non-translating path. In the reverse direction a [translating tail bounds the lag](../short-powers/Memory/Bound.lean) between any two visits to one site, so its trips can use only finitely many offsets.
* [Return.lean](Return.lean) codes finite histories and compares two copies that start with the same heading. If they never diverge, the path translates. When the two starts coincide spatially that would give a finite trap. Consequently the same pose followed by the same long turn block already forces a later first disagreement. A recurrent site supplies such blocks by pigeonhole.
* [Fork.lean](Fork.lean) locates the old read. Suppose that in any two cyclic phases k equal letters predict the same next letter. If two starts with equal headings agree on j turns and **disagree at the next turn**, at least one read at a branching site within its corresponding block, including the endpoint, is nonzero with no previous departure in the last ⌊j/k⌋ moves. Otherwise work backwards through aligned visits to the branching sites. Each step back costs at most ⌊j/k⌋ moves because differing colours cannot both be zero. After k steps the observed letters force agreement, a contradiction. The result concerns a read somewhere at that site in one of the blocks, possibly before the disagreement itself. On finite paint a site may initially have nonzero colour without an earlier departure. The remote first-return theorem avoids this ambiguity.
* [Results.lean](Results.lean) combines the implications and checks the widths below. Any word admits k equal to its length.

| Literal words | Smallest predicting k |
|---|---:|
| LRL, LRR, LRLLRL, LRRLRR | 2 |
| LRLL, LRRR, LRLLLRLL, LRRRLRRR | 3 |
| LLLRR, LLRRL, LLRRR, LRRLL, LRRRL | 3 |

For example, 300 matching turns followed by disagreement for `LRL` force a nonzero read with no departure at that site in the preceding 150 moves. The table gives finite implications for all thirteen spellings.

The [LLLRR proof](../lllrr/) establishes the four equivalent conditions above for that word from any valid finite seed. [Twelve blank starts](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-08) remain open, representing eight primitive roots. The [one-cell LRLL exclusion](../prepared-lrll/) uses index 3 at (−1,0). The painted and blank paths first differ after move 18. The [LLRRL and LRRLL runs](../before-read/) reach 24 and 48 trillion moves respectively and leave the all-time questions open.

## Rebuild

Run from a full checkout with Python 3 and elan.

```sh
python3 -B studies/return-excursions/check.py
```

The [checker](check.py) builds in a fresh temporary directory using the archived [walker](../coverage/TurmiteLean/Highways/WordWalker.lean), [memory criterion](../short-powers/Memory/Criterion.lean), literal powers and rule definitions. It checks the [axiom report](axioms.txt) for 23 declarations. The union is `propext`, `Classical.choice` and `Quot.sound`. No simulation, search receipt or external executable supplies a proof premise.

## Four blank walks with unbounded ages

For each of **LLLLLRLL, LLLLRLLL, LRRRLLLR and LLRRLRLL** Lean proves all three statements from the blank board, with no entrance hypothesis.

* For any time N, age threshold D, finite collection of base sites and finite collection of relative offsets, a first return starting at or after N takes more than D moves. It begins outside the base sites, reaches beyond the listed offsets, and ends on a nonzero read. The theorem asserts existence for every choice of these inputs.
* No eventual uniform bound on nonzero read ages exists.
* Arbitrarily late pairs of equally oriented paths match on arbitrarily long turn blocks and then branch.

These are consequences of the [previous expansion proofs](../short-exclusions/). The new [square application](applications/SquareReads.lean) proves the two physical walkers agree by induction, including tape updates, turns and coordinates. The [west application](applications/WestReads.lean) uses the physical path directly. No new highway classification follows. This application does not use the conditional LRLRRR entrance.

The optional checks rebuild all four earlier entrances in scratch space. The west run needs a C++17 compiler. Its generated checkpoints are verified in Lean. Allow several minutes or more for these checks. Compare the [square](applications/SquareReads.txt) and [west](applications/WestReads.txt) axiom reports.

```sh
python3 -B studies/return-excursions/expansions.py squares --jobs 4
python3 -B studies/return-excursions/expansions.py west --jobs 4
```
