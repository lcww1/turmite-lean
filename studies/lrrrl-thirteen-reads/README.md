# Thirteen reads for the planar LRRRL ant

**1 January 2027 · computer-assisted proof**

**Theorem.** Start one LRRRL ant on the square lattice in any pose with finitely many sites off phase zero. Infinitely many distinct sites receive at least **thirteen reads** each.

[Josh Miller](https://github.com/josh150) supplied the [five-read proof for permanent escape](https://github.com/josh150/lrrrl-five-reads/blob/28d265528260ea2092ca2b55e0786ddf8e9dc49e/README.md) and the second checkerboard on the grid of rooms. His [explanation of the role of the plane](https://github.com/nasqret/langton/issues/1#issuecomment-8284205086) motivated the finite-start argument below. The new step is to count the four room sides incident to each cell together.

**Translating case.** Suppose the positions eventually satisfy p(t + P) = p(t) + v for P > 0 and v ≠ 0. In a period some class of sites modulo the actual displacement v contains at least thirteen reads. More quantitatively, if D = max(|vₓ|, |vᵧ|) and H₁₃ counts classes with at least thirteen reads, then

    D ≤ 4,352 H₁₃.

There is no restriction on speed, width, transient, period or primitivity of v. Whether a highway exists remains open.

## What changes at thirteen

The [twelve-read study](https://github.com/lcww1/turmite-lean/tree/75fac959ca2e30956f7a40e9231fd4698903d25a/studies/lrrrl-twelve-reads) uses Josh Miller's clockwise rooms. A site joins two rooms. Each side of a room also borders one counterclockwise cell. The four rooms around that cell must agree on the order of visits to its corners.

The earlier two-room test asks whether two neighbouring room histories can be completed on both flanks of their shared site. Different pairs can rely on the same hypothetical extra history. The test does not count how many copies of that extra history are available.

The new argument also counts **each use of a room side**. Every actual cell must receive four such incidences. The certificate retains the old pair charges and assigns one extra integer to each detailed side. The four side values of every allowed cell sum to at most zero. Each room has a nonnegative combined score, strictly positive whenever it is mixed. The contradiction uses the pair and side charges together.

## 1. From positions to finite records

At each step read the current phase, turn according to LRRRL, advance the phase modulo five and move one edge. A heavy site has at least five reads. A room is mixed if one, two or three corners are heavy. See [Geometry](Geometry.md) for the complete local rules, the passage to a bi-infinite translating walk and the geometric bound M ≥ D on its number M of mixed room classes. The argument follows [Josh Miller's room construction](https://github.com/josh150/rrrll-finite-starts/blob/281f753996d91165139c4d9750fe4defdf0fe660/PROOF.md#faces).

Assume first that no class has thirteen reads. Every finite patch of the extended walk occurs arbitrarily far beyond the initial paint and transient. Every site starts fresh in this description. Each of its L switches can occur only on reads 1, 5, 6, 10 and 11. Read 12 is R, so the two rooms can supply at most one further pass between them after read 11.

A room record lists complete runs from entry to exit, with each R pass forcing the next clockwise corner. At a port we retain all entries and exits, the room's share of each completed triple of passes, and its final incomplete tail. At a side we retain both endpoint labels, the interleaved list of switches, which successive events belong to one uninterrupted run, which gaps contain another switch in that room, and both tails. The same detailed side has the same value wherever it occurs.

Starting with 6,707,856 histories, three rounds of common-order pruning and three rounds enforcing consecutive runs retain 1,843,382 histories. Pruning is by necessary conditions. In particular the four actual sides of an actual cell survive together at every round. [Regeneration log](enumeration.log)

## 2. Two sums over the same rooms

For a room r give each port p the integer q(p) from [pairs.txt](pairs.txt). The 408 label rules Q cancel on complementary ports. The 293 circuit rules B and 2,077 partner sets P give each actual pair a nonpositive total, by Sections 4 and 5 of [Geometry](Geometry.md). Each eligible opposite occurrence is debited once per set. There are no clock or density charges. These rules alone leave 7,517 records with negative totals.

Give each side d its value w(d) from [sides.i32](sides.i32). The combined score is

    S(r) = Σ q(p) over its four ports + Σ w(d) over its four sides.

The exact checks give the following minima. [Room replay](rooms.log) · [Combined checker](check.log)

| Heavy corners | Records | Minimum S |
|---:|---:|---:|
| 0 | 4 | 0 |
| 1 | 24 | 500,051 |
| 2 | 542 | 500,008 |
| 3 | 21,109 | 499,006 |
| 4 | 1,821,703 | 0 |

For every admissible cell with sides a,b,c,d, the other check gives

    w(a) + w(b) + w(c) + w(d) ≤ 0.

Sum S over room classes. Only finitely many nonempty rooms occur. Untouched rooms have zero port and side charges, so any missing zero incidences may be supplied by them. Group the port terms by sites and the side terms by cells. Each occurrence appears exactly once in its respective sum, including when several incidences project to the same class. Grouping is valid because translation preserves the checkerboard and all incidence relations. The result is at most zero. Grouping by rooms gives at least 499,006 M, and M ≥ D > 0. This contradiction rules out the cap.

## 3. How the cell inequality was checked

The search enumerated directed cycles of four basic sides with a minimum side index first, allowing ties. The switch lists must admit a common order. The four chosen detailed sides must match tails and pass the linked-run test. The [enumeration](cycles.log) and [complete integer scan](stream.log) gave

| Stage | Entries |
|---|---:|
| Cycles before ordering | 1,400,038,536 |
| Ordered cycles | 341,069,344 |
| Ordered cycles with a detailed completion | 83,500,996 |
| Admissible detailed tuples | 2,226,611,805 |
| Sum equal to zero | 435 |
| Sum positive | **0** |

Counts include tied rotations. No uniqueness assumption is needed. The largest cell sum is zero.

The bundled [checker](check.cpp) uses a different traversal and needs no stored cycle list. For each basic side let u be the largest w of its live detailed versions. A positive cell would have a rotation starting with a largest u, which must be positive. The checker tries all such starts, allowing ties. It discards a partial choice only if even the sum with all remaining maxima cannot be positive, or if an order or tail test fails. Of 338,232 positive detailed candidates reaching the final consecutive-run test, none passed. The two traversals share the local admissibility predicates. Their enumeration order and handling of scores differ.

## 4. Finite prefixes and frequency

In this section Hₖ first counts distinct sites reaching k reads in a finite prefix. Let F be the number of initially nonzero sites. Mark both incident rooms at any initially nonzero site or site reaching thirteen, and the active room before and after the prefix. There are at most

    K ≤ 2F + 2H₁₃ + 2

exceptional rooms. Use maximum coordinate distance on the rotated grid of room centres. Each cell touching a room uses only rooms within distance one. By induction, rooms at distance greater than i from the exceptional set survive i rounds. Score rooms farther than six and give all other rooms zero.

If either room at a site is farther than seven, all rooms of both flanking cells are farther than six. The actual pair therefore passes its tests and contributes at most zero. If any room of a cell is farther than seven, all four sides are scored and their cell sum is nonpositive. After dropping these nonpositive groups, the only scored incidences left come from rooms at distance exactly seven.

There are at most 169K rooms within six and at most (15² − 13²)K = 56K at distance seven. Each of the latter contributes at most four port terms bounded above by 4,254,936 each and four side terms bounded above by 215,000 each. Negative terms can be dropped for this upper bound. With M counting all mixed rooms of the prefix,

    499,006 (M − 169K) ≤ 224 (4,254,936 + 215,000) K,
    M ≤ 2,176 K.

Each column meeting the finite heavy set has at least two vertical changes of status, and each mixed room contains at most two such edges. Thus at most M columns meet the set, and likewise at most M rows. Consequently

    H₅ ≤ M² ≤ [2,176 (2F + 2H₁₃ + 2)]².

[Josh Miller's five-read proof](https://github.com/josh150/lrrrl-five-reads/blob/28d265528260ea2092ca2b55e0786ddf8e9dc49e/README.md#step-3-the-axis-of-arrival) handles permanent escape from a finite planar start. To see why this suffices, suppose only finitely many sites reach five. The recurrent sites form a finite set. If nonempty, choose one maximising x+y. Eventually neither its north nor its east neighbour is visited. Parity fixes the arrival axis, so all late arrivals are from the same direction. Both letters recur, forcing a departure north or east. This contradiction leaves permanent escape, where Miller's proof applies. Hence H₅ is unbounded over prefixes and the displayed inequality forces H₁₃ to be unbounded too.

For a translating tail take counts in the bi-infinite walk modulo v and mark only rooms incident to sites reaching thirteen. Now K ≤ 2H₁₃. The same distance bounds hold because projection can only decrease the size of a ball or the number of classes on its outer layer. Thus D ≤ M ≤ 4,352 H₁₃. This proves the frequency estimate with no assumption on P/D.

## 5. Verification and scope

Run this from the study directory with a C++17 compiler and assertions enabled. The check is a substantial finite calculation. It needs no optimisation software or saved search data.

    sh verify.sh

For the additional Lean 4.34.1 check use

    sh verify.sh --lean

The default checker generates records from scratch. For the recorded run we regenerated the six-round index in parallel and compared it byte for byte with the index used by the checker. Both have SHA-256 digest `34b3e00a1ba84fcab1047227632618989ac51a26351e9fc7614dae67a6398040`. We independently recomputed the pair contribution to every room from the rules in [pairs.txt](pairs.txt). The array agreed byte for byte with the search input. Neither an asymptotic estimate nor floating-point feasibility enters the final contradiction.

[Thirteen.lean](Thirteen.lean) proves the abstract contradiction by permuting port incidences into pairs and side incidences into fours. It also proves the shell arithmetic, frequency implication, prefix inequality and unboundedness transfer from the supplied hypotheses. [Lean log](lean.log). The physical projection, the coverage of the enumeration, the numerical checks and the geometry supplying the shell bounds are outside this Lean file. The proof as a whole is computer-assisted.

The binary weight file contains one little-endian signed 32-bit integer for each of 1,391,936 detailed side IDs, in the order created by makeSide. Unused IDs are zero. The 770,174 live side types have weights from −3,107,465 to 215,000. Untouched sides score zero. The checker uses signed 64-bit arithmetic, limits each individual side weight in magnitude to 4,000,000, and caps the 2,778 pair rules at 10,000 lines with magnitude at most 100,000,000 each. Four contributions of each kind per room are safely within range.

## Credits

Josh Miller supplied the room geometry and the five-read result used in Section 4. Codex assisted with the search, implementation and proof. Claude Code and Antigravity (agy) advised on how to separate the cell inequalities and how to audit candidate weights against full detailed states. The search used bounded projections, then repaired the near-tight inequalities over integers. [Search notes and second replay](Audit/README.md) describe the process.
