# Twelve reads for a translating planar LRRRL ant

Liam Welsh · 1 January 2027 · [Full planar result and credits](README.md)

**Theorem.** Start one ant on the square lattice with only finitely many sites off phase zero. At each step turn according to the current letter of LRRRL, advance that site's phase cyclically, then move one edge. Suppose that for all sufficiently large times the positions satisfy

    p(t + P) = p(t) + v,    P > 0,    v ≠ 0.

In a block of P reads, group sites by translation by integer multiples of the actual displacement v. Some class contains at least **12** reads, counted with multiplicity. Consequently infinitely many distinct physical sites receive at least twelve reads each. The result permits arbitrary transients and nonprimitive displacements. It leaves the existence of a highway open.

The key constraint is that the two cells incident at a site must use the **same pair of room histories** there. Each actual occurrence can supply only one partner. After enforcing consecutive moves within a room, the remaining local possibilities violate those global counts. Merely checking that individual sides have some continuation leaves 7,407 mixed records.

The room geometry follows [Josh Miller's work](https://github.com/josh150/rrrll-finite-starts/blob/281f753996d91165139c4d9750fe4defdf0fe660/PROOF.md#faces). [Josh's five-read observation](https://github.com/nasqret/langton/issues/1#issuecomment-8282173723) and the [six-skip study](https://github.com/lcww1/turmite-lean/blob/4f6a510f9edba0466eb49bc78befb46bd79473f7/studies/lrrrl-six-skips/README.md) motivated this investigation. Section 1 proves the needed planar statement independently for a translating tail. Section 6 gives a separate implication for arbitrary finite starts.

## 1. Why there must be a mixed room

Extend the tail by translation to a walk indexed by all integers. The heading follows from position differences. For any site z and each offset in its class, exactly one translate of that offset lands at z. Its lifetime count in the extension is therefore the class count. All visits to any fixed finite patch occur together, with identical order, at every sufficiently far forward translate in the original walk. Indeed the times shift by multiples of P, and such translates avoid the finite transient and initial paint. Thus every site's read sequence in the extension starts at phase zero.

Axes alternate, so P is even and v preserves checkerboard colour. Arrival axis is fixed by site colour. Orient all edges accordingly, making the square on the right of any step a clockwise **room** and that on the left a counterclockwise **cell**. R stays in the same room. L switches between the two diagonal rooms at the site and stays on the same cell. A port is a corner of a room.

Let m(e) be the lifetime traversal count of a directed edge. There is zero divergence at each vertex. On faces define an integer height h by integrating

    m(e) = h(cell on left) − h(room on right).

The integral round a dual unit square vanishes by divergence, and such squares generate finite closed walks in the plane. Translation by v changes h by a constant. A dual path to a translate can be placed entirely outside the bounded-width occupied strip, where edge counts vanish. The constant is zero. Used cells have finitely many translation classes, so a used cell C of greatest height exists.

Consider the earliest edge of C ever traversed. At its tail z the ant turned R, since L would already have arrived along C. Call the room on its right A and the other cell at z C'. All previous arrivals at z used A along C', and any previous R would have traversed C. The first read is L, so this first use of C is read 2 at z and C' was already used. If z has at most four reads, the sole L there is read 1, exiting A. Counting arrivals minus departures at z through A cancels its R passes and gives

    1 = [h(C') − h(A)] − [h(C) − h(A)] = h(C') − h(C).

This contradicts maximality. Hence some site is **heavy**, meaning at least five lifetime reads. A **mixed** room has one, two or three heavy ports. A path in the lattice from a heavy site to a site outside the strip crosses a change of status. The clockwise room of that edge is mixed. This proves the necessary strict inequality without assuming any particular speed or density.

## 2. Enumerating completed histories under a cap of eleven

Assume every class count is at most eleven. Each room has finitely many visits. While active it follows consecutive clockwise edges until the next L. Its visible history is a concatenation of runs, each consisting of one entry (a), zero or more R passes, and one exit (b). Passes in the opposite room are invisible. Every run is complete in the extended walk. Include the untouched room.

Number ports 0 through 3 clockwise, rotating the first entry to 0. An entry or pass at j forces the next physical read at j+1 modulo four. After an exit we allow any next entry. At each port the L reads have ranks 1, 5, 6, 10, 11 in the sequence of all reads there. The label contains a or b for each L in order, inserting a digit before reads 5 and 10 giving this room's share of the preceding triple of R reads. An unfinished triple has a separate tail count in 0 through 3. For example, a2ba denotes entry at 1, two visible passes among 2–4, exit at 5 and entry at 6. Heavy labels have length at least three.

In `visit`, a visible pass is possible only inside a run at label lengths 1 or 4 with tail below three. A switch may finish a triple early in the visible list because the other room can supply missing passes. At length 7 no further read is possible. The recursion records each state outside a run, then continues, so it contains every real completed history. It keeps multiplicities of distinct histories with equal projections. The zero-based record number is depth-first, trying a pass before a switch and trying entries in increasing port order.

At the same site the other room sees the complementary label, swapping a and b and replacing each digit r by 3−r. The two tails sum to at most three. No alternation of entry and exit at an individual port is assumed.

## 3. Four sides and consecutive moves

Each clockwise side from j to j+1 belongs to one counterclockwise cell. Its basic data consist of the first label, the complement of the second label, and the interleaving of all L events at those two endpoints in the room's switch list. Thus four sides round the cell must form a directed cycle of labels. Adjacent sides describe the very same switches at their common corner in the same order.

The first three rounds require that the lists admit a common order. In `ordered` remove an event when both participating lists show it at their heads. Such an event has no remaining predecessor, so any choice preserves a feasible order. A real order can never get stuck.

The next three rounds also match tails and use two flags from the **full** switch list of each room.

* Link a retained entry to the next retained exit if they are adjacent in the full list. This is one uninterrupted run. The two switches are globally consecutive **among L events**. The intervening physical steps are exactly the R passes in that run, possibly through ports outside the central cell.
* Mark a separation if a switch at a third or fourth port intervenes between successive retained events. Such a switch cannot occur inside a chain of linked events at the cell. Adjacent exit then entry imposes no link.

The routine `fits` tries matching heads, follows every compulsory successor, and rejects that attempt on a head disagreement or a separation in a room already touched in this chain. A separation before a room's first use in the chain is allowed. Only a successful whole chain is deleted.

To justify the greedy deletion, take any actual order. Each event enters exactly one room and exits one, so has at most one linked predecessor and one linked successor. The linked chains are disjoint time intervals in the order of L events. A matching pair of heads cannot be partway through a remaining chain, since its linked predecessor would be earlier in a participating list. A successful chain consumes prefixes of all lists it touches. Any chain earlier in the actual remaining order must use disjoint lists, so deleting the successful chain preserves a feasible order of the remainder. The earliest remaining actual chain always succeeds. This argument also allows a chain to revisit a room. We do not require that every accepted interleaving can be physically realised.

A record survives a round if each side belongs to some accepted quadruple of sides from the preceding round. Those witnesses may differ. The smallest side index can be taken first by cyclic rotation, including ties. The program skips tuples that cannot mark a new side. Induction on rounds shows that every actual room survives, working in the plane even if some rooms represent the same translation class.

| Test | Records | Mixed |
|---|---:|---:|
| Initial | 2,420,695 | |
| Order 1 | 700,710 | 15,500 |
| Order 2 | 692,281 | 15,439 |
| Order 3 | 692,271 | 15,439 |
| Runs 1 | 463,586 | 7,592 |
| Runs 2 | 449,620 | 7,411 |
| Runs 3 | 449,429 | 7,407 |

The certificate tests the entire surviving set.

## 4. Matching the two overlapping cells

A slot type p is a record r and port j, encoded as 4r+j. Write start(p) for the side departing from j and finish(p) for the side arriving at j. If p and q are the two actual room incidences at a site, the two cells there contain respectively the adjacent sides

    finish(p), start(q)          finish(q), start(p).

Both ordered pairs must extend to a four-side cycle using live records, matching labels and tails, and passing the chain test. The function `neighbours` checks precisely these two extensions for complementary labels. The other sides of the two cells are allowed independent witnesses. We retain the same full records p and q across both cells.

For a set S of slots with a common nonempty label, let N(S) contain every complementary slot compatible with at least one member by this test. If c(p) counts actual occurrences per period, then

    sum over p in S of c(p)  ≤  sum over q in N(S) of c(q).

Indeed each selected occurrence has a distinct mate. Passing to the translation quotient preserves this pairing because matching commutes with translation. A slot that can match several selected types supplies just one partner per occurrence. This inequality is the step missed by a support test that checks each possible side separately.

## 5. Exact certificate and contradiction

The text certificate adds signed integer scores to individual slots. Each line obeys one of three rules.

* **Q w t** adds w at label t and subtracts w at its complement. These fees cancel at every site.
* **B w t g** uses reads 5 and 6 for g=0 or 10 and 11 for g=1. Add w for an entry and exit at that port in the very same run at those reads, with label t. Subtract w at the complementary label whenever those reads are a consecutive exit and entry in that room's full switch list. The credited run goes round its room without any other L anywhere. Its mate must therefore incur this debit. The converse is unnecessary.
* **P w t n p₁ … pₙ** adds w on the indicated set S of n distinct live slot types of label t. Subtract w once at every type in N(S). Section 4 proves the resulting inequality. In particular, two possible partners cannot spend the same occurrence twice.

B and P weights are nonnegative. Each rule has nonpositive total on each actual pair. The verifier checks the line conditions, reconstructs all possible mates needed for each P line, and sums scores by room. All labels receiving nonzero scores are heavy. There are 408 Q, 221 B and 1,154 P lines. With 1,783 weights of absolute value at most 10,000,100, even four times their absolute sum is well within signed 64-bit range. The verifier uses no numerical optimiser or real-valued tolerances. The optimisation used to discover the weights is outside the proof.

| Heavy ports | Minimum sum over a live room |
|---:|---:|
| 0 | 0 |
| 1 | 999,896 |
| 2 | 999,426 |
| 3 | 999,245 |
| 4 | 0 |

Now sum over room classes modulo v. Only finitely many have any nonzero slots. Empty incidences contribute zero and can be dropped in pairs. Every heavy site has two used rooms. Summing by sites gives at most zero. Summing the same incidences by rooms gives at least 999,245 times the number of mixed room classes. Section 1 gives at least one. This contradiction rules out the cap of eleven. In particular there is no speed hypothesis.

## 6. A finite-prefix consequence

**If infinitely many distinct sites ever reach five reads, infinitely many distinct sites reach twelve.** This implication holds for finite planar starts without assuming translation or permanent escape. The [planar argument](README.md) supplies the five-read premise for every finite start.

Take any finite prefix. Write H₅ and H₁₂ for its numbers of distinct sites reaching the indicated thresholds, and F for the number of initially nonzero sites. Mark as exceptional both rooms touching each initially nonzero site or site reaching twelve. Also mark the active room just before the first read (use the initial heading as incoming edge) and the active room after the last move. The number K of exceptional rooms is at most 2F + 2H₁₂ + 2. All other rooms have complete runs with fresh ports and at most eleven reads per port.

Using diagonal room adjacency as the two coordinate axes gives a square grid of room centres. Use maximum coordinate distance in that grid. Every cell incident to a room uses only rooms within distance one of it. After i rounds every actual room at distance greater than i from the exceptional set survives, by the same local induction as before. Assign the verified scores to rooms farther than six and zero to the rest.

If either room at a site has distance greater than seven, all rooms of both incident cells are farther than six. The actual mates therefore pass both extension tests and the pair sum is nonpositive. Any remaining positive contributions can only come from rooms at distance exactly seven. There are at most (15² − 13²)K = 56K such rooms, each with four slots of score at most U = 8,033,054. At most 169K rooms are within distance six. Hence the number M of mixed rooms in the prefix satisfies

    999,245 (M − 169K) ≤ 224 U K,
    M ≤ 1,970 K.

Every column containing a heavy site has at least two vertical edges changing heavy status. Each belongs to a unique mixed clockwise room, with at most two vertical edges per room. There are at most M such columns and likewise at most M rows. Consequently

    H₅ ≤ M² ≤ [1,970 (2F + 2H₁₂ + 2)]².

A bounded number of twelve-read sites would bound the five-read sites in every prefix. This also gives a second way to pass from Section 1 to the main theorem.

## 7. How often must twelve occur in a translating walk?

Write D = max(|vₓ|, |vᵧ|) and now count H₁₂ and M in translation classes of the bi-infinite walk. Mark only rooms touching sites with at least twelve reads. The same radius-six and radius-seven estimates work modulo v, since projecting a square or its boundary to the quotient can only decrease its size. There are at most 2H₁₂ exceptional classes. Thus M ≤ 3,940 H₁₂.

For completeness, the earlier mixed-room bound gives M ≥ D. Rotate the coordinates so vₓ = D. Before any port of a given room has reached five, every entry and exit uses a fresh port. The first run must enter at port 0 after rotating the labels and leave at 1, because any earlier visit to 1 would already have involved this room. A second run must enter at 2 or 3 and can only exit at the other unused port. It can pass 0 and 1 at most once each, even if unfinished. No third run is possible before a fifth read. Thus no port can have two passes through this room before some port reaches five.

At any site's fourth read, its three R turns include two through one of its rooms. A different port of that room must already have reached five. Every fifth event therefore has an earlier fifth event at most one column away. Fifth events exist arbitrarily far ahead by translation of Section 1's example. Time is bounded below in any fixed right half-plane because the walk has positive horizontal drift and bounded deviation. Repeatedly going to an earlier fifth event must therefore cross any prescribed column to the left. Every column contains a heavy site.

In D consecutive columns each heavy column has at least two vertical status changes. These edges are distinct modulo v and each mixed room class accounts for at most two. Combining the bounds gives the conservative estimate

    H₁₂ ≥ ceiling(D / 3,940).

## 8. Replay and scope

The [verification script](verify.sh) rebuilds the table domains and checks their arithmetic in Lean. The kernel checks the finite inequalities and their consequences in the projected model. The physical projection and the enumeration of the domains in [C++](project.cpp) remain outside Lean. See the [main note](README.md) for the scope of each theorem and the [run log](verification.txt) for the counts.
