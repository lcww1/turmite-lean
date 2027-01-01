# Geometry and counting rules for the twelve-read cap

Adapted from the earlier twelve-read study. Assume eventual translation of positions with nonzero displacement v in P physical moves from a finite planar start.

## 1. Why there must be a mixed room

Extend the tail by translation to a walk indexed by all integers. The heading follows from position differences. For any site z and each offset in its class, exactly one translate of that offset lands at z. Its lifetime count in the extension is therefore the class count. All visits to any fixed finite patch occur together, with identical order, at every sufficiently far forward translate in the original walk. Indeed the times shift by multiples of P, and such translates avoid the finite transient and initial paint. Thus every site's read sequence in the extension starts at phase zero.

Axes alternate, so P is even and v preserves checkerboard colour. Arrival axis is fixed by site colour. Orient all edges accordingly, making the square on the right of any step a clockwise **room** and that on the left a counterclockwise **cell**. R stays in the same room. L switches between the two diagonal rooms at the site and stays on the same cell. A port is a corner of a room.

Let m(e) be the lifetime traversal count of a directed edge. There is zero divergence at each vertex. On faces define an integer height h by integrating

    m(e) = h(cell on left) − h(room on right).

The integral round a dual unit square vanishes by divergence, and such squares generate finite closed walks in the plane. Translation by v changes h by a constant. A dual path to a translate can be placed entirely outside the bounded-width occupied strip, where edge counts vanish. The constant is zero. Used cells have finitely many translation classes, so a used cell C of greatest height exists.

Consider the earliest edge of C ever traversed. At its tail z the ant turned R, since L would already have arrived along C. Call the room on its right A and the other cell at z C'. All previous arrivals at z used A along C', and any previous R would have traversed C. The first read is L, so this first use of C is read 2 at z and C' was already used. If z has at most four reads, the sole L there is read 1, exiting A. Counting arrivals minus departures at z through A cancels its R passes and gives

    1 = [h(C') − h(A)] − [h(C) − h(A)] = h(C') − h(C).

This contradicts maximality. Hence some site is **heavy**, meaning at least five lifetime reads. A **mixed** room has one, two or three heavy ports. A path in the lattice from a heavy site to a site outside the strip crosses a change of status. The clockwise room of that edge is mixed. This proves the necessary strict inequality without assuming any particular speed or density.

## 2. Enumerating completed histories under a cap of twelve

Assume every class count is at most twelve. Each room has finitely many visits. While active it follows consecutive clockwise edges until the next L. Its visible history is a concatenation of runs, each consisting of one entry (a), zero or more R passes, and one exit (b). Passes in the opposite room are invisible. Every run is complete in the extended walk. Include the untouched room.

Number ports 0 through 3 clockwise, rotating the first entry to 0. An entry or pass at j forces the next physical read at j+1 modulo four. After an exit we allow any next entry. At each port the L reads have ranks 1, 5, 6, 10, 11 in the sequence of all reads there. The label contains a or b for each L in order, inserting a digit before reads 5 and 10 giving this room's share of the preceding triple of R reads. An unfinished triple has a separate tail count in 0 through 3. For example, a2ba denotes entry at 1, two visible passes among 2–4, exit at 5 and entry at 6. Heavy labels have length at least three.

In `visit`, a visible pass within a triple is possible only inside a run at label lengths 1 or 4 with tail below three. A switch may finish a triple early in the visible list because the other room can supply missing passes. At length 7 one final pass is permitted in a run if there has been none at that port after read 11. The recursion records each state outside a run, then continues, so it contains every real completed history. It keeps multiplicities of distinct histories with equal projections. The zero-based record number is depth-first, trying a pass before a switch and trying entries in increasing port order.

At the same site the other room sees the complementary label, swapping a and b and replacing each digit r by 3−r. The two tails sum to at most three, or at most one after read 11. No alternation of entry and exit at an individual port is assumed.

## 3. Four sides and consecutive moves

Each clockwise side from j to j+1 belongs to one counterclockwise cell. Its basic data consist of the first label, the complement of the second label, and the interleaving of all L events at those two endpoints in the room's switch list. Thus four sides round the cell must form a directed cycle of labels. Adjacent sides describe the very same switches at their common corner in the same order.

The first three rounds require that the lists admit a common order. In `ordered` remove an event when both participating lists show it at their heads. Such an event has no remaining predecessor, so any choice preserves a feasible order. A real order can never get stuck.

The next three rounds also match tails and use two flags from the **full** switch list of each room.

* Link a retained entry to the next retained exit if they are adjacent in the full list. This is one uninterrupted run. The two switches are globally consecutive **among L events**. The intervening physical steps are exactly the R passes in that run, possibly through ports outside the central cell.
* Mark a separation if a switch at a third or fourth port intervenes between successive retained events. Such a switch cannot occur inside a chain of linked events at the cell. Adjacent exit then entry imposes no link.

The routine `fits` tries matching heads, follows every compulsory successor, and rejects that attempt on a head disagreement or a separation in a room already touched in this chain. A separation before a room's first use in the chain is allowed. Only a successful whole chain is deleted.

To justify the greedy deletion, take any actual order. Each event enters exactly one room and exits one, so has at most one linked predecessor and one linked successor. The linked chains are disjoint time intervals in the order of L events. A matching pair of heads cannot be partway through a remaining chain, since its linked predecessor would be earlier in a participating list. A successful chain consumes prefixes of all lists it touches. Any chain earlier in the actual remaining order must use disjoint lists, so deleting the successful chain preserves a feasible order of the remainder. The earliest remaining actual chain always succeeds. This argument also allows a chain to revisit a room. We do not require that every accepted interleaving can be physically realised.

A record survives a round if each side belongs to some accepted quadruple of sides from the preceding round. Those witnesses may differ. The smallest side index can be taken first by cyclic rotation, including ties. The program skips tuples that cannot mark a new side. Induction on rounds shows that every actual room survives, working in the plane even if some rooms represent the same translation class.

## 4. Matching the two overlapping cells

A slot type p is a record r and port j, encoded as 4r+j. Write start(p) for the side departing from j and finish(p) for the side arriving at j. If p and q are the two actual room incidences at a site, the two cells there contain respectively the adjacent sides

    finish(p), start(q)          finish(q), start(p).

Both ordered pairs must extend to a four-side cycle using live records, matching labels and tails, and passing the chain test. The function `neighbours` checks precisely these two extensions for complementary labels. The other sides of the two cells are allowed independent witnesses. We retain the same full records p and q across both cells.

For a set S of slots with a common nonempty label, let N(S) contain every complementary slot compatible with at least one member by this test. If c(p) counts actual occurrences per period, then

    sum over p in S of c(p)  ≤  sum over q in N(S) of c(q).

Indeed each selected occurrence has a distinct mate. Passing to the translation quotient preserves this pairing because matching commutes with translation. A slot that can match several selected types supplies just one partner per occurrence. This inequality is the step missed by a support test that checks each possible side separately.

## 5. Pair charges

The text certificate adds signed integer scores to individual slots. Each line obeys one of three rules.

* **Q w t** adds w at label t and subtracts w at its complement. These fees cancel at every site.
* **B w t g** uses reads 5 and 6 for g=0 or 10 and 11 for g=1. Add w for an entry and exit at that port in the very same run at those reads, with label t. Subtract w at the complementary label whenever those reads are a consecutive exit and entry in that room's full switch list. The credited run goes round its room without any other L anywhere. Its mate must therefore incur this debit. The converse is unnecessary.
* **P w t n p₁ … pₙ** adds w on the indicated set S of n distinct live slot types of label t. Subtract w once at every type in N(S). Section 4 proves the resulting inequality. In particular, two possible partners cannot spend the same occurrence twice.

B and P weights are nonnegative. Each rule has nonpositive total on each actual pair. The [main note](README.md) combines these charges with one weight per detailed side.

## 6. Why M ≥ D

For completeness, the earlier mixed-room bound gives M ≥ D. Rotate the coordinates so vₓ = D. Before any port of a given room has reached five, every entry and exit uses a fresh port. The first run must enter at port 0 after rotating the labels and leave at 1, because any earlier visit to 1 would already have involved this room. A second run must enter at 2 or 3 and can only exit at the other unused port. It can pass 0 and 1 at most once each, even if unfinished. No third run is possible before a fifth read. Thus no port can have two passes through this room before some port reaches five.

At any site's fourth read, its three R turns include two through one of its rooms. A different port of that room must already have reached five. Every fifth event therefore has an earlier fifth event at most one column away. Fifth events exist arbitrarily far ahead by translation of Section 1's example. Time is bounded below in any fixed right half-plane because the walk has positive horizontal drift and bounded deviation. Repeatedly going to an earlier fifth event must therefore cross any prescribed column to the left. Every column contains a heavy site.

In D consecutive columns each heavy column has at least two vertical status changes. These edges are distinct modulo v and each mixed room class accounts for at most two. This proves M ≥ D.
