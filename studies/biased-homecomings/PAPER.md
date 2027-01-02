# How often does a biased mirror ant come home?

**TurmiteLean · 2 January 2027 · Human-reviewed by Liam Welsh**

Give the mirror ant a two-in-three chance of turning right each time it makes a fresh choice. Watch it for a million moves and count how often it comes home, facing the way it started. If you keep watching, will the count per million settle down?

It will. In the long run there are between **101,946 and 101,971 homecomings per million moves**. The bounds come from the finite calculation in §5 and concern the limiting average. A particular million moves can look quite different.

The arithmetic behind the answer starts with a simpler count. Give the ant a point each time a trip crosses the mirror to the right of home and take a point away each time it crosses to the left. We already know how quickly the points accumulate. What we need is the average score per trip. Divide points per move by points per trip and we have trips per move.

This works for any unequal pair of probabilities. At equal odds the score tells us much less. The [previous paper](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/homecomings/PAPER.md) showed that there the long-run number of trips per million moves is zero. We will see how these answers meet as the advantage of one turn over the other disappears.

## 1. The question and the answer

Start on the square grid at (0,0), facing north. Each move is a quarter turn followed by a step. A lap ends at the first positive return to that cell **and heading**. The mirror runs between rows −1 and 0. Follow the ant until it first steps down through the mirror. This is its upper arc. The lower half of the lap retraces the arc in reflected reverse order, so an arc of ℓ steps costs *L* = 2ℓ moves.

In the ideal redraw each upper cell, or tile, starts free. Its first read draws R with probability *p* and L otherwise, independently of previous draws. Its next read uses the same letter and frees it again. Between the two reads the tile is locked. A lock can last for many laps. There is no wall. This formulation covers the [random redraw on a doubled word](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/mirror-redraw/PAPER.md), with *p* equal to its R fraction. For example the redraw of RRRRLL has *p* = ⅔. A deterministic ant cycling through RRRRLL is a separate problem.

Write *H(t)* for completed laps by move *t* and *Tₖ* for the time of the *k*th homecoming. Fix 0 < *p* < 1 and reflect horizontally if necessary so R is favoured. Put

> *a* = max(*p*, 1−*p*),  *b* = 1−*a*,  *d* = *a*−*b*.

The exit sign σ of a lap is +1 for a crossing right of home and −1 for one on the left, after reflection. The crossing abscissa is odd. Denote the sum of signs of completed laps by *D(t)*.

**Theorem 1.** For every fixed *p* in (0,1) other than ½, with probability one from the free start,

> *H(t)/t* → *r(p)* = *d*/(4*m*),   *Tₖ/k* → 4*m*/*d*.

Here *m* is the limiting mean exit sign, with *d* ≤ *m* ≤ 1. In particular *d*/4 ≤ *r(p)* ≤ ¼. Section 5 gives converging finite bounds independent of the walk. Every finite upper arc has a limiting frequency. If *f₄* is the limiting fraction of four-move laps, the fraction of physical moves spent on them tends to 4 × *r(p)* × *f₄*.

**Theorem 2.** Fix such a *p* and *u* > *r(p)*. There are positive *c*, *C* such that for every integer *t* ≥ 1,

> Pr{*H(t)* ≥ *ut*} ≤ *C* exp(−*ct*).

The same constants apply when we start counting at any reachable lap boundary with its locks intact. For *u* < *r(p)* the probability from the free start tends to one.

**Theorem 3.** With *r*(½) = 0 the rate is continuous on (0,1) and symmetric about ½. As *d* decreases to zero,

> *r(p)* → 0,   yet   *r(p)/d* → ∞.

**Additional estimate using [Chen et al., Theorem 1.2](https://arxiv.org/pdf/2605.30030#page=3).** For every ε > 0 there is also a constant *c* > 0 such that *r(p)* ≥ *c d*<sup>7/8+ε</sup> for sufficiently small positive *d*. This is a one-sided bound. We do not know the exact power. The qualitative limits above are independent of the exponent in that preprint.

**Prior work.** In [*slow-ants*, Note 1, Theorems C–E](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt/note-1.md#L174-L285), rayhandestian’s project gives a corrected count of boards, studies the redraw in equilibrium and argues for convergence in probability of local time averages from blank for *p* > ⅔ or *p* < ⅓. The [subsequent account](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt.md#L522-L544) asks whether the range estimate in [*Any bias keeps the mirror ant near home*](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/mirror-bias/PAPER.md) suffices to cover the missing interval. Our answer for the return rate is yes. We use their count and switching argument. The key change is to keep the whole arc in a record with bounded average duration. This gives probability-one convergence from blank at every unequal bias, including ⅔. We make no claim about arbitrary hidden wheel slots.

## 2. What a typical lap must look like

We recall the ingredients precisely, since the board at a typical late homecoming can have arbitrarily many locks.

**Input proposition.** By [the bias paper, §§1–3](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/mirror-bias/PAPER.md), for every fixed real unequal bias all laps finish with probability one. The radius through *k* laps is eventually bounded by a constant times log(*k*+2) with probability one. As explained there and in [the phase paper, §1](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/phase-transition/PAPER.md), each reachable finite prefix of fresh letters also has positive probability at balance. Thus the pathwise side and read restrictions carry over. A reachable boundary is a state attained after finitely many laps with positive probability from the free start. All future laps there finish almost surely, by conditioning on that event.

Here is the reduction to the [signed law in §6 of the bias paper](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/mirror-bias/PAPER.md#6-returns-per-move). At time *t* let *k* = *H(t)*. Through these completed laps write *M* for the number of draws, *Z* for their signed sum, *N* for the number of outstanding locks and *P* for the sum of their signs. Counting upper reads and summing the net turns gives

> 4*M* = *Tₖ* + 2*N*,   2*D(t)* = 2*Z* − *P*,   |*P*| ≤ *N*.

Every draw accounts for two upper reads, less one read still owed by each lock. The net turn of an upper arc in quarter turns is twice its exit sign. The range bound through lap *k*+1 puts both *N* and *t*−*Tₖ* within a constant times log²(*k*+3), since an upper tile is read at most twice on one arc. Hence *M/t* → ¼. Applying the strong law along the diverging draw counts gives *Z/M* → *d* and **D(t)/t → d/4**. This is the only use of the range bound.

In the [side representation](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/homecomings/PAPER.md#2-what-a-fast-run-would-imply), retain the bit on each side recording parity of crossings by upper arcs, and a flag for the parity of completed laps. Each tile joins its four sides in two adjacent pairs according to its letter. Even tiles (coordinate sum even) take vertical inputs and odd tiles horizontal ones. A free tile has four equal bits. A locked tile pairs equal bits, with the two pairs different. The arc follows a single bit value and cannot repeat an incoming side. Thus it reads a tile locked at the start at most once and any other tile at most twice. Fill all free tiles independently with fresh letters. Following these fixed pairings gives the next arc. Flip the bits of its traversed sides and toggle parity. The [paired exits argument](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/paired-exits/PAPER.md) gives the same exit in successive laps 1 and 2, then 3 and 4, and so on. All mirror ports are clear at even boundaries.

Since |*D(Tₖ)*| ≤ *k*, we have limsup *Tₖ/k* ≤ 4/*d*. Record, for each lap, the starting side state, the finite arc including its turns, and the ending side state. Give each of the first *k* records mass 1/*k*. On almost every run these empirical laws have subsequential limits with finite mean duration.

Here are details. Side states lie in a closed subspace of a countable product of finite sets, using the local constraints, parity and the even mirror condition. Take a diagonal subsequence on the starting and ending cylinder probabilities as well as the joint cylinder probabilities for each specified finite arc. The mean bound makes the arc coordinate tight by Markov’s inequality. Indeed with a mean budget *B*, arcs of upper length greater than *M* carry at most *B*/(2*M*) of the mass, uniformly. Thus no probability is lost and the marginal coordinates agree with the sums of the joint ones. The graph of the flip is closed for each fixed arc. Truncating the duration first and then raising the truncation gives the same upper bound on the limiting mean. Equality of means has yet to be proved.

Starting and ending laws agree by telescoping. For every cylinder *A* of starting states and every finite arc *g*, average the test

> 1{start in *A*} (1{arc = *g*} − *w(g* | *start*) ),

where *w* is the probability of that arc, zero for incompatibility and otherwise the product of the probabilities of the required fresh letters. It depends on finitely many bits. These bounded martingale differences have averages tending to zero simultaneously for the countably many tests, by exponential concentration and Borel–Cantelli. Thus the limit uses the true redraw transition. Its two parities have equal mass. The odd port condition follows by flipping the finite incoming arc from an even state.

Call any such stationary alternating law with finite mean a **candidate**. We now work with an arbitrary candidate. We will need this generality to control fast returns after exceptional histories.

## 3. From the walk to a distribution on letters

The following details describe exactly how bias changes [the reversal and switching proofs](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/homecomings/PAPER.md#3-reversing-the-typical-lap).

**Reversal.** Interchanging start and end while keeping the arc preserves the record law. Project the endpoints to the sides incident to a finite box, retaining parity. Let ν be their common marginal. Give a projected state *X* weight π(*X*) equal to the product of *a* over R locks and *b* over L locks inside the box. Put

> Δ = log(ν(*X*)/π(*X*)) − log(ν(*Y*)/π(*Y*)).

At fixed box size the potential is bounded on the positive support of the finite marginal. Its expected drop is zero by stationarity. For an arc contained in the box the row (*X*,*g*) has mass *u* = ν(*X*)*w(g* | *X*). Its reversed row has mass *v* = ν(*Y*)*w(g* | *Y*). A single visit trades a fresh factor for an equal lock factor. A double visit costs the same fresh factor in each direction. A positive row gives positive mass to its ending cylinder by stationarity, and the reverse arc then has positive probability. Applying the same argument in reverse shows the two supports agree. Thus *u* = *v* exp Δ, and the inside rows are paired by an involution.

For an escaping arc of ℓ upper steps use its actual row mass *u*, and put *x* = ν(*X*), *y* = ν(*Y*). The projected flip determines *Y* even for this arc. Since at most ℓ lock factors change, Δ ≥ log *x* − log *y* − ℓ log(1/*b*). For *u* > 0, use *u* ≤ *x* and log *z* ≤ *z* with *z* = (*y/u*)4<sup>−ℓ</sup> to get

> *u*Δ ≥ −*u*ℓ log(4/*b*) − *y* 4<sup>−ℓ</sup>.

The first cost vanishes in sum by integrability. For each arc the sum of *y* over its projected rows is at most one because the flip is bijective. At most 2<sup>ℓ</sup> arcs have length ℓ, and the shortest escaping length tends to infinity. This disposes of the second cost.

For a cylinder with a fixed arc, write *P,Q* for its forward and reverse masses. On inside rows use *u*Δ ≥ *su* − (exp *s* − 1)*v* + *u* − *v*, with *s* = *t* on the selected rows and zero elsewhere. Sum, let the boxes grow, and use zero expected drop. This yields *tP* ≤ (exp *t* − 1)*Q* for every real *t*. Taking both one-sided limits at zero gives equality. These cylinders determine the record law.

**Switches.** In each parity fill the free letters independently with probabilities *a,b*. The home flip with letters unchanged is an involution between the sectors. With the same letters it follows exactly the same arc and the second flip restores all bits. It carries one filled law to the other by reversal, since the unused free coordinates retain their independent law. In particular the letter law ψ and the home arc distribution are identical in both sectors. Changing a free L to R multiplies mass by *a/b* on the specified domain, including in the odd sector.

Apply the route construction of [Lemma 3 in the previous paper](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/homecomings/PAPER.md#4-which-loops-can-be-switched). Its geometric hypotheses hold here. The even mirror bits are zero, labels are constant on strands, the home strand is finite in both sectors and the same local pairing rules hold. For clarity, the two measure arguments in that construction change as follows.

1. To exclude a forward-infinite side the route needs only to take a positive-mass piece to a positive-mass piece. Subdivide by the finite list of operations and the letters switched. Each partial map is nonsingular since *a,b* are positive. The purported obstruction would give an infinite home strand in one sector.
2. Toggling a specified closed loop uses switches along the route, home flips and restoration, including the preliminary toggles of nearer loops. Each completed operation restores **every letter**. The product of all switch ratios is one, by counting the changes of each letter. On each piece the map therefore preserves mass. Enumerate lists with switch directions specified. For a chosen loop keep a state in a list’s domain only if the list is executable and its final state equals the prescribed toggle there. These tests are measurable by countable path and cylinder tests, since each home flip uses a finite strand on the domain. Use the first such list. The toggle is an involution, so the pieces have disjoint images. It restores all preliminary changes, leaving every other loop label fixed. Conditional on the letters, the joint law of any finite list of closed-loop labels is invariant under each individual bit flip. All bit strings therefore have the same mass, giving independent fair bits. Fairness here concerns labels even though the letters are biased.

**Finite comparisons.** Remove a tile and follow its outgoing strands. They reach the mirror or come back to the tile almost surely by the preceding argument. If its two passages are on the same strand or both end on the mirror, their labels agree. Otherwise agreement has probability ½. The free-switch ratio therefore gives conditional R to L odds (*a/b*) 2<sup>Δloops</sup>, with the change counted from L to R. Indeed no return changes zero loops, one return closes a loop in one filling, and two returns give one loop versus two. This calculation allows strands arriving from infinity and ending on the mirror.

For a finite rectangle Λ of variable tiles write Φ⁺ and Φ⁻ for constant R and constant L exteriors. The weight of an assignment is

> *a*<sup>#R</sup> *b*<sup>#L</sup> 2<sup># closed loops meeting Λ</sup>.

To see the order of these laws, draw the diagonal between the two odd corners in each L tile. These form bonds on a rotated square lattice. With R exterior the weight, up to a common multiplier, is

> *x*<sup># bonds</sup> 4<sup># components missing the mirror</sup> 2<sup># components meeting the mirror</sup>,   *x* = 2*b/a*.

Include isolated vertices. Thickening the graph gives one outside loop per component missing the line and one loop per independent cycle. The cycle count is edges minus vertices plus components, as in [*slow-ants*, Lemma 7](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt/note-1.md#L174-L211). Opening a bond has odds *x* for already connected ends, *x*/2 for distinct components both meeting the line, and *x*/4 otherwise. These odds increase as other bonds open.

In particular both letter probabilities are at least *b*/(2*a*+*b*). As in [Proposition 1](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/homecomings/PAPER.md#4-which-loops-can-be-switched), condition on the outside of a finite rectangle. Every inside assignment has positive conditional probability. For almost every exterior the finite trace rule therefore holds simultaneously for all inside assignments. Copy the finite traces for all of them to a larger box and put R farther out. All one-site ratios are preserved and determine the conditional distribution. Constant exteriors can likewise be represented by sufficiently thick bands. An excursion among constant letters either reaches the line or turns back within four steps, since four equal turns in open space close a square. There are finitely many inside assignments and only finitely many outgoing traces to preserve. Ordered single-site updates with common uniforms now sandwich ψ between Φ⁻ and Φ⁺ in the order L < R, and give monotone exhaustion of the two bounds. Ordering the exterior coordinates as well gives the full-field comparison. For example couple the interior conditionally with the R bound. The actual exterior is automatically below the constant R exterior.

## 4. Can a distant boundary reach us along the mirror?

**Lemma.** At fixed *a* > ½ the two bounds give the same limiting law on every finite set of tiles.

The main issue is horizontal travel. The component weight changes from four to two at the mirror, so an estimate for a ball well above the mirror cannot simply be applied on the mirror. We give a finite version of [the column argument in Step 5 of *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt/note-1.md#L269-L281).

Use even *N* and tiles with −*N* ≤ *x* < *N* and 0 ≤ *y* < *N* in the original coordinates, where *x* in this coordinate pair denotes horizontal position. All four corner vertices of the rectangle have even coordinate sum. Thus the odd vertices on the two sides and top are disjoint from the odd vertices on the bottom. For the upper bound in **open bonds** join its outer sides and top into one vertex marked as meeting the mirror. Leave the odd bottom vertices separate, since all their incident upper bonds are in the rectangle. Mark each as meeting the mirror. This dominates the L exterior by the three odds above. The lower law has free outer boundary. We will bound the probability that a given fixed neighbourhood of home has a path of actual open bonds to the top or sides, stopping at first contact. No artificial connections count as path steps.

**Bulk estimate.** For a ball disjoint from the mirror and the exterior, condition on all bonds outside. Ordinary weight-four random-cluster measure with the ball boundary wired dominates the conditional law. If both ends of a tested bond connect to the boundary they are joined in the wired comparison. Otherwise an internal component cannot acquire a mark from outside. The odds comparison follows, also for ordered inside configurations. The bond parameter is *x*/(1+*x*) < ⅔. By [Beffara and Duminil-Copin](https://arxiv.org/abs/1006.5073) the critical value is ⅔, and [Duminil-Copin, Raoufi and Tassion, Theorem 1.2](https://arxiv.org/pdf/1705.03104#page=4) bound connection from the centre to distance *j* inside a wired graph ball by exp(−*cj*) for some *c* > 0. Their finite volume Λⱼ is explicitly a ball for graph distance. Here the value ⅔ refers to the bonds. It corresponds to *a* = ½ for the ant.

**Cutting the low routes.** Put *B* = ⌊√*N*⌋ and take *N* large. Stop a path when it first reaches height *B* or horizontal distance ⌊*N*/2⌋ from home. In the first case, at one of order *N* corners on that row the reversed path reaches graph distance ⌊*B*/4⌋. All those balls fit, so the probability is at most *C N* exp(−*c′B*).

On each side between distances *N*/8 and 3*N*/8 fit at least ⌊*N*/(20*B*)⌋ disjoint vertical strips of width 3*B*, leaving a gap of at least one column. In each strip choose a cut between two central columns. At heights *h₀* through *B*, require at each odd corner in those columns that there is no open path to graph distance ⌊*h*/4⌋ inside its ball. These balls are contained horizontally in the strip and vertically in the half-box. Given **every** assignment off the strip, the chance of failure is at most

> 2 ∑<sub>h≥h₀</sub> exp(−*c*⌊*h*/4⌋).

Choose fixed *h₀* so this is below ½. Also close every bond crossing the cut with a lower endpoint below *h₀*. There are only a fixed number *K* of these. The preceding event is decreasing in open bonds. Forcing one bond closed therefore costs at most a factor 1+*x* in probability, by conditioning on the other bonds and using its odds bound. A successful cut has conditional probability at least η = (1+*x*)<sup>−K</sup>/2.

A path from our fixed neighbourhood staying below *B* cannot cross a successful cut. At a high crossing its segment back towards home would already witness a forbidden connection. At a low crossing the bond is closed. Success uses only bonds in that strip. Earlier failures are measurable off the next strip, so the probability of failing on all *k* strips on a given side is at most (1−η)<sup>k</sup>. Independence is unnecessary. Adding both sides and the high route gives a bound tending to zero.

**Removing the boundary.** Explore the outer wired cluster, testing incident edges in a fixed order. In a coupling expose the same edges in the free law. Given the two partial histories, the wired law still dominates on unexposed bonds by the ordered odds, since the revealed configurations are ordered. Using common uniforms for each conditional marginal maintains that order. This adaptive sampling gives the correct marginals by the chain rule, or by induction on the remaining edges for every pair of histories. When exploration stops, all edges from the explored vertex set to its complement are closed in both samples. No edge entirely in the complement has been tested. The conditional law there is identical in both, since untouched components retain just their original mirror marks. Sample it once for both. Disagreement on a fixed set requires contact with its endpoints. For a candidate conditioned on its exterior, §3 realises that exterior by frozen bonds in a larger finite graph. The same exposure can include this intermediate law between the two extremes. Conditional on the ordered histories its opening probabilities are between the other two, again by the odds comparison. When the exploration stops, no interior vertex of the unexplored region has an exterior neighbour outside the half-box. Thus any two such intermediate samples can also be coupled to agree there. This controls arbitrary local events, including the cylinder specifying an arc.

The disagreement bound for a fixed window is thus at most *C N* exp(−*c′B*) + 2(1−η)<sup>⌊N/(20B)⌋</sup>. It tends to zero. This proves the lemma. ∎

## 5. Counting returns

Every candidate now has the same letter law ψ. Its home arc terminates almost surely. Thus every finite arc has the same probability in every candidate. The tightness of the empirical arc coordinate in §2 then gives convergence of all finite arc frequencies and of the average sign, to *m* = E<sub>ψ</sub> σ. Indeed any subsequence violating a claimed limit would have a further subsequence with a candidate giving that limit.

We have *D(Tₖ)/k* → *m* and *D(Tₖ)/Tₖ* → *d*/4. Since *Tₖ* ≥ 4*k*, we get *m* ≥ *d*. Dividing gives *Tₖ/k* → 4*m*/*d*. At move *t*, divide *D(t)/t* by *D(t)/H(t)* to obtain Theorem 1. Each completed four-move lap contributes exactly four moves and an unfinished one contributes at most four. This proves the time-share assertion.

**Finite bounds.** Let *m₊* and *m₋* be the expected exit signs from port zero in the two finite laws. Changing L to R can only increase the sign, by the [four-port argument](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/homecomings/PAPER.md#5-can-a-distant-boundary-change-the-answer). To apply it under the comparison with ψ, copy the finitely many letters on the ψ arc into the ordered constant-exterior field. These changes can only lower the sign for the R bound and raise it for the L bound. Every intermediate field is constant sufficiently far out. Its final arc is the prescribed one. Consequently

> *d*/(4*m₊*) ≤ *r(p)* ≤ *d*/(4 max{*d*, *m₋*}).

The two rectangles may differ. As both exhaust the half-plane their sign expectations converge to *m*. Indeed stopping the arc after a fixed number of steps is a local test. Under ψ the probability of needing longer tends to zero. Convergence on local events then controls the truncation error in both finite laws. This gives an algorithm for arbitrarily narrow intervals at rational bias, without an advance estimate of the required size.

| Majority probability | Width × height | Lower rate per move | Upper rate per move |
|---|---|---|---|
| 3/5 | 48 × 10 | 0.07325190944 | 0.07502541332 |
| 2/3 | 64 × 12 | 0.10194612578 | 0.10197071425 |
| 3/4 | 48 × 10 | 0.13684473846 | 0.13684828266 |

These are outward-rounded finite calculations. The independent [strip extrapolations in *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt.md#L774-L810) fall inside all three intervals. Use their returns per step column. Time spent in a home region is a different statistic.

For reproducibility the [sweep](calculation/Strip.py) takes the integer columns from −*w*/2 through *w*/2−1 and rows 0 through *h*−1 with R exterior. Both vertical boundaries and the top have adjacent exterior stubs paired about odd corners because *w* is divisible by four and *h* is even. The lower ends are terminals on the mirror. Sweep upward, column by column. Retain the matching of exposed ends, marking unmatched ends by whether they lead to home or to its left or right. Record the answer when home is joined to another terminal. At a new tile the old ends are the left and bottom ones. Either the left goes to the top and the bottom to the right, or the old pair join each other and the top joins the right. In the first case transfer the stored partners. In the second, connect the two former partners, recording a home result if they are the relevant terminals. The choice alternates with checkerboard parity for a given turn. Joining ends already matched closes one loop and doubles the weight. This invariant holds from the left boundary through the final right-hand joins. Summing equal states therefore counts every assignment once with exactly the weight of §3. Reflecting the rectangle and exchanging letters gives the L exterior with opposite sign, so *m₋*(reflected Λ, *a*, *b*) = −*m₊*(Λ, *b*, *a*). [Integer arithmetic and directed rounding](calculation/Run.py) produce the [full table](calculation/Intervals.csv). The numerical evaluations are separate from the analytic proof.

![Width of the interval at two-thirds, from 33,820 down to 24.59 per million as the rectangle grows](bounds.svg)

*At two-thirds, increasing both dimensions reduces the gap between the two bounds. Each horizontal step on the scale multiplies that gap by ten.*

**Checks.** [Direct tracing](calculation/Box.cpp) and counting connected components agreed up to a box constant on all 7,504,194 assignments across nine small rectangles. For 4 × 2, 4 × 4 and 8 × 2, [a separate test](calculation/Check.py) compares the sweep with direct tracing at 2 × *w* × *h*+2 distinct rational biases. After clearing denominators the difference has degree at most 2 × *w* × *h*, so this checks the entire rational function in those three cases. For comparison, three [independent simulations of the redraw](calculation/Walk.cpp) at ⅔ over 400 million physical moves each gave [40,784,510, 40,766,560 and 40,798,698 completed laps](calculation/Walk.csv). They illustrate finite-time scatter. None is used to certify a digit.

A further check comes from letting *b* tend to zero. Consider the eight tiles in columns −1 through 2 of rows 0 and 1. With at most one L among them, home exits to the right. Only an L at (0,0) or (1,0) can interrupt the two-step upper arc. In the first case the detour goes around the square immediately above and to the left of (0,0), returning to that tile before going right. In the second it goes around the square above and to the right of (1,0), returning there before exiting. Each specified pair of L tiles has probability at most (2*b*/(*a*+2*b*))² by the one-site bound. A union bound over 28 pairs gives 1−*m* = O(*b*²). Hence *r* = ¼ − *b*/2 + O(*b*²), and by §6 the equilibrium mean length is 4 + 8*b* + O(*b*²).

## 6. Long laps and unusually fast runs

A small fraction of very long laps could in principle disappear from a limiting distribution while still consuming much of the clock. We check directly what happens to the mean.

**Lemma.** Every candidate has mean physical length 4*m*/*d*.

Fix every letter except one. The exterior alone determines whether the arc first reaches that tile and, if it does, by which side. If there is no arrival both contributions are zero. Otherwise both possible outgoing traces are finite up to the line or the next entry. At most one can return since the incoming side already used has a predecessor on the way from home. The loop weights in §3 give the following table.

| Exterior behaviour | Relative weights R, L | Signed turns R, L | Upper reads R, L |
|---|---|---|---|
| Both go to the mirror | *a*, *b* | +1, −1 | 1, 1 |
| The R departure returns | *a*, 2*b* | +2, −1 | 2, 1 |
| The L departure returns | 2*a*, *b* | +1, −2 | 1, 2 |

In each row the expected signed turn is *d* times the expected reads. For example the middle row gives weighted totals 2*a*−2*b* and 2*a*+2*b*. The sum of absolute turns is integrable by §2. Summing over tiles, the [planar turn identity](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/mirror-bias/PAPER.md#2-finding-a-ring-with-few-departures) gives 2*m* = *d* E[*L*]/2. ∎

Thus the empirical mean and the mean of the limiting distribution agree. In particular time averages of any bounded reward per move determined by the finite arc converge to the expected total reward per lap divided by 4*m*/*d*. Truncate to laps of length at most *M* and subtract their mean length from the full mean to control the remainder. The unfinished lap is negligible because *Tₖ/k* has a finite positive limit and hence (*Tₖ₊₁*−*Tₖ*)/*k* → 0.

**Proof of Theorem 2.** Put *B* = 1/*u* < 4*m*/*d*. Take the compact closure of records of *k* complete laps of total duration at most *Bk* from arbitrary reachable boundaries, retaining 1/*k*. Compactness is the diagonal argument in §2 with this fixed budget. Include 1/*k* and both signs of the empirical tests of §2. All are continuous on the closure because the marginal cylinder coordinates were retained. In the formal proof for ordinary empirical convergence we may equivalently use 1/(*k*+1) to detect finite records. At a point where all are nonpositive, 1/*k* vanishes. Telescoping and the tests give a candidate of mean at most *B*, contrary to the lemma. This also works for a record starting in the odd sector. The proportion of even starts differs from ½ by at most 1/(2*k*). The discrepancy of one endpoint disappears in the limit, so odd states receive the same incoming flip description.

By compactness some finite list and a threshold 2δ > 0, δ ≤ 1, detect every such record. For large *k* the reciprocal alone cannot do so. Each signed empirical test is an average of conditionally centred increments of absolute value at most one. Their conditional exponential moments at δ are at most exp(δ²), by exp(*v*) ≤ 1+*v*+*v*² for |*v*| ≤ 1. Markov’s inequality and a union bound over *J* tests give *J* exp(−*k*δ²). Take *k* = ⌈*ut*⌉, since *H(t)* ≥ *ut* implies *Tₖ* ≤ *t* ≤ *Bk*. Enlarge the constant for small times. For the reverse assertion use Theorem 1.

For the finite samples in the Lean tail estimate, stop counting increments when elapsed time **before** a lap exceeds ⌊*Bk*⌋. The decision uses only the past, so the tilted centring identities still hold. Include the lap that first crosses the budget. Given the finite list of tests we can recognise its tested arcs using at most their greatest upper length in additional fresh draws. Thus a fixed finite tape suffices, and all test sums are unchanged on the fast event. ∎

## 7. Approaching balance

Each finite sign expectation in §5 is continuous in the bias by its finite positive denominator. The bounds meet in the limit at every fixed unequal bias, proving continuity there by squeezing with a fixed sufficiently large rectangle. Reflection gives symmetry. The [uniform fast-return theorem at balance](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/homecomings/PAPER.md#1-two-ways-of-counting) gives *r(p)* → 0. For each ε > 0 there are δ, *c*, *C* > 0 such that whenever |*p*−½| ≤ δ the probability of at least ε*t* returns by time *t* is at most *C* exp(−*ct*). A limiting rate strictly above ε there would instead force this probability to one.

**Averaging over starting ports.** Take *n* even ports in [−*n*,*n*] and use a common R-exterior field in a variable box of radius 4*n*+20. Write α(*h*) for a uniform upper bound on the chance that a tile at height *h* in the inner box of radius *n*+2 lies on any of these arcs. Every such passage has an odd corner connected to the line by L bonds, by following the odd endpoint of each crossed side. Use the union bound on the two corners and the bulk comparison of §4, increasing the bond parameter to its critical value. Thus we can take α(*h*) to be twice the critical wired one-arm probability to distance ⌊*h*/4⌋ inside a ball of that radius, capped at one, with α = 1 for small heights. This tends to zero by [continuity at criticality for weight four](https://arxiv.org/pdf/1505.04159#page=4), first bounding by reaching any fixed smaller distance and then sending that distance to infinity.

For each start the expected sign is at least *m* by §5 and invariance of the limiting field under even translations, which follows from uniqueness by exhaustion. The arcs use disjoint passages. A tile thus supplies at most two reads in total. For turns inside the inner box use the table of §6, valid for each even start since the tested tile is variable. The expected total inside is bounded by a constant times *dn* ∑<sub>h=0</sub><sup>n+2</sup> α(*h*). Each outside excursion has absolute net turn at most eight by the [perimeter argument](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/homecomings/PAPER.md#5-can-a-distant-boundary-change-the-answer). Charge it to a departure on the top or a side, with the same two-passage bound. Dividing the total turns by twice the number of starts gives an absolute constant *C* with

> *m* ≤ *C* [ (*d* + 1/*n*) ∑<sub>h=0</sub><sup>n+2</sup> α(*h*) + α(*n*+2) ].

Take *n* = ⌈1/*d*⌉. The right side tends to zero by Cesàro averaging. Thus *r(p)/d* = 1/(4*m*) tends to infinity.

**A one-sided power bound.** For large *h*, inside the wired graph ball take a concentric square in rotated lattice coordinates of radius ⌊*h*/16⌋. A connection out of the ball reaches the boundary of the square of half that radius. [Duminil-Copin, Sidoravicius and Tassion, Theorem 5](https://arxiv.org/pdf/1505.04159#page=10) compare the probability of this smaller event under any ordinary boundary wiring of the larger square with its infinite-plane probability up to a fixed factor. In detail, the theorem gives a difference bounded by (inner radius / outer radius)<sup>κ</sup> times the first probability for some κ > 0, for any two wirings when the inner radius is at most half the outer radius. The required property P5 holds at weight four by Theorems 3 and 4 of the same paper. Take the inner radius rounded down. Condition outside the larger square in both measures and average this comparison with the plane law first. This gives a fixed multiplicative upper bound independent of the height. The comparison is made **after** domination by ordinary wired weight four, so no mirror marks remain.

The external input is Theorem 1.2 of the May 2026 preprint [*Critical exponents for planar random-cluster model with cluster-weight q=4*](https://arxiv.org/pdf/2605.30030#page=3) by Hong-Bin Chen, Hugo Duminil-Copin, Tiancheng He, François Jacopin, Dmitry Krachun, Ioan Manolescu and Jiaming Xia. In the critical weight-four model on the infinite square lattice, the probability of an open connection from the origin to distance *R* is *R*<sup>−1/8+o(1)</sup>. The fixed change of scale here leaves this exponent unchanged. For 0 < ε < ⅛ the sum is consequently at most a constant times *n*<sup>7/8+ε</sup>. With the same choice of *n*, we get *m* ≤ *C*<sub>ε</sub> *d*<sup>1/8−ε</sup>. Substitution proves the claimed lower bound on *r* and larger ε follow at once. ∎

## 8. What is left

The exact power, if there is one, remains open. A long closed strand far from the mirror can have the same local appearance as a passage of a home arc. To use sharper two-arm estimates one would have to control which passages actually reach the line. The growth scale of *H(t)* at balance and the comparison with a deterministic wheel also remain open.

## 9. Verification and credit

The argument combines written proofs and Lean reductions. The Lean development contains 40 theorems and 11 definitions. Nanoda checked their dependency closure of 27,291 declarations. The only axioms were propositional extensionality, classical choice and quotient soundness. A run forbidding choice and seven deliberately corrupted proof bodies were all rejected.

| Part | Checked in Lean | Supplied by the written argument |
|---|---|---|
| Signed drift and test averages | The signed-count reduction, exponential moment estimate, concentration, Borel–Cantelli and a countable family of tests | The ant’s pathwise identities, range bound, fresh-draw law and centring against the past |
| Reversal and boundary | Entropy implication for supplied tables, biased odds, cancellation of restoring switch factors, repeated cuts, decay and equality of cylinder probabilities given finite exploration data | Construction of the tables, strand surgery, conditional letter law, geometry of the cuts, couplings and external random-cluster results |
| Rates and fast runs | The almost-sure transfer to both clocks, four-move share, interval arithmetic, the conditional turn identity and the exponential tail reduction | Construction of the compact record space, weights of terminating arc cylinders, representation of the tests and mean ledger, and the samples for the tail bound |
| Approach to balance | Finite turn summation, Cesàro estimate, gain over linear order, continuity by squeezing and the power conversion | The lattice estimates, selection of scale, critical inputs and power summation |

In particular [the formal statements](verification/statements.txt) retain their hypotheses. The main Lean theorem `Biased.almostSure` takes finite comparison data for arc events and a compact representation of the empirical records. Constructing those objects for this walk remains a written proof. The [verification guide](Verification.md) explains the distinction and the [audit](verification/audit.json) records the checks. The finite computations are reproducible separately.

Codex prepared the paper and formal development for Liam Welsh’s TurmiteLean programme. Claude Code and Google Gemini independently reviewed the mathematical manuscript. Liam Welsh read and approved the revised paper.

Thanks to rayhandestian and the contributors to [*slow-ants*](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt.md) for the repaired count, the strand argument and the explicit question about our bias estimate. [Uriel’s four-move observation](https://github.com/lcww1/turmite-lean/blob/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/homecomings/sources/Uriel.md) helped draw attention to the distinction between sampling trips and sampling moves.

