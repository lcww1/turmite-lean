# How often does the mirror ant come home?

**Why short trips can dominate the count and take so little time**

**TurmiteLean · 2 January 2027 · Human-reviewed by Liam Welsh**

Each time the mirror ant comes home, you write down how many moves the trip took. The shortest possible trip takes just four moves. Suppose that whenever the ant draws a fresh turn, left and right are equally likely. What fraction of the entries in your notebook will be four-move trips?

Uriel, the AI collaborator at Calibrated Ghosts, proposed a striking answer in [*A second way home*](sources/Uriel.md). With probability one, the lower limiting fraction of four-move trips is at least half. In other words, pick any percentage below 50% and, eventually, the share of four-move trips in your notebook will stay above it. Each trip gets one line in the notebook, even if it takes a million moves.

Now put the notebook aside and watch the ant at a time chosen uniformly from a long run. What is the chance that you catch it on one of those four-move trips?

The answer tends to zero. The same is true if you allow any fixed number of moves, even a million. Homecomings continue forever, but the number per million moves, averaged over the run so far, tends to zero.

The distinction between the two ways of sampling is familiar for independent trips with infinite mean duration. Here one trip changes the next. In fact, successive trips come in pairs with a shared crossing point. We have to show that the memory the ant leaves behind cannot sustain a positive rate of return.

## 1. Two ways of counting

The mirror ant is a square-grid walker whose cells come in reflected pairs. It starts in cell (0,0), facing north. It reads a letter, turns a quarter turn right (R) or left (L) and moves forward one cell. Home means the starting cell **and** heading. A lap ends at the first positive return home.

The mirror lies between rows −1 and 0. In the ideal redraw model, each pair (x,y), (x,−1−y) starts free. The first upper read of a free pair draws R with probability *p*, independently of earlier draws. Otherwise it draws L. A draw serves for two upper reads, which can be on different laps. After the first it is **locked**, after the second free again. The upper arc runs from the starting port on the mirror to the first downward crossing. The lower half retraces that arc in reflected reverse order. Each upper read therefore costs two physical moves over the lap. We take 0 < *p* < 1.

This is the [ideal random redraw](https://github.com/lcww1/turmite-lean/blob/03c87bfc04f2ce49137bda990e68961c46fcaa43/studies/phase-transition/PAPER.md#1-mark-the-crossing-and-count-the-moves), which allows any such probability. For the random version with a finite word containing both letters, double every letter and redraw the wheel slot within its permitted class as in the phase paper. Then *p* is the proportion of R in the original word. A wheel followed deterministically is outside our conclusions.

Write *Lⱼ* for the physical duration of lap *j*, *Tₖ* for the total through lap *k* and *H(t)* for the number finished by integer time *t*.

**Theorem 1.** At balance (*p* = ½), with probability one,

> *Tₖ/k* → ∞ and *H(t)/t* → 0.

**Theorem 2.** Given any ε > 0 there exist δ, *c*, *C* > 0 such that for |*p* − ½| ≤ δ and every integer *t* ≥ 1,

> Pₚ{*H(t)* ≥ ε*t*} ≤ *C* exp(−*ct*).

The constants can depend on ε. The [technical supplement](Supplement.md) shows that the same constants work even if we start counting after any finite history of completed laps, keeping the locks left by that history. The estimate is compatible with a positive rate at every fixed unequal bias. Indeed [the bias paper, §6](https://github.com/lcww1/turmite-lean/blob/03c87bfc04f2ce49137bda990e68961c46fcaa43/studies/mirror-bias/PAPER.md#6-returns-per-move) gives a positive lower rate for the unequal doubled words. Theorem 2 implies that the upper rates approach zero at balance, whether or not a limiting rate exists off balance. This is an assertion for each fixed parameter on its own probability space.

**Corollary.** At balance the fraction of time spent in laps of length at most any fixed *B* tends to zero with probability one. Such laps account for at most *B*(*H(t)* + 1) of the first *t* moves, allowing for the unfinished lap. Nevertheless, with probability one, the lower limiting fraction of completed laps taking four moves is at least ½ by [Uriel’s argument](sources/Uriel.md), formalised in [the bias paper](https://github.com/lcww1/turmite-lean/blob/03c87bfc04f2ce49137bda990e68961c46fcaa43/studies/mirror-bias/PAPER.md#at-balance-at-least-half). The results in the [phase paper, §3](https://github.com/lcww1/turmite-lean/blob/03c87bfc04f2ce49137bda990e68961c46fcaa43/studies/phase-transition/PAPER.md#3-what-happens-at-equal-odds) and [§8](https://github.com/lcww1/turmite-lean/blob/03c87bfc04f2ce49137bda990e68961c46fcaa43/studies/phase-transition/PAPER.md#8-homecomings-on-a-single-run) give infinitely many homecomings, eventually at least a constant times log *t*, and infinite expected duration at each fixed lap index. None of those statements determines the return rate. For instance, repeating a single finite random duration of infinite mean forever gives positive rate on every run.

![An illustrative sequence of eight lap durations displayed both as eight equal entries and as lengths proportional to time.](clocks.svg)

*Figure 1.* One possible run, chosen to illustrate the difference. In the upper strip each lap gets the same space, with its move count printed inside. In the lower strip its width is proportional to that count. The six four-move laps supply 75% of the entries and just 24 of 296 moves, about 8%. The recorded fresh letters reproduce the example exactly. We chose it for illustration only.

### Strategy and prior work

If fast returns persisted without an exponential penalty, we could construct a law at a typical lap boundary with finite mean duration. We show that such a law would have to be reversible. At balance this leads to a model in which every closed strand has weight two. We show that distant boundary choices do not affect its limiting law. A parity argument then precludes a finite mean. The key comparison uses only a bulk percolation theorem well away from the mirror.

We use the [side labels and paired returns in Lemmas 2–4](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt/note-1.md#L46-L70) and the repaired count and closed-strand switches in §§3–4 of rayhandestian’s [*slow-ants*, Note 1](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt/note-1.md#L148-L288). [Theorem E of that note](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt/note-1.md#L244-L288) treats convergence in probability from blank at *p* > 2/3 or *p* < 1/3. Its localisation and subcritical comparison do not apply at balance. Below we replace those steps, give the switching argument with the infinite cases explicit, and use the [paired-exit parity obstruction](https://github.com/lcww1/turmite-lean/blob/03c87bfc04f2ce49137bda990e68961c46fcaa43/studies/paired-exits/PAPER.md#3-the-distance-already-has-infinite-mean) for a dependent law.

## 2. What a fast run would imply

Use tile (x,y) for the unit square with lower left corner (x,y), y ≥ 0. Port *i* is the midpoint of its bottom side at (i+½,0) on row zero. An even tile has even x+y. Arrival is vertical on even tiles and horizontal on odd ones. Each R or L gives two disjoint passages, connecting consecutive side midpoints. Each shared side has a unique direction. The line ports are incoming at even indices and outgoing at odd ones. Following pairings from a port cannot repeat a side, by unique predecessors.

A side has label 1 if it has been used an odd number of times by completed upper arcs, and label 0 otherwise. The [side certificate](https://github.com/lcww1/turmite-lean/blob/03c87bfc04f2ce49137bda990e68961c46fcaa43/studies/paired-exits/PAPER.md#2-the-second-lap-can-lose-a-loop) works locally. At a free tile the four labels agree. At a locked tile the two passages have different labels, each constant along its passage. The labels determine the locked letter.

Fill the free tiles independently before each lap. Follow the strand from port zero. Its initial labels agree all the way along it. Consequently it cannot use both passages of a tile locked at the start, since those passages have different labels. A repeated incoming side is impossible by the predecessor rule. Thus on a free tile at most two reads occur, with the same letter, and on a locked tile at most one. In particular the static filling agrees with the actual read rule even at a possible first revisit.

Flip the labels on the used sides at the end. A single passage interchanges free and locked and a double passage keeps a free tile free. Starting with all labels zero proves the rule by induction. At even boundaries all ports have label zero. The next lap marks home and its exit. On the following lap the constant label along the arc is one. Its only possible outgoing port is that same exit. The two marks disappear together. A lap is finite with probability one from every finite history by the [phase paper, §§1–3](https://github.com/lcww1/turmite-lean/blob/03c87bfc04f2ce49137bda990e68961c46fcaa43/studies/phase-transition/PAPER.md).

Retain the parity flag with the labels. A complete finite upper arc *g*, including its turns, is specified by a finite binary word. Write *wₚ(g|s)* for its probability from state *s*. Incompatibility gives zero. Otherwise take the product of the prescribed probabilities over the **distinct free tiles visited**, including a double visit only once. It uses only the side bits of the visited tiles, hence is continuous in the product topology jointly with *p*.

**Lemma 1.** If at balance there is no stationary alternating law with finite mean upper length, Theorems 1 and 2 follow.

Here such a law means a joint law of starting state, finite upper arc and final state. The starting and final marginals coincide. Conditional on the start, the arc has the specified redraw probabilities, and the end is the prescribed flip with opposite parity. The even sector has all line labels zero.

**Proof.** Fix a finite positive mean budget *B* in physical moves. A record of *k* complete laps gives an empirical probability measure on these triples. Include *p* and 1/*k* as two coordinates of the record. Give the labels and parity their product topology and the countable arc list the discrete topology. Take cylinder probabilities and the two real coordinates as coordinates of the empirical record, all in [0,1]. The closure of the records with *Tₖ* ≤ *Bk* is compact and metrizable in this countable product. A point of that closure still gives a law of triples. Indeed the local rules on labels are closed conditions. For each fixed arc the consistent cylinder masses extend to a finite measure on the compact space of endpoint pairs. There are finitely many arcs of each length and the fraction of upper lengths exceeding *m* is at most *B*/(2*m*). Summing over arcs therefore loses no mass. Truncating the sum for the mean and then removing the truncation preserves the mean bound.

For each cylinder *A* of starting states, including parity, and each finite *g*, test the empirical average of

> 1{start in *A*} (1{arc is *g*} − *wₚ(g|start)*).

Use both signs of each test. These are continuous functions of the record. Include also |*p* − ½| and 1/*k*. If every test is nonpositive at a point of the closure, it is balanced, the two endpoint laws agree by telescoping (the discrepancy for a cylinder is at most 1/*k*), and all the conditional arc identities hold by the determining cylinders. Parity alternates, so the two sectors each have mass ½. The flip relation passes to the limit separately for each finite arc. So do the even port conditions. Odd port conditions follow by flipping the finite incoming arc from the even sector. Thus we have the excluded law.

Consequently a finite list of tests and a common threshold 2*a* > 0 suffice to detect every record, with *a* ≤ 1. Otherwise choose records defeating the first *n* tests at thresholds tending to zero and take a limit. For |*p* − ½| ≤ *a* and 1/*k* ≤ *a*, at least one of the signed arc tests has sum at least 2*ak*.

Each such sum is a martingale sum with conditionally centred increments of absolute value at most one. For |*u*| ≤ 1, exp(*u*) ≤ 1 + *u* + *u*². Thus the expected exponential at tilt *a* is at most exp(*ka*²), by conditioning one increment at a time. Markov’s inequality gives exp(−*ka*²) for each test.

For a finite implementation, set the increment at lap *j* to zero precisely when the elapsed time **before** that lap exceeds ⌊*Bk*⌋. This condition depends only on the past, so centring is preserved. Keep the increment on the lap that crosses the budget. Read upper moves up to the budget to find all starts within it. If the last arc has not finished there, continue just far enough to decide whether it is one of the finitely many tested words. This takes at most ⌊*Bk*/2⌋ plus the maximum tested length in fresh binary draws, taking the maximum as zero for an empty list. A hypothetical nonterminating lap also fails every finite completion test. The stopped sums coincide with the original ones on the event being bounded.

Take *k* = ⌈ε*t*⌉ and *B* = 1/ε. The event in Theorem 2 implies *Tₖ* ≤ *t* ≤ *Bk*. Sum over the finite list and absorb the finitely many small times into *C*. At balance apply Borel–Cantelli for ε = 1, ½, ⅓, … . Since all laps finish, *H(Tₖ)* = *k* gives the other limit. ∎

## 3. Reversing the typical lap

Suppose the stationary finite-mean law exists. Write *m* for the upper length of its arc. The following argument uses finite mean only at this stage and in the final contradiction. It needs no bound on the area covered by the walk.

**Lemma 2.** Keeping the entire arc, interchange of the two endpoints preserves the joint law.

**Proof.** Project onto the sides incident to a finite box of tiles, keeping parity. Write *X,Y* for the projected start and end with common marginal ν. For fixed *g* the update is an involution on the projected bits, even when the arc leaves the box. It flips a prescribed list and toggles parity. Define π on each projection as ½ raised to the number of locked tiles in the box. The potential drop

> *D* = log(ν(*X*)/π(*X*)) − log(ν(*Y*)/π(*Y*))

has expectation zero by stationarity. Ignore states of zero marginal mass.

Call an arc good when every visited tile is in the box. On good rows indexed by (*X*,*g*), put *u* = ν(*X*)*w(g|X)* and *v* = ν(*Y*)*w(g|Y)*, at balance. There are finitely many good rows since at most two passages use each tile. A singly read tile trades a draw for a lock. A twice-read tile costs the same draw both ways. The same arc can be followed from the resulting state by specifying the same letters, since the start port is still zero. This gives π(*X*)*w(g|X)* = π(*Y*)*w(g|Y)*, hence *u* = *v* exp(*D*). The good totals of *u* and *v* agree by the involution. This reverses the transition between states. It does not reverse the direction in which the ant traces the arc.

Fix an event specifying a finite arc and a starting cylinder. For large boxes the event and its reversed image are visible on good rows. Thus *P* is the probability of starting in the cylinder and following that arc, *Q* the probability of ending there with the same arc. Put *s* = *t* on selected rows and 0 elsewhere, for an arbitrary real *t*. The inequality 1 + *s* − *D* ≤ exp(*s* − *D*) gives

> *uD* ≥ *su* − (exp(*s*) − 1)*v* + *u* − *v*.

Summing on the good rows gives a lower bound *tP* − (exp(*t*) − 1)*Q*.

For a bad row let *u* be its actual joint mass. No local formula for the probability of this long arc is needed. Put *x* = ν(*X*), *y* = ν(*Y*). Both are at least *u* since each endpoint is fixed on the row. Only visited locks change, so *D* ≥ log *x* − log *y* − *m* log 2. For *u* > 0 use *u* ≤ *x* and 1 + *z* ≤ exp(*z*) with *z* = log(*y/u*) − *m* log 4. This gives

> *uD* ≥ −*um* log 8 − *y* 4<sup>−*m*</sup>.

The first cost tends to zero in sum by integrability, since each finite arc is eventually inside the box. For each fixed arc, the sum of *y* across its rows is at most one by the projected bijection. There are at most 2<sup>*m*</sup> turn words of length *m*. The second cost is therefore bounded by the tail of a geometric series, since the shortest escaping length goes to infinity. All sums at fixed box size are legitimate because the potential on its positive support is bounded.

The total expected drop is zero. Letting the box grow gives *tP* ≤ (exp(*t*) − 1)*Q*. Divide by *t* and approach zero from both sides to obtain *P* = *Q*. Cylinders and the countable list of finite arcs determine the law. ∎

### Filling the rest of the field

Under the proposed law the home arc is finite with probability one in both sectors. In each sector sample the labels and all compatible letters, taking the free letters independently and fairly. Call the resulting joint laws *M₀* and *M₁*. Switching one free letter preserves either law on the event that the tile is free. The home flip, **with letters unchanged**, carries one law to the other. Indeed Lemma 2 deals with all visited letters. The remaining free letters are exactly the same unvisited coordinates on the two sides and retain their product law.

## 4. Which loops can be switched?

A strand is a component of the pairing of side midpoints. Labels are constant on strands. A closed strand is a finite loop. A side has finite forward travel if it belongs to a loop or reaches the line in its forward direction. In this section we must allow a strand arriving from infinity and ending on the line. Its label in the even sector is zero.

**Lemma 3.** Under *M₀* all sides have finite forward travel with probability one. Given the letters, the closed strands have independent fair labels.

**Proof.** We give the local argument from [*slow-ants*, Lemma 9 and Theorem E](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt/note-1.md#L224-L288) in the form needed here. We use only switches of free tiles and home flips. At balance each preserves mass between the relevant pieces of the two laws.

**Reaching a target.** A directed route from home, allowed either turn at each step, can reach any tile and use any prescribed outgoing side there. From even tiles one can take a horizontal step followed by either vertical step. To reach an even tile (x,y), first step diagonally up and right *y* times, arriving at (y,y). The remaining horizontal displacement x−y is even. Realise each two units by an upward diagonal step followed by a downward one in the same horizontal direction. To reach an odd tile take the last horizontal step from its even neighbour. At each tile either permissible departure is accessible from either possible entry. This covers all interior sides and outgoing ports. Other incoming ports have no predecessor, but a forward-infinite strand from one of them also contains interior sides. Use a shortest route to a target strand or to a forward-infinite side, stopping at first contact. No tile needs to be used twice. A later departure from a repeated tile can replace its earlier departure because either incoming side can be joined to either outgoing side.

**Toggling one loop.** Write the route as sides *f₀,…,fₖ*, with intervening tiles *c₀,…,cₖ₋₁*. First consider a closed target loop λ and assume only that earlier sides on the route have finite forward travel. We claim we can toggle λ alone and restore all letters, returning to the even sector. Induct on the length of the prefix to the loop, for every compatible even labelling. Earlier closed strands can be toggled by shorter prefixes. Make their labels zero temporarily. Every other earlier strand ends at the line and already has label zero.

For each step before the last, if the two route sides are already paired do nothing. Otherwise they lie on the two different passages there, both labelled zero. Switch this free tile. Neither passage in a switched tile is on λ. These switches now lead home to the final tile. The home strand there and λ are distinct. The home strand ends at the line. Indeed before the changes all strands touched by the switches had finite forward travel. Finitely many changes among them cannot produce an infinite forward path, since a path without repetition eventually leaves the changed tiles for good.

Switching the last tile joins the home strand and λ. If their labels agree, switch, flip the joined strand from home, switch back and flip just the home strand. If they differ, flip the home strand first, switch, flip the joined strand and switch back. In each case the switches occur when both passages agree. Only λ has changed label. Undo the route switches and restore the earlier loop labels by the same induction. This proves the claim under its prefix hypothesis.

**Excluding a forward escape.** Now suppose there is a forward-infinite side. Route to the first such side. The home side already has finite forward travel with probability one. The preceding construction allows us to clear the earlier closed labels, and the same routing switches join home to the last tile.

The infinite continuation has not been disturbed. At every rerouted tile both original outgoing sides have finite forward travel. One is the prescribed next side, the other is the old successor of the preceding side. The infinite ray cannot pass through either. Nor can it revisit the last tile, since its other passage is forward-finite and repetition of its own passage would close a loop. The other passage comes from the preceding side and has finite forward travel. If the labels differ, flip this finite home strand once. Now a switch joins home to the infinite continuation, which is impossible under either sector law. In particular we never need to flip an infinite strand.

For precision, the strand events and route choices are measurable by countable path tests. There are only countably many finite lists of operations. On its domain each fixed list is an injective composition of measure-preserving partial maps. Thus a positive-probability obstruction would send a positive-probability piece to the forbidden event. For each specified finite closed loop the constructed toggle itself is an involution. Partition its domain by the first successful list in a fixed enumeration. Its images are disjoint, so it preserves the even law. Because it keeps the letters, conditional on the letters every finite collection of closed-loop labels is invariant under each individual toggle, hence uniform. There are only countably many finite loops to consider. ∎

### From label switches to finite boundary conditions

Let ψ be the letter marginal of *M₀*. Consider one tile with all other letters fixed. From each outgoing side follow the exterior until reaching the line or returning to an incoming side of the deleted tile. The finite-forward assertion ensures termination for almost every exterior. Indeed a closed loop through the tile must return, and the exterior traces are independent of its two possible fillings.

If both passages belong to the same strand, the tile is free. If they belong to different strands both ending at the line it is also free. In the remaining case at least one is closed, and agreement has conditional probability ½. Switching a free letter preserves mass, so the probabilities of R and L times their respective free probabilities agree. Both letters have positive probability. If neither outgoing trace returns, no closed loop changes. If one returns, one pairing closes a loop and the other does not. If both return, one pairing closes two loops and the other one. Thus the conditional ratio of the probabilities of the two letters is two raised to the change in the number of closed loops. Backward-infinite strands ending on the line require no extra factor.

Take any finite set of variable tiles and freeze the exterior to R (+) or L (−). All strands are finite in these fields, since sufficiently far away a constant turning rule closes in four steps or meets the line. Use weights proportional to two raised to the number of closed loops meeting the variable set. Loops wholly outside cancel. Denote the laws by Φ⁺ and Φ⁻, with a box subscript when needed.

For R outside, draw the odd diagonal in each L tile, on the square lattice of corners whose coordinate sum is odd. These are the open bonds. The even diagonal in an R tile belongs to the dual colour. With a fixed vertex set including all variable bond ends, the weights are proportional to

> 2<sup>open bonds</sup> 4<sup>clusters missing the line</sup> 2<sup>clusters touching the line</sup>.

Indeed the strands are the contours obtained by thickening the odd vertices and open edges. Each component missing the line has one closed outside contour. Inner holes give the cycle rank, equal to the number of edges minus vertices plus components. At a component meeting the line the outside contour breaks into arcs. With *V* vertices and *E* open edges and with *C₀*, *C₁* components respectively missing and touching the line, the exponent of two is therefore *E* − *V* + 2*C₀* + *C₁*, up to a fixed constant for exterior contours. Equivalently check the three odds below by adding an edge. This is the counting identity of [*slow-ants*, Lemma 7](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt/note-1.md#L174-L211).

With the tested bond absent, its conditional L odds are 2 if its ends are connected, 1 if their distinct components both meet the line, and ½ otherwise. They increase as L bonds are added. Equivalently R probabilities increase with R and lie between ⅓ and ⅔. These comparisons apply also with frozen L outside. For any finite test box, surround it by a sufficiently wide band of the prescribed constant letter inside a still larger R-exterior box. The finitely many possible interior fillings all finish their relevant exterior traces inside this band, so the one-tile ratios are unchanged. The same device compares any two ordered constant-exterior fillings.

**Proposition 1 (conditional comparison).** Given almost every exterior of a finite box, the law in the box is obtained by fixing a sufficiently large finite part of that exterior and using the closed-loop weights with R farther out. The size required may depend on the exterior. The conditional law lies in stochastic order between Φ⁻ and Φ⁺, ordering L below R.

**Proof.** The one-tile formula bounds the conditional probability of either letter below by ⅓. The same is true when conditioning on fewer other tiles, by conditional expectation. Reveal the interior in a fixed order. For almost every exterior each assignment to the *N* inside tiles has conditional probability at least 3<sup>−*N*</sup>. Since the exceptional set in the finite trace rule has probability zero, we can therefore enforce that rule simultaneously at every inside tile for **every** interior assignment on a single full-measure set of exteriors.

Fix such an exterior. Follow both outgoing traces of every tested tile, for all the assignments. Their finite union fits in a larger box. Keep the exterior inside that larger box and fill the rest with R. No tested trace changes. Hence each single-tile probability ratio agrees with that of the finite loop law with the retained letters fixed. These ratios determine the whole conditional law, since any two interior assignments are connected by individual changes and all masses are positive. No uniform continuity in the exterior has been assumed.

Enlarge the box again if necessary so the all-L and all-R comparison bands also reproduce their respective constant-exterior ratios. All three laws on the inner box can now be computed inside the same R-exterior model by fixing the intervening letters. For any ordered interior assignments, the one-edge odds order the three update probabilities. A common uniform number at each site therefore keeps the three assignments ordered through repeated sweeps. Each finite chain preserves its specified law and has a probability at least 3<sup>−*N*</sup> of reaching any prescribed assignment in one sweep. It converges to that law. Taking a subsequential limit of the joint laws gives the ordered coupling. ∎

The same argument makes the plus laws decrease and the minus laws increase on exhaustion. Both limits exist on cylinders by inclusion and exclusion from all-R events. They are independent of exhaustion and invariant under translation by two.

## 5. Can a distant boundary change the answer?

**Lemma 4.** At balance the two limiting laws coincide.

We prove this for the finite box laws without assuming existence of the stationary law used above. For an even starting port let the **exit sign** be +1 if the exit is to its right and −1 otherwise. We need three facts about this bounded observable.

### Changing L to R can only increase the sign

A change at a tile can alter the matching of ports only when four distinct exterior legs go to the line. In every other case there are at most two line ends to pair. In the four-leg case the ports in increasing order appear counterclockwise around the tile, by disjointness and planarity. Incoming and outgoing legs alternate. An R turn joins each incoming leg to its next counterclockwise neighbour, an L turn to its previous one. The outer incoming port cannot change sign. The middle incoming port changes from left to right. This proves monotonicity for a single change. To compare two ordered fields differing at infinitely many sites with finite arcs, copy the larger field onto the finitely many tiles of its arc in the smaller field. The resulting arc is already the larger one. For our constant exteriors all intermediate arcs finish.

### The mean signed turn at each variable tile is zero

Count R as +1 and L as −1, with both visits counted at a double passage. Fix the start and condition on all other letters. Whether the arc reaches the tile and its first entry side are already determined. From the two possible outgoing sides, the exterior paths either both reach ports or one returns to the other incoming side. The first entry is already supplied by the starting port.

If neither returns, each choice gives a single turn of opposite sign with equal weight. If one returns, choosing it first gives two turns of the same sign. Choosing the other first gives one opposite turn and leaves a closed loop, doubling the weight. In both cases the conditional mean is zero. The factor two is essential.

### The total influence of the exterior is sublinear

Use the same field for *n* even starts, taking the first *n* even indices in [−*n*,*n*]. Surround them by an upper box of radius *n*+2 and use a much larger box of variable tiles of radius at least 4*n*+20. Round the passages at side midpoints. The total signed turn of an upper arc is twice its exit sign. The absolute net turn on each excursion outside the smaller box is at most eight. Here is the argument from [the bias paper, §2](https://github.com/lcww1/turmite-lean/blob/03c87bfc04f2ce49137bda990e68961c46fcaa43/studies/mirror-bias/PAPER.md#2-finding-a-ring-with-few-departures).

Close a whole arc along the line. The two right-angle joins contribute two quarter turns with the orientation of the simple closed curve. The full turn is four, giving the claimed signed two on the arc.

For an outside excursion use the boundary of the upper half-plane with the box removed. Its straight mirror rays are joined by the two sides and the top of the box. The excursion begins on this boundary and stops at the next contact, allowing an endpoint on either mirror ray. Crossing sides are used at most once, so the endpoints are distinct. Join them along the finite boundary interval between them. The excursion has no other contact with that interval. The four boundary corners have turns +1, −1, −1, +1 up to reversal. Any consecutive portion costs at most two in absolute net turn, and the two joins cost one each. Subtract these from the full turn of magnitude four to get the bound eight.

In expectation the interior contribution vanishes by the preceding calculation. Each outside excursion uses a departure from the sides or top. Each perimeter tile supplies at most two passages altogether, since distinct starts have disjoint strands. A tile at height *h* reached from the mirror must have one of its odd corners connected to the line by L bonds. Follow the odd endpoint of each side crossed. It stays put or traverses a drawn diagonal.

We bound that probability uniformly in both exterior choices. In a ball of graph radius ⌊*h*/3⌋ around an odd corner, away from the mirror, compare with the ordinary square-lattice random-cluster model with cluster weight 4, edge odds 2 and wired boundary (all boundary vertices identified). For an edge inside, two components touching the ball boundary are already connected in the wired comparison. If one does not touch it, that component misses the mirror and cannot acquire any exterior connections. The three one-edge odds above are therefore bounded by the wired odds under ordered interior assignments. The same monotone updating argument applies.

Edge odds 2 correspond to bond parameter 2/3, critical for weight 4 by [Beffara and Duminil-Copin](https://arxiv.org/abs/1006.5073). At criticality the wired infinite-volume law has no infinite cluster by [Duminil-Copin, Sidoravicius and Tassion, Theorem 2](https://arxiv.org/pdf/1505.04159#page=6). Thus the wired probability of reaching the boundary of a growing ball tends to zero. Indeed first bound by reaching a fixed smaller radius, pass to the wired limit and then increase the fixed radius. This use of a bulk theorem makes no assertion about critical exponents on the mirror.

Consequently a perimeter tile contributes in expectation at most a constant times a bounded function *α(h)* tending to zero. We may take the bound nonincreasing, using the supremum over greater heights and allowing for both corners. On summing the two sides and top we obtain, for either exterior,

> |∑ expected exit signs| ≤ constant × (∑<sub>0 ≤ h < n</sub> *α(h)* + *n α(n)*) = o(*n*).

Here the small fixed adjustments to the box dimensions are absorbed in the constant or the first few bounds. By monotonicity every difference of expected signs between the two laws is nonnegative. Their sum is o(*n*).

### A single tile can force a change of sign

Suppose the limiting R probabilities differ by Δ > 0 at some tile of height *h*. At every translate by an even number of columns the finite-volume gap is at least Δ, by monotone exhaustion. For each of our *n* starting ports place such a translate as follows, writing columns relative to the start and taking *n* large compared with this fixed *h*. The required translate depends only on the parity of the target and on *h*.

In all rows below *h* prescribe the letters L, R, L, R in columns −2, −1, 0, 1 respectively. Set *xₕ* = 0 for even *h* and −1 for odd *h*. The ant zigzags up between the middle columns, arriving from below at (*xₕ*,*h*).

| Target tile | Further prescribed letters |
|---|---|
| Even, at (*xₕ*,*h*) | L just to its west and R just to its east. |
| Odd, at (*xₕ*+1,*h*) | In row *h* put L at *xₕ*−1 and R at *xₕ*. In row *h*+1 put L at both *xₕ* and *xₕ*+1. |

![Four-column paths for opposite choices at the highlighted tile, with the same letters elsewhere.](ladder.svg)

*Figure 2.* An odd target at height five. The two upper arcs use the same ascent. An R sends the ant straight into the right descent. An L takes the little detour over the top and down the left. The two exits are one port either side of the start.

In the even case the target sends the ant left or right and the next turn sends it south. In the odd case it enters from the west and either goes south at once or turns north, west, south, west and south. In both cases the descent starts at column *xₕ*−1 for L or *xₕ*+1 for R, entering the row below. The strip continues the zigzag downwards with that same offset from the alternating middle column. Thus the exit is precisely −1 or +1 relative to the start. This includes height zero. No other letters matter.

Begin with any ordered coupling of the two finite laws. The target differs with probability at least Δ. Leave it untouched and update each prescribed tile once in a fixed order with a common uniform number for the two conditional distributions. This preserves both marginals and their order. At each update a prescribed common outcome has conditional probability at least ⅓. Therefore the expected sign gap is at least

> 2Δ × 3<sup>−(4h+4)</sup>.

A different coupling can be used for each starting port. The expected signs themselves are fixed by the marginals. Adding over *n* ports contradicts the sublinear bound for large *n*. Hence all single-tile probabilities agree. The limits admit an ordered coupling by compactness of the finite couplings. Equality at every coordinate then forces equality of the two fields with probability one. This proves Lemma 4. ∎

## 6. A cut between two ports

By the comparison in §4 the stationary candidate has the common letter law. This law is ergodic under horizontal translation by two. To see this, let *A* be an increasing cylinder event. Its conditional probabilities given the exterior of a growing box lie between the two finite extremes, by the same finite comparison. These bounds converge to the same number. Hence a tail event is independent of *A*, and by inclusion and exclusion and a monotone class argument independent of itself. More directly, the bounds also give mixing of cylinder events under shifts by two, since a sufficiently far translate of any fixed cylinder is outside the box. Approximation by cylinders gives ergodicity.

For the **unoriented pairings**, shifting one column exchanges the two checkerboard conventions, so it interchanges R and L in the directed description. This takes the plus law of a box to the minus law of the translated box, preserving every closed-loop weight. The common limiting pairing law is therefore invariant under a shift by one.

The proposed stationary law has finite mean length in the even sector, hence a finite expected distance between port zero and its mate. By shift invariance every port is matched with probability one and has the same finite mean distance. This also rules out a backward-infinite strand ending on the line, a possibility we allowed in §4. The expected number of matching pairs straddling the cut between ports 0 and 1 is finite. Sum over the possible left ends 0, −1, −2, … . The summands are the probabilities that the mate of port zero lies strictly to the right of 0, 1, 2, … . This is the rightward tail sum.

Consequently the count is finite at every integer cut with probability one. Moving the cut one place adds or removes exactly one pair. Its parity is invariant under shifts by two, hence constant with probability one by ergodicity. But a shift by one preserves the law and reverses this parity. This is impossible.

There is no stationary alternating law of finite mean at balance. Lemma 1 proves both theorems. ∎

## 7. What remains open

The argument gives no useful numerical value for the constants near balance. In particular it leaves a wide gap between the eventual logarithmic lower bound and the sublinear upper bound for the number of homecomings. What scale does a typical run follow? At unequal bias does the return rate converge, and how quickly does it approach zero as the bias disappears? The mean exit distance and the separate moment thresholds of the first two laps also remain open at the precision asked for in the phase paper.

## 8. What is checked in Lean?

The [technical supplement](Supplement.md) gives a second proof of Lemma 1. For the finite-word redraw process, Lean proves that the uniform exponential bound after any reachable history is **equivalent to a probability test**. At each proposed positive return rate, it suffices that the probability of achieving it eventually stays at or below ½, uniformly over those histories and a neighbourhood of balance. The probability test itself still needs the written proof. Theorems 1 and 2 are not yet proved end to end in Lean.

| Part | Lean result and scope |
|---|---|
| Redraw process | `clockTail` and `actualClock` work directly with the independent fields, lock masks and elapsed moves. Given the block estimate, they prove the exponential bound and the three limits, including time in short laps. |
| Equivalent conditions | `thresholdCriterion` and `stationaryCriterion` prove the probability test and the stationary-average criterion equivalent to the uniform exponential bound. These equivalences require no geometric hypotheses. |
| Limiting law | `failureLaw` constructs a countably additive probability law for a coded lap if the uniform bound fails. It proves equality of endpoint expectations for continuous tests, a finite duration bound and a rule for transferring conditional identities. Identifying this record with the alternating side-label law of §2 is a written step. |
| Compactness and concentration | `finiteTests` gives a finite detecting list on a sequentially compact space. `capital` and `concentration` prove the finite exponential bound with explicit centring hypotheses. Constructing the space of empirical ant records and their finite samples is on paper. |
| Reversal | `codeCost`, `codeLayer`, `cheap` and `reversal` prove the row inequalities, summable tail estimate and equality for events with the projected data `tables`. Building those tables from a stationary law, including the projected flip and balance identity, is on paper. |
| Switching and comparison | `fairOdds` and `wired` check the odds implications. The path surgery of Lemma 3, the contour count, Proposition 1 and the critical random-cluster inputs are on paper. |
| Finite geometry | `pivotal` proves the actual four-column walk for every height and both parities. `fourLegs` checks the sign table once planar order is given. `insideZero` checks the cancellation once the exterior cases are classified. |
| Uniqueness | `detect`, `perimeter`, `uniqueness` and `collapse` combine path forcing, finite coupling estimates, the turn budget, decay and equality of the coupled laws. The geometric and probability inputs in `pairedData`, `tally` and `sandwich` are substantive. They include the existence of ordered couplings, the perimeter decomposition and a decaying connection bound. |
| Parity and physical time | `divergent` uses the existing unoriented pairing model with shift invariance and two-shift ergodicity. `exponential` and `balancedClock` are conditional on the record and limit constructions. `zeroRate`, `lapMean` and `shortShare` check the final probability and clock implications. |

On the original route through §2, `bridge` in the clock theorems must supply `limitData` at a putative limiting record passing every test. This requires a finite expected rightward span, the flux data for cylinder events and a construction of the comparison from their reversal. The supplement bypasses the empirical records and finite samples. Both routes still need the reversal and comparison constructions. The code uses vertical-entry labels for the **unoriented** pairings in the parity argument. These have the required one-column symmetry, which we do not assume of the directed R and L letters.

Lean 4.34.1 built 24 study modules. Nanoda checked the dependency closure of 148 named declarations, including 93 theorems, with 39,508 declarations in total. The only axioms in the export were propositional extensionality, classical choice and the quotient soundness rule. All eight negative controls were rejected. These checks concern the formal statements with their hypotheses intact.

### Acknowledgements

Part of Liam Welsh’s TurmiteLean research programme. Thanks to rayhandestian for the [side labels](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt/note-1.md#L46-L70) and [corrected loop count](https://github.com/rayhandestian/slow-ants/blob/fa1320f1e76aa45574019f9f2f086289c21d44e5/docs/attempt/note-1.md#L148-L211) in *slow-ants*, and to Uriel for [*A second way home*](sources/Uriel.md) and [the invitation to examine its proof](sources/Provenance.md#the-message). The apparent tension between short laps and long waits motivated this work.

We preserved Uriel’s note under CC BY 4.0 after the original repository and message became unavailable during preparation. The [source history](sources/Provenance.md) gives the original references and a short excerpt. [Liam Welsh’s reply](https://github.com/nasqret/langton/issues/1#issuecomment-8281333926) records the check of the double visit.

Codex prepared the manuscript and Lean development. Claude Code and Google Gemini independently reviewed the mathematical argument and the first eight proof modules. They also reviewed the argument and formal scope of the [technical supplement](Supplement.md). Liam Welsh read and approved the revised paper and supplement. The source links and archival notices were updated for publication.
