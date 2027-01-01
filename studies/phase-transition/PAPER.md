# The phase transition at balance

*How far a lap goes and how long it takes*

**TurmiteLean · 1 January 2027 · Human-reviewed by Liam Welsh**

Give the mirror ant an even chance of turning either way. Half the time it comes home in just four moves. It will eventually come home with probability one. Yet the **average number of moves** on that first trip is infinite.

Now give the right turn a small advantage. The average becomes finite. So does every higher moment of the time taken. Give the advantage to the left turn instead and the same thing happens. Equal odds are the one exceptional point.

Imagine marking the place where the ant crosses the mirror on its way home. Now bring the odds closer and closer to equality. The average distance to the mark grows slowly. The average number of moves grows so much faster that the ratio of the two averages tends to infinity. One grows logarithmically in the reciprocal of the bias, the other at least as fast as a positive power. Even the second trip, which can take a shortcut to the same mark, shows this separation.

The change from infinite to finite mean has a Lean proof for the wheel model. The comparison between time and distance also uses a geometric argument on paper, including the step that covers shortcuts.

The [bias paper](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/studies/mirror-bias/PAPER.md) followed one ant through many laps at fixed odds. Here we choose a lap number **before** starting the experiment, then vary the odds. We prove the change in the time distribution in §§1–3. Sections 4–7 give quantitative bounds using planar percolation. Section 8 asks how many homecomings one trajectory can guarantee even at balance. Section 9 distinguishes the Lean proofs from the geometric arguments on paper.

## 1. Mark the crossing and count the moves

The mirror ant is a random walker on square cells. It starts in cell $`(0,0)`$ facing north, just above a horizontal mirror between rows $`-1`$ and $`0`$. On each move it turns through a right angle and steps forward. A **lap** ends on the first positive return to the starting cell facing north. Its upper arc finishes with the first downward step across the mirror. The lower half follows in reflected reverse order.

Pair each upper cell $`(x,y)`$ with $`(x,-1-y)`$. Begin with every pair free. On its first upper read a free pair draws R with probability $`p`$ and L otherwise, independently of all preceding draws. This turn serves for two upper reads, which may be on different laps. A pair with one use left is **locked**. After the second use the next draw will be fresh. Throughout, $`0<p<1`$. There is no wall or time limit.

This is the [ideal redraw](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/studies/mirror-redraw/PAPER.md). In its wheel version, double every letter of a finite word containing both turns. Start at slot zero. At the first encounter with a pair each lap redraw its common slot uniformly within its class, then read and advance the visited cell on each move. The three classes are even slots, odd R slots and odd L slots. The probability $`p`$ is the fraction of R letters before doubling. All statements here concern this redraw law or its independent-sign extension to real $`p`$.

Write $`L_j`$ for moves in lap $`j`$, starting at one, and $`T_k=L_1+\cdots+L_k`$. The first downward crossing is at column $`M`$. The size of the bias and the minority probability are

```math
d=|2p-1|,\qquad b=\min(p,1-p)=(1-d)/2.
```

For distance, use integer corners, so tile $`(x,y)`$ is $`[x,x+1]\times[y,y+1]`$. Port $`i`$ is the midpoint $`(i+1/2,0)`$. Draw the upper arc between successive side midpoints by straight segments. It starts at port zero. Let $`R_j`$ be its greatest displacement from there in the maximum norm, and write $`R=R_1`$. One segment represents one upper move and changes each coordinate by $`1/2`$ in absolute value. The parity of the tile alternates at every step, as does the axis of arrival. Starting north at port zero, arrivals on even tiles are vertical. Thus an upward entry on this orientation is at an even port, and a downward exit at an odd port. In particular $`M`$ is odd. This drawing rounds off each turn inside its tile.

### What short trips tell us

The first lap lasts four moves exactly when the first two turns agree. That has probability $`p^2+(1-p)^2`$. The rest of the distribution matters even at a very modest time limit.

| Fresh R probability | 4 moves | 12 moves | 20 moves | 28 moves | More than 32 |
|---|---:|---:|---:|---:|---:|
| One half | 50.00% | 15.63% | 6.45% | 4.22% | 23.71% |
| Two thirds | 55.56% | 17.56% | 7.32% | 4.68% | 14.88% |

*Table 1.* First-lap probabilities, rounded separately. These are all possible completions through 32 moves. At balance the last entry is exactly $`971/4096`$. We branched at first encounters and checked the result against all $`2^{16}`$ lists of sixteen fresh turns, including unused suffixes. The final column counts every unfinished trip together. It cannot tell us whether the mean is finite.

### Three facts we use

1. The [half-plane theorem](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/studies/mirror-half-plane/PAPER.md) gives completion of every lap with probability one for the wheel model. A whole upper arc sees a fixed sign at each tile. It uses each incoming side at most once, and a tile locked at the start at most once.
2. By the [lock description](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/studies/coming-home/PAPER.md) we can sample a fresh independent field of signs for each lap, overriding the locked tiles. The fields are independent. The laps share a changing memory.
3. The [paired-exit certificate](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/studies/paired-exits/PAPER.md) gives the same exit for the first two laps. Every side used by the second upper arc was used by the first. In particular

```math
 |M|\le R_2\le R,\qquad 2(|M|+1)\le L_2\le L_1.
```

The precise earlier statement is [`first_two`](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/studies/paired-exits/Paired/Geometry.lean#L118-L138). It gives the shared port, length comparison and inclusion of the second circuit’s directed poses in the first. A pose specifies an incoming side. Mark each side used an odd number of times by the upper arcs. A free tile has all four marks alike. Each locked passage joins equal marks, with the two passages carrying different marks. On lap two the entry is marked, so only marked sides can be used. The only other marked port is the first exit. At a tile visited twice on lap one, all four sides are marked. A fresh choice there can change how they are paired. The midpoint drawing even gives $`L_2\ge4|M|`$, since each upper segment gains at most half a unit horizontally.

**Theorem 1 (a fixed number of laps).** For every fixed positive $`j,k`$, at balance $`\mathbb E L_j=\infty`$. At every unequal bias there is $`B>1`$, possibly depending on $`p,k`$, such that

```math
\mathbb E_p B^{T_k}<\infty.
```

In particular each fixed lap has an exponentially decreasing upper tail. Its mean is real analytic on each of $`(0,1/2)`$ and $`(1/2,1)`$ and tends to infinity from both sides at balance. Real analytic means locally given by a convergent power series. We make no assertion of a common exponential rate for arbitrarily many laps.

## 2. Why bias controls time

A bound on distance alone would give a poor bound on time. An arc in a box of side $`n`$ can in principle spend order $`n^2`$ moves there. We count the corners it can use.

### One corner of each colour

Colour corners by the parity of the sum of their coordinates. In an R tile draw the diagonal between even corners, in an L tile the one between odd corners. Each tile contributes one possible bond to each of two dual square lattices, rotated through 45 degrees. Only the drawn bond is open. Within a single colour the variables at different tiles are independent in a fresh field.

An upward entry at an even port fixes the orientation. At a tile of even coordinate sum the possible arrivals are vertical, at an odd tile horizontal. The two passages avoid the drawn diagonal. Follow the endpoint of a chosen colour on each side the ant crosses. It stays put at a turn around that corner and otherwise follows the open diagonal. Thus the chosen corners on a first arc are all in one cluster, and each open bond serves at most two passages. This follows for both arrangements by rotating the tile. We may extend the fresh field independently below the mirror when estimating cluster sizes.

### A volume estimate with several seeds

Choose the less likely colour. For a finite set $`Q`$ of corners write $`C(Q)`$ for the union of their open clusters in one fresh field, counting each vertex once. When $`b<1/2`$ there are $`r,t>1`$ such that

```math
\mathbb E_b\,t^{|C(Q)|}\le r^{|Q|}. \qquad (1)
```

Exponential decay of subcritical cluster volume is classical. See, for instance, [Hutchcroft, Theorem 1.5](https://arxiv.org/pdf/1901.10363#page=8). We give the argument for our graph because the dependence on the seed set will carry the estimate across laps.

Use the [finite criterion from the bias supplement](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/studies/mirror-bias/PERCOLATION.md), related to the criterion of [Duminil-Copin and Tassion](https://arxiv.org/abs/1502.03051). Each root has a finite template $`S`$ containing it. Explore from the root using only bonds internal to $`S`$. The expected number of boundary bonds with their inner end reached is at most $`\psi<1`$, **even counting closed boundary bonds**. This stronger, unweighted bound is the conclusion we use from the supplement. We may bound both the number of vertices and the number of incident bonds of each template by a common integer $`a`$. Use translations and the colour symmetry. An isolated corner of the wrong parity needs just a singleton.

First allow only a finite set $`E`$ of bonds. Process a seed $`x`$ and call the remaining seeds $`Q_0`$. Let $`U`$ be its component inside the template with the available bonds. Delete all available bonds incident to $`U`$. Keep $`Q_0`$ and add the far ends of all available boundary bonds from $`U`$. If there are $`i`$ such bonds, at least $`i`$ bonds were deleted and at most $`i`$ seeds added. Thus the number of available bonds plus pending seeds strictly decreases.

Every reached vertex outside $`U`$ is still reachable from this new list. Take the last departure from $`U`$ on a path that visits it. An open internal departure would have enlarged $`U`$. For fixed $`U`$, the event specifying this component depends only on incident bonds, so those left for the next step have the original product law. No independence between overlapping clusters has been presumed.

Let $`I`$ count all template boundary bonds from $`U`$, including unavailable ones. Its expectation is at most $`\psi`$ by adding back the missing internal bonds. For $`1<r`$ we have $`r^I\le 1+(r-1)r^a I`$. Choose $`r`$ close enough to one that $`r^a\psi<1`$, then $`t>1`$ close enough to one that

```math
t^a\bigl(1+(r-1)r^a\psi\bigr)\le r.
```

Induction bounds the expected weight after including the current component by $`t^a r^{|Q_0|}\mathbb E r^I\le r^{|Q_0|+1}`$. This proves (1) on finite graphs. Increase finite bond sets and counting windows to the entire lattice. Each connection has a finite witness, so monotone convergence proves (1).

### Keeping track of locks

Remember a finite set $`A`$ containing the starting corner and both ends of every forced minority bond. Initially we can take both minority-colour corners of the home tile. The Lean proof also includes those of its right neighbour, so the initial set always fits inside radius two. Add the corners followed on the next upper arc to get $`A'`$. In the new field, **before** overriding the locks,

```math
A'\subseteq C(A).
```

An override to the majority sign leaves the tracked corner fixed, even where a fresh bond would have been open. An override to the minority sign may add a bond, but its two ends are already remembered. The last such bond used before any given point has its far end in $`A`$. The remaining path uses fresh bonds. If there was no such bond, start at home. Newly forced minority tiles have both ends remembered because the passage used their diagonal. Older locks can be retained in the accounting after they disappear.

The fixed-sign description applies at every real bias. In fact, a second upper read of a tile locked at the start, or a third upper read of any tile, would already occur in some finite prefix. The same prefix of fresh choices has positive probability for the fair wheel, where the side certificate excludes such a read. Thus a reachable mask always allows the fixed pairings above, regardless of the arithmetic of $`p`$.

This proves completion directly at any unequal real bias. The arc is confined to finitely many corners with probability one. A repeated incoming side would force a repetition back to the mirror entry by the bijective local pairings. The entry has no earlier upper predecessor. Apply this argument after each finite history. Balance is already covered by the two-letter word `RL`.

Choose an integer $`D\ge1`$ with $`t^D\ge r`$ and charge each lap the excess $`Z=(|A'|-D|A|)_+`$, where the positive part replaces negative values by zero. Given the past, (1) yields

```math
\mathbb E[t^Z\mid\text{past}]\le 1+t^{-D|A|} r^{|A|}\le2.
```

The sum $`S_k`$ of the first $`k`$ charges therefore satisfies $`\mathbb E t^{S_k}\le2^k`$. At a given corner four headings suffice to distinguish all incoming poses. Doubling for the reflected half gives

```math
T_k\le 8kD^k(|A_0|+S_k).
```

For fixed $`k`$ choose $`B>1`$ with $`B^{8kD^k}\le t`$. This proves the exponential moment in Theorem 1. The choices of $`r,t,D`$ depend on the bias. No fixed $`B>1`$ with a common bound on the moment can work all the way to balance, as the next argument shows.

## 3. What happens at equal odds

### Divergence from both sides

At balance the [first-exit theorem](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/studies/paired-exits/Paired/Span.lean) gives $`\mathbb E_{1/2} M_+=\infty`$. Both members of the first pair take at least $`M_+`$ moves. To reach a later pair from a free board, prescribe two right turns on the first upper arc. The next arc uses the same two turns and clears the two locks. These two four-move laps have restored the free board. Repeating this prescription $`h`$ times costs probability $`p^{2h}`$. Consequently, for $`h=\lfloor(j-1)/2\rfloor`$,

```math
\mathbb E_p L_j\ge p^{2h}\mathbb E_p M_+.
```

The right side is infinite at balance, as in the [paired-exits result](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/studies/paired-exits/PAPER.md). It also tends to infinity there. Write $`\mathbb E M_+=\sum_{n\ge0}\Pr(M>n)`$. A completed exit beyond $`n`$ is witnessed by finitely many tiles. Restrict the sum to finitely many thresholds and count only witnesses inside a finite window. These lower approximations are polynomials in $`p`$ and increase to the full expectation as both restrictions are relaxed. Any prescribed finite bound is exceeded by one approximation at balance and hence throughout some neighbourhood of it, even after the reset factor is included.

### Analyticity away from balance

Run the first $`j`$ laps and record, separately for each field, the tile locations read and their fresh signs. Record the unused fresh sign under a lock as well. Record a twice-read tile only once in that field. Any field sequence matching this record repeats the same arcs, locks and times by induction on the reads. Distinct completed records therefore describe disjoint events. They exhaust the law up to a null set for every $`0<p<1`$.

For a record $`w`$ let $`a_w,c_w`$ count its R and L entries. We have $`a_w+c_w\le T_j(w)/2`$. Consider the same series at complex arguments,

```math
F_j(z)=\sum_w L_j(w)\,z^{a_w}(1-z)^{c_w}.
```

Fix an unequal reference probability $`p`$ and choose $`u>1`$ with $`u^2\le B`$ from §2 for $`k=j`$. In a sufficiently small complex disc about $`p`$, both $`|z|/p`$ and $`|1-z|/(1-p)`$ are at most $`u`$. With $`n=T_j(w)`$ the absolute term is at most $`nu^n`$ times the record's probability at $`p`$. Since $`n(u-1)\le u^n`$, the sum is bounded uniformly by $`\mathbb E_p B^{T_j}/(u-1)`$. Local uniform convergence of the polynomials gives a holomorphic function. On the real interval the record probabilities give exactly the desired mean. This finishes Theorem 1.

## 4. The distance along the mirror

**Theorem 2 (distance).** There are absolute positive constants $`c,C`$ and $`0<\beta<1`$ such that for large integers $`n`$,

```math
\Pr_p(|M|\ge n)\le\Pr_p(R_2\ge n)\le\Pr_p(R\ge n)
\le \frac{C}{n}\exp(-c d n^\beta).
```

For the same range of $`n`$ with $`nd`$ sufficiently small, including balance, both $`\Pr_p(M\ge n)`$ and $`\Pr_p(M\le -n)`$ are at least $`c/n`$, decreasing $`c`$ if necessary. In particular, as $`d`$ decreases to zero through positive values,

```math
\mathbb E_p |M| \asymp \mathbb E_p R_2 \asymp \mathbb E_p R
\asymp \log(1/d).
```

Here $`\asymp`$ means bounded above and below by fixed positive multiples. For each of the three distances at balance, a positive moment of order $`s`$ is finite exactly when $`s<1`$.

### The planar input

We use the Russo–Seymour–Welsh box-crossing theorem for fair square-lattice **bond** percolation, for example [Grimmett and Manolescu, Theorem 1.3(a)](https://arxiv.org/pdf/1105.5535#page=6). Fix an outer-to-inner radius ratio greater than one. At all sufficiently large scales, an annulus of this ratio has probability bounded below of containing a circuit of a specified colour surrounding its centre. Indeed, cover a polygonal ring strictly within the annulus by a fixed number of overlapping rectangles. Require long crossings and transverse joins in the overlaps. Positive association for a single colour gives a positive product lower bound. Paths across each overlap meet by planarity. This works for square and round rings, with a fixed margin to absorb lattice rounding and arbitrary translations. An event increasing in a colour is at least as likely when its probability rises above one half.

The two diagonals in a tile are geometric duals. A circuit in one colour blocks a connection of the other from its interior to its exterior. We use disjoint sets of tiles whenever we multiply probabilities for opposite colours. We never assume the two colours on a common tile are independent.

### Two arches force a long crossing

First use the fair full-plane field. Require an odd-colour circuit around the origin between square radii $`n`$ and $`3n`$, and an even-colour circuit between $`5n`$ and $`15n`$. The chance of both is at least a constant. Each simple surrounding circuit has an upper arch joining the negative and positive rays of the mirror, touching the line only at its ends. To see this, orient the circuit about the origin and split at **every** contact with the mirror, including tangencies. The argument about the origin winds once. During an upper excursion returning to the same ray its net change is zero. If all upper excursions did this, the winding would have zero net crossings of an interior upper ray, a contradiction. No diagonal lies along the mirror.

Take one such arch from each circuit. Their ends alternate in colour on each half of the line. The outer arch encloses the inner one in the upper half-plane, since they are disjoint and their endpoints are nested. The pocket between them has two intervals on the mirror. Its strands cannot cross either arch. The corners at the endpoints are integers and the ports half-integers, so a strand cannot squeeze through a contact. The finite local pairing in the pocket sends each incoming port to a distinct outgoing port. Internal closed loops do not affect this pairing.

![A computed upper strand from port minus eight to port seven inside two diagonal arches, with four short strands.](pocket.svg)

*Figure 1.* A finite example. The outer arch meets the line at $`-10`$ and $`10`$, the inner at $`-5`$ and $`5`$. The left interval offers three even entries and just two odd exits. The highlighted strand goes from $`-8`$ to $`7`$ in 82 upper moves. We drew actual passages between side midpoints. The arches are fixed for this illustration. Their precise shapes are unrestricted in the proof.

Between an even outer endpoint and an odd inner one on the left there is one more even port than odd port. Some left entry must therefore exit on the right, a displacement at least $`2n`$. Interchange the circuit colours to force a right entry to leave on the left.

### Change the odds before selecting a start

For any event $`E`$ on $`m`$ independent tiles, write $`P_p(E)`$ for its probability. For each assignment its probabilities at $`p`$ and $`1-p`$ multiply to $`(1-d^2)^m`$ times the square of its fair probability. Sum the square roots and apply Cauchy–Schwarz to obtain

```math
(1-d^2)^m P_{1/2}(E)^2\le P_p(E)P_{1-p}(E)\le P_p(E). \qquad (2)
```

Apply (2) to the full-plane event that both prescribed circuits exist. It is supported on the tiles of the square of radius $`15n`$, allowing one extra layer for rounding, so $`m\le (30n+2)^2\le1024n^2`$. The traced upper strand is a consequence of that event. For example, $`nd\le 1/64`$ gives $`md^2\le 1/2`$. In this range Bernoulli's inequality keeps the factor at least $`1/2`$. So the chance that **some** suitable entry succeeds remains bounded below. The possible even starts on one side number at most $`C n`$. Translation by an even number preserves the corner convention and the field law. A union bound now gives the claimed one-sided lower estimates at port zero. Applying (2) to a single rare start at the outset would have squared the useful probability.

The finite version even allows us to stop tracing at the boundary of the inspected region. Count a successful crossing only when its complete trace is witnessed there. Every pocket supplies such a trace. For a fixed start this event is contained in the unrestricted exit event.

## 5. How far can many paths go together?

Use a **common** fresh field for all even starts with port index in $`[-n,n]`$. Call an upper arc long if its radius about its own entry is at least $`10n`$. The long arcs are distinct strands. A shared directed side would force the same predecessor chain to the same start. The orientation at each side is fixed, so opposite traversals cannot occur.

### Capacity of an annulus

Follow the minority corner, choosing either colour in a tie. Each long arc gives an open crossing between square radii $`2n`$ and $`5n`$ about the origin. The tracked corner stays within one unit of the side midpoint. Trim at the last visit to the inner boundary before the first outer hit. Corner steps change maximum radius by at most one. Let $`\theta_n(b)`$ be the crossing probability on the finite graph with these two boundaries and all intervening corner bonds, using the full-plane extension.

If $`m`$ strands are long, every separating edge cut has at least $`\lceil m/2\rceil`$ open bonds. Each path meets the cut, and one tile has only two passages. The unit-capacity flow theorem gives at least this many edge-disjoint open crossings. A quick proof is to augment an integer flow along available directed paths, allowing a previous flow to be cancelled. If augmentation stops, the vertices still reachable give a saturated cut. To extract paths from the flow, follow positive flow from the inner boundary to the outer, deleting a unit path each time. A positive net value across every separating cut guarantees such a path.

By the [van den Berg–Kesten inequality](https://sites.math.northwestern.edu/~auffing/papers/vBK.pdf) for increasing events, the probability of $`j`$ edge-disjoint crossing witnesses is at most $`\theta_n(b)^j`$. Thus $`\Pr(m\ge i)\le\theta_n(b)^{\lceil i/2\rceil}`$. Pairing consecutive values $`i=2j-1,2j`$ in the tail sum gives

```math
\mathbb E m\le 2\sum_{j\ge1}\theta_n(b)^j
=\frac{2\theta_n(b)}{1-\theta_n(b)}. \qquad (3)
```

This argument needs no independence between starts. If counting only inside the annulus, use the largest number of crossings with at most two uses per edge, capped at the number of starts. It dominates the actual count pointwise. A majority circuit gives $`1-\theta_n(b)\ge\epsilon>0`$ uniformly for $`b\le1/2`$. Divide (3) by the number of even starts to get the inverse-distance bound.

### The cutoff

Independent blocking circuits on disjoint annuli at geometrically increasing scales bound the probability of a minority connection from a specified vertex to distance $`r`$ by $`C(1+r)^{-\beta}`$. Indeed, each annulus forces another independent failure with probability at most $`1-\epsilon`$. Reduce $`\beta`$ if necessary so $`0<\beta<1`$. We use this estimate at balance as well.

Choose a shell uniformly among the integer radii $`3n`$ through $`4n`$. A shell consists of the corners of the tracked parity at that radius. Explore all components in the annulus meeting it, testing incident bonds. Since a diagonal step changes the radius by at most one, every crossing hits the shell, so the exploration decides the event. For a bond to be tested, even if closed, one endpoint must connect to the shell. For a fixed endpoint and shell radius $`s`$ that connection has to cover at least the difference between its radius and $`s`$. Each difference occurs at most twice as $`s`$ varies. Summing the vertex estimate and averaging shows that the maximum query probability is at most $`q_n=C n^{-\beta}`$, uniformly up to balance.

Use the increasing-event OSSS inequality and the finite product derivative formula, following the [random-shell method of Duminil-Copin, Raoufi and Tassion](https://arxiv.org/pdf/1705.03104#page=10). Writing $`\theta=\theta_n(x)`$ for $`b\le x\le 1/2`$, we obtain

```math
\theta(1-\theta)\le x(1-x)\,q_n\,\theta_n'(x)
\le q_n\,\theta_n'(x).
```

The factor $`x(1-x)`$ uses the open-minus-closed difference convention. Here is the finite covariance proof checked in Lean. Write $`F`$ for the increasing crossing indicator. For each edge $`e`$ let $`H_e`$ mean that some endpoint connects to the shell. Whenever $`A\subset B`$ changes a failure to success, take a crossing in $`B`$ and start from its shell vertex. The first missing edge on one of the two halves lies in $`B\setminus A`$ and satisfies $`H_e(A)`$.

For increasing $`G`$ the covariance is bounded by $`x(1-x)\sum_e P_x(H_e)\mathbb E_x\Delta_e G`$, where $`\Delta_e`$ is the difference between setting $`e`$ open and closed. Induct on the number of edges. Constant $`F`$ is immediate. Otherwise the empty and full sets supply an edge with $`H_e`$ always true by monotonicity. Average $`G`$ over this edge first. The change in the covariance is $`x(1-x)\mathbb E[\Delta_e F\,\Delta_e G]`$, bounded by its allotted term. Condition on the edge and apply induction to each restriction of $`F`$ against the same averaged $`G`$. The first-missing-edge property persists since the two sets now agree on the fixed edge. The other differences of the averaged $`G`$ have the original mean differences, and the conditional query probabilities average back. Take $`G=F`$, then average over shells. Differentiation of the product gives the sum of the mean differences.

Since $`1-\theta\ge\epsilon`$, integration gives

```math
\theta_n(b)\le \exp\bigl(-\epsilon(1/2-b)/q_n\bigr).
```

Combining with (3) and changing scale proves the upper tail in Theorem 2. Sum the lower estimate over distances up to $`c_1/d`$ for a small fixed $`c_1>0`$. This harmonic sum has order $`\log(1/d)`$. For the upper estimate sum to $`d^{-1/\beta}`$, then group larger distances into doubling intervals. Their contributions are bounded by a constant times $`\sum_{i\ge0}\exp(-c2^{i\beta})`$. The two cutoffs need not agree to give the same logarithmic order. At balance, integration of the two inverse-distance bounds gives the moment statement.

## 6. A long trip takes more than a long stride

A strand that reaches maximum-norm distance $`n`$ has to take at least $`2n`$ upper steps. To separate time from distance we need a power more. The second arc poses a problem. It may take a shortcut through a tile where the first arc used both passages. Its corners need not follow the original open bonds.

![Changing one turn leaves a loop behind and saves 32 upper moves.](shortcut.svg)

*Figure 2.* Follow just the highlighted strand in Figure 1, taking port $`-8`$ as home. Of the 20 twice-visited tiles, change only $`(0,5)`$ from L to R. The second arc skips a loop, dropping from 82 upper moves to 50. The two full laps take 164 and 100 moves. The exit is still port $`7`$.

**Theorem 3 (time).** There are constants $`1/2<\alpha<\gamma<1`$ with the following properties. At balance, for all sufficiently large $`u`$,

```math
c_j u^{-\gamma}\le \Pr_{1/2}(L_j\ge u)\quad(j\ge1),\qquad
\Pr_{1/2}(L_2\ge u)\le\Pr_{1/2}(L_1\ge u)\le C u^{-\alpha}.
```

Thus for the first pair some moment above one half is finite. For every fixed lap some moment strictly below one is infinite. For sufficiently small positive $`d`$, there are $`\rho>0`$ and $`a<\infty`$ independent of $`j`$ such that

```math
c_j d^{-\rho}\le\mathbb E_p L_j\le C_j d^{-a}.
```

These are bounds. We do not identify the critical exponent of the duration or the precise threshold for its finite moments.

### The upper estimate at balance

Take the common field and the same order $`n`$ even starts as in §5. Retain only first arcs of radius at most $`n`$. Their tiles fit in order $`n`$ columns and rows. Each tile contributes at most two upper passages altogether. At height $`h`$ a contributing tile has one of its chosen-colour corners connected to the mirror, of probability at most $`C(1+h)^{-\beta}`$ by the vertex bound. Sum over the box, double for the reflected half and divide by the number of starts. Translation gives

```math
\mathbb E_{1/2}[L_1\,\mathbf 1_{\{R\le n\}}]\le C n^{1-\beta}.
```

Hence $`\Pr(L_1\ge u)\le C/n+C n^{1-\beta}/u`$. Take $`n`$ of order $`u^{1/(2-\beta)}`$ and $`\alpha=1/(2-\beta)>1/2`$. The same upper bound holds for $`L_2`$ by containment.

### Why a shortcut still has to bend

Work in the fair full-plane extension of the first field. Let $`K`$ be the **even** cluster of the corner $`(0,0)`$ at the entry. Draw its edges as well as its vertices. Each visited side midpoint on arc one is within half a unit of $`K`$. By the certificate, this holds for arc two as well. Every point of either polygonal arc is therefore within two units of $`K`$, whatever the redraws on lap two.

We give the finite geometric estimate needed here. It uses the [straight runs of Aizenman and Burchard](https://arxiv.org/pdf/math/9801027#page=31). We supply the counting and separation argument because proximity to a cluster is the only constraint on the shortcut.

**Lemma.** For some $`\delta,c_0>0`$, except on first fields of probability at most $`C n^{-2}`$, every polygonal curve from the entry reaching Euclidean displacement $`n`$ while staying within two units of $`K`$ has length at least $`c_0 n^{1+\delta}`$. One exceptional event works for all curves.

**Proof.** Stop at the first such displacement. First fix the box-crossing lower bound for a surrounding circuit between round radii $`12w`$ and $`38w`$, with any real centre and only tiles wholly inside the radius-$`40w`$ disk. By §4 this is a positive constant independent of the parameters to come, once $`w`$ is sufficiently large. Next choose a large integer $`m`$ as below, then a sufficiently large terminal scale $`u_0=u_0(m)`$. We work with $`n\ge m u_0`$. Put $`J=\lfloor\log_m(n/u_0)\rfloor`$. The root curve has chord length $`n`$. Each piece at depth $`i`$ has chord length $`u=n/m^i`$ and stays in its closed start ball of radius $`u`$.

On that piece, starting at its initial point, cut repeatedly at **first exact displacement** $`u/m`$ from the last cut. Include a cut at the endpoint if equality occurs there. Keep all complete pieces as children, ignoring the remainder for recursion. We cut the continuous polygonal path, so there is no lattice overshoot. The final displacement from the last cut is strictly less than $`u/m`$. By the triangle inequality there are at least $`m`$ children. Call the level along this branch straight if there are exactly $`m`$.

If every branch to depth $`J`$ has at least $`\lfloor J/2\rfloor`$ levels with extra children, give each child an equal share of its parent's mass. At a level with extra children there are at least $`m+1`$, so the share is at most $`1/(m+1)`$. No leaf then has mass exceeding $`m^{-J}(1+1/m)^{-\lfloor J/2\rfloor}`$. The leaves have disjoint parameter interiors and length at least $`n/m^J`$ each. Summing yields the assertion with

```math
\delta=\frac{\log(1+1/m)}{2\log m}.
```

We can reduce $`\delta`$ later. It remains to exclude a branch with at least half its levels straight.

**How many records?** At depth $`i`$ round the two endpoints to the nearest points of the square mesh $`u/m`$, using a fixed rule for ties. The record consists of one rounded pair per depth $`0\le i\le J`$, including the final child, and one straightness flag for each $`i<J`$. Each endpoint moves by at most $`u/m`$. There are at most $`C m^4`$ choices at the root. Given the previous rounded start, both child endpoints lie within twice the parent scale, and the new mesh is the parent scale divided by $`m^2`$. This gives at most $`C m^8`$ choices per child. Including flags there are at most $`C m^4(2C m^8)^J`$ records. All test locations below are fixed by a record before any probability is taken.

**Tests on a straight piece.** Write $`w=u/\sqrt m`$. The polygon of the cuts including the remainder has length at most $`u(1+1/m)`$. Every cut lies in the ellipse with the chord endpoints as foci and this major-axis length. Its minor semiaxis is at most $`w`$, and its extension beyond either end is at most $`u/(2m)`$. Between cuts the path strays by at most $`u/m`$ from the previous cut. Thus the curve stays within $`4w`$ of the rounded segment. Its endpoint projections bracket the central half of that segment.

Place centres on the central half, starting at its first quarter point and advancing by $`90w`$. The radius-$`40w`$ disks are disjoint and there are at least $`c\sqrt m`$ of them for large $`m`$. Projection and continuity force the curve through each radius-$`10w`$ core. Therefore $`K`$ has a point within $`10w+2`$ of each centre. Omit disks containing the root corner, and omit every disk meeting the radius-$`4u/m`$ ball around the recorded next child's start. The retained tests at depth $`i`$ thus depend only on entries $`i`$ and $`i+1`$ of the record and the fixed root corner. At most a constant number are omitted. The number remaining is still at least $`c'\sqrt m`$.

**Separation across scales.** All descendants of that next child lie inside its true start ball of radius $`u/m`$. Their rounded endpoints lie within an additional $`u/m^2`$ of that ball. Convexity puts their straight test centres there too. Their test radii are at most $`40u/(m\sqrt m)`$, and the next child's rounded start is within $`u/m^2`$ of its true start. The resulting distance bound from the recorded start is $`(u/m)(1+2/m+40/\sqrt m)<4u/m`$ for large $`m`$. Hence all retained disks, even from different levels, are disjoint.

In each retained disk test for an odd circuit surrounding its centre between radii $`12w`$ and $`38w`$. Use only tiles wholly inside the radius-$`40w`$ disk. At every tested level $`u\ge m u_0`$, so $`w\ge\sqrt m\,u_0`$. Take $`u_0`$ large enough for box crossing and for $`38w+\sqrt 2<40w`$. A point on a cluster edge is at distance at most $`\sqrt 2/2`$ from an endpoint. Hence an even vertex of $`K`$ lies within $`10w+2+\sqrt 2/2<12w`$ of the centre. Such a circuit would separate this vertex from the root. Every test must fail. The tests for a fixed record have independent tile sets and each has probability of success bounded below by an absolute constant. For records, one may restrict to those realised by some geometric path satisfying the displacement and straightness rules, **without** any field constraint. Thus the separation checks are deterministic.

There are at least $`J/2`$ straight levels on a bad branch. Thus at least $`c'J\sqrt m/2`$ tests must fail for one fixed record. The union bound over records costs at most

```math
C m^4\left(2C m^8 e^{-c''\sqrt m}\right)^J.
```

Here $`c''`$ includes the factor $`1/2`$ from the number of straight levels. Choose $`m`$ once so the base is at most $`m^{-3}`$. With $`u_0`$ fixed this is $`O(n^{-3})`$, more than sufficient. The exceptional event is a finite union of events on the first field. This proves the lemma.

### Both arcs must pay

Theorem 2 gives $`\Pr_{1/2}(|M|\ge n)\ge c/n`$. Subtract the lemma's exceptional probability. On the remaining event **both** arcs reach Euclidean displacement $`n`$ and both have length at least $`c_0 n^{1+\delta}`$. Each segment represents one upper move and has length less than one. Choose $`\delta`$ smaller if needed so $`\gamma=1/(1+\delta)>\alpha`$. Rounding $`n`$ up at a given time threshold yields the lower tail in Theorem 3 for the first pair. Initial two-lap resets as in §3 give it for every fixed lap. The moment assertions follow by integrating the tails, with divergence at order $`\gamma`$.

## 7. Moving away from balance

### How many fresh turns do we have to inspect?

For a rare event, squaring its fair probability in (2) could cost too much. When flipping every fresh turn preserves the event, $`P_p(E)=P_{1-p}(E)`$. Taking the square root in (2) gives

```math
P_p(E)\ge (1-d^2)^{m/2}P_{1/2}(E).
```

Take a fixed list of independent signs. On the first encounter with a free tile in the current lap use the next entry, and use no entry under a lock. On a second visit in the same upper arc the tile keeps its sign. A twice-read tile is free for the next lap and uses a new entry if reached there. Each requested entry is independent of the recorded past, so this rule gives the joint law of the two laps. It simply integrates out the unused coordinates under locks in §3. Leave any unused suffix in the list. Interchanging R and L reflects the walk left to right about the home column. It preserves the order of fresh reads and all durations. For $`md^2\le1/2`$ we may retain at least half the fair probability.

Choose an integer $`N`$ of order $`d^{-2}`$ with $`Nd^2\le1/2`$. The event $`L_1\ge N`$ can be decided with $`N`$ entries. Transfer its probability and multiply by $`N`$ to get $`\mathbb E_p L_1\ge c N^{1-\gamma}`$.

For lap two we have to get through lap one first. Take $`u=\lfloor a_0 N^{\alpha/\gamma}\rfloor`$ with a sufficiently small positive constant $`a_0`$. At balance,

```math
\Pr(L_2\ge u,\ L_1\le N)
\ge c u^{-\gamma}-C N^{-\alpha}
\ge (c/2)u^{-\gamma}.
```

Take $`d`$ small enough that both thresholds lie in the range of Theorem 3. Explicitly, in $`\{\mathrm R,\mathrm L\}^N`$ accept a list if the first arc ends in at most $`\lfloor N/2\rfloor`$ upper moves and the second takes at least $`\lceil u/2\rceil`$ upper moves. This test is decided within $`N`$ upper moves. If the first upper arc takes more than $`\lfloor N/2\rfloor`$ moves the event has already failed. Otherwise the second arc takes no more upper moves than the first. Reflection preserves both conditions. Thus $`\mathbb E_p L_2\ge c' N^{\alpha(1-\gamma)/\gamma}`$.

For either member of a later fixed pair the reset probability is bounded below near balance. The lower powers of $`1/d`$ are therefore $`2(1-\gamma)`$ at odd indices and $`\rho=2\alpha(1-\gamma)/\gamma`$ at even indices. The second is smaller and suffices for all indices. In particular, the ratio of each fixed mean duration to the mean first exit distance goes to infinity.

### An upper power for any fixed number of laps

For a fixed $`k`$ reserve the annulus of radii $`2n,5n`$ in the first field, then multiply both radii by eight in each new field. If all these annuli lack a minority crossing, the remembered corners stay within the successive outer boxes. Indeed the initial corners fit in the first inner box, and each later seed set lies inside its designated inner box. Use the fresh-cluster inclusion of §2 before any lock overrides. With $`D_k`$ a constant this gives, by the area bound and §5,

```math
\Pr_p(T_k>D_k n^2)\le k\exp(-c d n^\beta).
```

Sum over the intervals from $`D_k n^2`$ to $`D_k(n+1)^2`$, enlarging constants for small $`n`$. The sum of $`(2n+1)e^{-c d n^\beta}`$ is $`O(d^{-2/\beta})`$ by comparison with the integral after rescaling by $`d^{1/\beta}`$. This proves the upper power in Theorem 3 with $`a=2/\beta`$.

## 8. Homecomings on a single run

Even infinite means leave a useful guarantee in physical time. Write $`H(t)=\max\{k:T_k\le t\}`$, with $`T_0=0`$.

**Theorem 4.** There are absolute constants $`\eta,c>0`$ and $`C<\infty`$ such that for every $`0<p<1`$ and $`k\ge1`$,

```math
\mathbb E_p T_k^\eta\le C^k,\qquad
H(t)\ge c\log t\quad\text{eventually with probability one}.
```

The date from which the inequality holds can depend on the run and the odds. At unequal bias the earlier [physical-clock bounds](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/studies/mirror-bias/PAPER.md) are stronger. The point here is that the guarantee survives at balance.

Let $`J(A)`$ be the least nonnegative $`j`$ for which the square of radius $`2^j`$ contains the remembered corners. A fresh minority connection from this square to outside radius $`2^{j+n}`$ must evade order $`n`$ independent opportunities for majority circuits. In particular its probability is at most $`C_0 q^n`$ with $`0<q<1`$ independent of $`p`$ and $`j`$.

Here is the exact finite assumption needed for the Lean argument. At balance, for every $`i\ge0`$, the probability of some connection from the square of radius $`2^{i+1}`$ to outside radius $`2^{i+2}`$ is at most $`q^2`$. Box crossing gives this for large scales for either colour. At the finitely many smaller scales, closing all incident bonds of the inner square has positive probability. Enlarge $`q`$ if necessary. For a long crossing, cut at its first exit from radius $`2^{j+n}`$ and separately at its last departure from that square. The prefix uses only bonds incident to the square. The suffix after that departure uses none, and starts inside radius $`2^{j+n+1}`$. For a crossing out to the next two levels these are disjoint witnesses. One can also restrict the second test to bonds outside the first set and use independence. The increasing-event inequality of §5 and monotonicity give a factor $`q^2`$ every two levels, so $`C_0=q^{-1}`$ suffices.

By §2 an increase of more than $`n`$ in $`J`$ forces such a fresh connection. Choose $`s>1`$ with $`sq<1`$. Summation over the level increments gives

```math
\mathbb E[s^{J(A')}\mid\text{past}]\le
\left(1+\frac{sC_0}{1-sq}\right)s^{J(A)}.
```

Call the factor $`B_0`$. After $`k`$ laps the expected scale weight is at most $`B_0^k s^{J(A_0)}`$. The initial level is at most one for either colour, even with the extra seed tile used in Lean. The square has at most $`9\cdot4^{J(A_k)}`$ corners. Thus $`T_k\le72k4^{J(A_k)}`$. Take $`\eta>0`$ with $`4^\eta<s`$ and absorb polynomial factors into $`C^k`$. Choose $`A>1`$ with $`A^\eta>2C`$. Markov's inequality makes the probabilities of $`T_k>A^k`$ summable. By the first Borel–Cantelli lemma only finitely many failures occur with probability one. Put $`k=\lfloor\log_A t\rfloor`$ to finish.

The logarithm here counts guaranteed homecomings as the clock advances. The logarithm in Theorem 2 measures a distance as the bias vanishes. Neither determines whether the balanced ant spends a positive fraction of its time coming home.

## 9. What is formally checked?

The accompanying `Phase` library builds on [TurmiteLean at revision 101e798](https://github.com/lcww1/turmite-lean/tree/101e798ab36e33bc883808d74f4f95203a3ffa91). The new namespace is `TurmiteLean.Redraw.Probability.Phase`. The Lean model uses the ideal law of independent fields and a finite lock mask for words containing both signs. Every rational $`p`$ strictly between zero and one occurs. The lap with mathematical index $`j`$ has code index $`j-1`$. The elapsed clock counts twice the upper duration of each lap, using the established reflected return.

| Result | Lean scope |
|---|---|
| Theorem 1 | `volume` treats an arbitrary sign law below one half for the tracked colour. `biased`, `finiteLap`, `balanced` and `singularity` prove the fixed-index statements for words. `evalSeries` and `locallyAnalytic` identify a common series and prove complex analyticity at each unequal word probability. These conclusions need no box-crossing hypothesis. |
| Theorem 2 | `pocketBound` proves the finite counting and transfer given the pocket data. `manyStarts` combines cut counting, path packing, disjoint occurrence, covariance and differentiation at density at most one half, given the finite crossing, congestion, count and query bounds. `logLower` and `logUpper` sum dyadic tail estimates under explicit hypotheses. |
| Theorem 3 | `leafBound` counts leaves given the branching conditions. `tapeBound` proves the finite symmetric likelihood comparison. The geometry, both time tails, reflection of the list, the number of signs consumed and both power estimates are arguments on paper. |
| Theorem 4 | `consequence` proves a positive common moment order for all fixed lap counts and the eventual integer logarithm bound, assuming only the fixed-ratio fair crossing bound `blockInput` in §8 in addition to the word and numerical hypotheses. `criticalInput` gives the scale moment bound. The common constants, including $`c`$ for all probabilities, and the displayed $`C^k`$ version follow in the text. |

The real-parameter extension of the dynamical statements is in the text. The new `shared` estimate bounds the displacement by both upper lengths. The stronger containment used in §§6–7 is the earlier `first_two` result discussed in §1. The proof for `threads` takes finite bond sets as input, and the dyadic estimates take numerical sequences. Identifying those inputs with long ant paths and their tail probabilities is part of §§4–5. The classical box-crossing theorem, the planar constructions supplying the finite counting and shell hypotheses, and the geometric application to the ant are outside this Lean check. In particular, the file checking the number of leaves does not certify a construction of the tree from a physical path.

Lean 4.34.1 replayed all 33 new modules. Nanoda checked the dependency closure of 223 named declarations with bodies, comprising 157 theorems and 66 definitions or abbreviations. The closure contains 50,714 declarations. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. Five rejection tests passed. The source bundle contains the statements, a guide to the hypotheses with examples, the audit, replay scripts and exact examples. These computations check conventions in small cases and play no role in the asymptotic proofs.

### Where the estimates leave us

Three questions remain particularly sharp. Does $`(\mathbb E_p |M|)/\log(1/d)`$ have a limit? Do the first two lap durations have the same critical moment threshold despite shortcuts? At balance, does $`H(t)/t`$ tend to zero? Even the combination of infinite fixed-index means and many short laps leaves that last question open. The lap sequence remembers its past.

### Acknowledgements

Part of Liam Welsh's TurmiteLean research programme. Thanks to rayhandestian for [*slow-ants*](https://github.com/rayhandestian/slow-ants/blob/ed0fd838e71437a2ff47039e6a88783306b74fc7/docs/attempt.md) and the mirror-redraw ideas that motivated this series. The arguments here concern the ideal random redraw. They imply no corresponding probability law for an ant following a deterministic wheel.

Codex prepared the manuscript and Lean development. Claude Code and Google Gemini independently reviewed the mathematics and the supplied theorem statements. The paper incorporates revisions following both reports.
