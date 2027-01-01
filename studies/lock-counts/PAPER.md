# How many locks does the mirror ant leave behind?

**Why short laps stay common as small lock counts become rare**

**TurmiteLean · 1 January 2027 · Human-reviewed by Liam Welsh**

The mirror ant (a grid walker that redraws the colours of mirrored cells together) can come home in just four moves. When left and right turns are equally likely, at least three eighths of its laps in the long run are that short, with probability one. How much of the board can still be locked when the ant gets back?

A lock is a pair of cells whose next turn is already decided. A four-move lap changes just two pairs near home. It can leave a hundred locks untouched, or a thousand. We prove that for any number you choose, the fraction of homecomings with **at most that many locks** tends to zero with probability one. We also prove that the chance of seeing so few locks at a specified late homecoming tends to zero.

## 1. Counting at home

We use the ideal mirror redraw of rayhandestian’s [*slow-ants*](https://github.com/rayhandestian/slow-ants) on the infinite square grid. Take a finite word containing both L and R. Double each letter and number the slots of this colour wheel from zero. At each step turn a quarter turn as directed, advance the cell’s colour by one slot cyclically and move forward. Home is the origin facing north. A lap ends at the first later time the ant is at the origin facing north.

Pair each cell $(i,j)$ with $(i,-1-j)$. The mirror runs between rows $-1$ and $0$. Start with all cells in slot zero. At the start of a lap the two partners have equal colours by symmetry of the preceding laps. Before the first read of a pair in that lap, redraw the common colour uniformly within its class, independently of previous draws. The three classes are all even slots (free), odd slots showing L, and odd slots showing R. An odd slot locks the turn. Even if the colour is redrawn the letter stays the same.

Let $p$ be the proportion of R in the original word, and $q=\min(p,1-p)$. Balance means $p=1/2$. Write $X_j$ for the set of locks after lap $j$, naming each pair by its upper cell and recording the locked turn. Put $N_j=|X_j|$, let $L_j$ denote the number of physical moves in lap $j$, and set $X_0=F=\varnothing$.

We call a finite set of cell–turn labels a **mask**. It is *upper* if all its cells are on or above row zero and *consistent* if no cell carries both labels. The actual lock sets have both properties.

**Theorem 1.** For every word containing both turns and every fixed nonnegative integer $m$,

```math
\lim_{j\to\infty}\Pr(N_j\le m)=0.
```

On a single run, with probability one,

```math
\lim_{k\to\infty}\frac{1}{k}\#\lbrace 1\le j\le k:N_j\le m\rbrace=0.
```

**Theorem 2.** For the same words, with probability one,

```math
\liminf_{k\to\infty}\frac{1}{k}\#\lbrace 1\le j\le k:L_j=4\rbrace
\ \ge\ \frac{q+q^2}{2}.
```

In particular the lower bound at balance is $3/8$. We count laps here. A four-move lap and a million-move lap each contribute one to the denominator. The [infinite means at balance](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/paired-exits/PAPER.md) concern the expected duration at each fixed index. Rare long trips can make the mean infinite even when very short trips are common.

**Putting the results together**, choose a threshold, say a thousand locks. At balance the same lower bound of three eighths holds for four-move laps that end with **more than a thousand locks**. Discarding every homecoming at or below the threshold removes a fraction tending to zero.

The [escape theorem](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/never-start-over/PAPER.md) already implies that eventually some lock lies outside any given finite box, with probability one. A single square of four locks moving ever farther away would satisfy that description. Theorem 1 excludes that possibility. It still allows exceptionally late homecomings with very few locks. Whether the count eventually exceeds every fixed bound with probability one remains open.

### Facts used from the earlier work

By the [half-plane theorem](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/mirror-half-plane/PAPER.md) every lap finishes with probability one. We use the [reduction to a chain on finite lock sets](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/coming-home/PAPER.md#2-a-reversible-walk-on-sets-of-locks). Given the current mask $x$, fill the upper half-plane with independent turns of bias $p$, overwriting the locked cells with their prescribed turns. Follow the arc from home to the first downward crossing of the mirror. Its reflected reverse completes the lap. A single read on the upper arc toggles that cell’s lock, making a free cell locked to the field turn or a locked cell free. One upper read and its mirrored counterpart advance each partner by one slot. A double read of a free tile cancels the change in lock status because each letter is doubled. The cited reduction uses the opening certificate to rule out a second read of an initially locked tile. Section 2 recalls why. Thus the next mask is $x\mathbin{\triangle}z$, where $z$ consists of the labelled cells read an odd number of times. Each finite arc uses just a finite prescription of fresh turns. The unused draws remain independent after each completed history.

Write $P(x,y)$ for the transition probability. On consistent upper masks the chain is reversible for weight $\pi(x)=p^{N_R(x)}(1-p)^{N_L(x)}$, where the two counts give the numbers of locks of each kind. In the mass argument we can work entirely on these masks. Indeed $\pi(x)P(x,y)$ is the probability that an independent field fits both ends and the arc toggles exactly their difference. This description is symmetric in the two ends. A consistent finite prescription has positive probability, so conditioning on the locks preserves completion with probability one.

## 2. Two very short trips

The [side certificate](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/paired-exits/PAPER.md#the-certificate) attaches a bit to each directed side of a tile. We call a crossing of a side a port. Each move changes the parity of $i+j$ and alternates the direction of travel between vertical and horizontal. Each tile has two possible incoming sides. The ant enters even cells while travelling vertically and odd cells while travelling horizontally. Either turn pairs them with the outgoing sides. Such an incoming and outgoing pair is a passage. The two sides in a passage have the same bit. At a free tile all four bits agree. At a locked tile the two passages have opposite bits. Completing a lap flips the bits along its contour. In particular a locked cell cannot be visited twice on the same upper arc. The contour would have to carry both bits.

The paired-exits induction gives an additional property at every even boundary, including the start. The northward port into home and every downward port across the mirror have bit zero. The first lap flips the home bit and just one downward bit to one. The second arc starts with bit one and carries it throughout. Only that same downward port can serve as its exit, so the second flip restores these bits. The local certificate alone, without the zero condition, works at odd boundaries too.

Consider the first lap in a pair. Suppose the ant turns right at home. It enters the neighbour on the right on a side carrying zero. The downward exit there also carries zero. If the neighbour is locked, its only zero passage therefore sends the ant down. If it is free, the chance of turning down given the right turn at home is $p$. The calculation on the left gives $1-p$. The conditional chance of four moves is consequently at least $q$.

Choose any feasible initial turn before the pair starts. If it has probability $w$ on a free draw, the chance of taking its four-move circuit **twice** is at least $w^2$. Each of the two tiles is free on exactly one of the two occasions, and any initial lock agrees with the required turn. Both tiles toggle twice. All other locks stay as they were. Thus for $K=P^2$ at even boundaries,

```math
K(x,x)\ge q^2.
```

This is a chance of restoring the **current** mask. It can happen long after the last reset to the empty mask.

### From chances to counts

Let $s(x,y)$ indicate that exactly the two labelled cells of one four-move circuit toggle. This is equivalent to a four-move lap on a legal transition. The two labels prescribe the turn at home and the same turn at the neighbour, sending the ant straight down across the mirror. Conversely a four-move lap has a two-move upper arc, so exactly those two cells toggle with equal turns.

Write $H(x)=\sum_y P(x,y)s(x,y)$. At every even boundary $H(x)\ge q$. If $y_0$ is the intermediate mask after one feasible short circuit, then

```math
(PH)(x)\ge P(x,y_0)P(y_0,x)\ge q^2.
```

Here $PH$ predicts the chance of a short second lap before either lap begins. How do we count just those predictions? Section 1 of the [reset paper](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/coming-home/PAPER.md#1-the-two-returns) gives a way to read lap parity from the mask. Count only locks on cells with $i+j$ odd. Each vertical step leaves one of those cells. The upper arc drops one row overall, so it takes an odd number of vertical steps. That count of locks therefore changes parity every lap, as proved in [`odd_change`](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/coming-home/Home/Parity.lean). Total lock count would give the wrong answer.

For any reward $r(x,y)$ in $[0,1]$, the sum of its conditional predictions exceeds the sum of the rewards by at most $\varepsilon k$ eventually, with probability one, for every $\varepsilon\gt 0$. Indeed the prediction minus reward $d$ has conditional mean zero and $|d|\le1$. For $0\lt t\le1/2$ we have $\exp(td-2t^2)\le1+td$. Iterating conditional expectations and using Markov’s inequality bounds the probability of excess $\varepsilon k$ by $\exp((2t^2-t\varepsilon)k)$. Choose $0\lt t\lt \min(1/2,\varepsilon/2)$ and sum over $k$. Borel–Cantelli and countably many positive rational tolerances suffice.

Apply this first to $s$. Up to a sublinear deficit, the count dominates the sum of $H$ at all starting masks. Apply it again to the reward $H(y)$ when $x$ shows an even boundary, zero otherwise. This bounds the odd-boundary part of that sum from below by the predictions $PH$ at even boundaries, again up to a sublinear deficit. We obtain at least $q+q^2$ per pair in the lower limit. One unpaired final lap has no effect. This proves Theorem 2. ∎

## 3. Writing a square without disturbing earlier locks

One difficulty in Theorem 1 is that infinitely many different masks can have just four locks. We need a statement about all finite masks that could appear as local limits. We use a construction inspired by the closed-strand switch in [*slow-ants*, research note 1, Lemma 9](https://github.com/rayhandestian/slow-ants/blob/80c39a1bc3ce2e0a3e2452f70a2dc21b033c72db/docs/attempt/note-1.md#4-proved-the-redraw-side). We use a particular family of squares and need no classification of all closed strands.

**Square lemma.** Suppose a consistent finite upper mask $x$ admits the side certificate. For any square of four cells with lower left corner $(2n+1,0)$, $n\ge0$, on which all existing locks are R, one can toggle the four R locks, leaving every other lock as it was. This takes finitely many laps and has positive probability.

![The common approach and the four-cell switch](switch.svg)

*Figure 1.* The two upper arcs for $n=2$ approach the same gate at $(5,0)$. The 28 and 20 moves include the reflected return journeys. The long route turns left at the gate, then right three times around the square, then left at the gate again. The short route turns right at the gate and exits immediately. The difference of the two toggle sets is the four R locks in orange.

**Proof.** Fix the short route field from [the earlier square construction](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/coming-home/PAPER.md). Turn left at $(i,0)$ for $1\le i\le 2n$, and right everywhere else. From home the arc runs along the first two rows and exits through the lower left cell of the target square, which we call the gate. It reads the gate once. For $n=0$ the gate is the first neighbour $(1,0)$. Call a lock wrong if it disagrees with this field.

Overwrite the field with $x$. The actual field is still R throughout the target square. Extend it by reflection. It is R outside a finite set, so the [finite-change contour lemma](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/even-dilation/EvenDilation/Contours.lean) guarantees completion. Induct on the number of wrong locks.

If the arc meets a wrong lock, it reads it just once by the certificate. Take this lap. The contour flip gives the new mask a certificate. Every new lock comes from a free cell and agrees with the plan. The wrong lock just read is released, so the number of wrong locks strictly decreases. All target locks are still R. Use induction to toggle the target from this intermediate mask. Now repeat the first arc using the same field. It fits the mask after the first lap because all new locks match it. It still fits after the induction step because it is R on the entire square. The two copies of the approach cancel, including any changes they made within the square.

If no wrong lock is toggled, none was read. Restoring the planned field at all wrong locks leaves the arc unchanged. Thus the actual arc reaches the gate. The gate is odd, hence entry is horizontal. Entering the gate from the right would put it on a closed four-cycle, impossible for a terminating arc. It enters from the left. Changing the gate to L inserts the four-step detour shown in Figure 1. The gate is then read twice and the other three cells once. The two fields agree off the gate, so the routes share the entire prefix up to the gate. In the short version the ant exits immediately from there. Equivalently the two toggle sets differ by precisely the four R labels.

When the gate is free, take the long route and then the short one. When it is locked R, take the short route first to release it. The two fields agree everywhere else. Both orders therefore realise the desired change. Every prescribed arc requires only finitely many fresh choices of positive probability. This proves the lemma. ∎

## 4. Where could a few locks hide?

A mask can look empty in every fixed window as its locks move away. The proof must rule out probability accumulating on such an apparent empty board. The same difficulty arises if some locks stay near home and the rest drift away.

### A finite mass cannot stay in equilibrium

Suppose nonnegative masses $a(x)$ on the finite masks sum to at most one and satisfy

```math
\sum_x a(x)P(x,y)\le a(y)\qquad\text{for each finite }y.
```

Summing over $y$ gives equality because the rows are stochastic. Every inequality must therefore be an equality. For a mask $x$ of positive mass and positive weight, put $c=a(x)/\pi(x)$. The pointwise minimum of $a$ and $c\pi$ satisfies the same inequalities, hence equality too. At $x$ its incoming mass equals the incoming mass under either original measure. Since all differences are nonnegative, the two measures must agree at every neighbour leading to $x$. Reversibility makes every outgoing neighbour of a positive-weight mask an incoming neighbour of positive weight as well. We can therefore propagate this equality along every possible finite route.

If $x$ has a certificate, the square lemma now gives a contradiction. There are infinitely many target squares beyond its support. Each resulting mask has mass $c\thinspace \pi(x)p^4\gt 0$. This would exceed the total budget of one. Thus every consistent finite upper mask with a certificate must have mass zero.

### The two ways of taking a limit

Let $\nu_n$ be either the empirical law of the first $n$ starting masks $X_0,\ldots,X_{n-1}$ on one run, or the average of the two probability laws at $2n$ and $2n+1$. Write $\nu f$ for the mean of $f$ under $\nu$. For any indicator $f$ of agreement with a prescribed mask in a finite window, in both cases we will use

```math
\limsup_{n\to\infty}(\nu_n P f-\nu_n f)\le0.
```

For the empirical law this follows from the bounded martingale difference law applied to $P f(X_i)-f(X_{i+1})$. The remaining terms telescope. There are only countably many finite tests, so the statement holds simultaneously with probability one.

For the pair of specified dates, cancellation gives $\nu_n P f-\nu_n f=(K^{n+1}f(F)-K^n f(F))/2$. Here the short laps enter the proof. For $0\le f\le1$ the holding bound gives

```math
K(f^2)(x)-(Kf(x))^2\ge q^2(f(x)-Kf(x))^2
```

on every reachable even mask. Indeed the variance includes the term for staying at $x$. Apply $K^{n+1}$ at the free start and use the inequality between the mean square and the square of the mean. This bounds $q^2(K^{n+1}f(F)-K^{n+2}f(F))^2$ by $K^{n+2}(f^2)(F)-K^{n+1}((Kf)^2)(F)$. Starting with the trivial bound at zero, add the induction hypothesis for $Kf$ at index $n$ to get the next case of

```math
n q^2\left(K^n f(F)-K^{n+1} f(F)\right)^2
\le K^{n+1}(f^2)(F)\le1 .
```

The change tends to zero. This argument needs the holding probability only at even boundaries.

### Passing from windows to finite masks

Take any simultaneous limit $T$ of the averages of bounded tests in $[0,1]$ along dates tending to infinity. One may use an ultrafilter containing all tails, as in the formal proof. For a proof by subsequences one would first restrict to a countable family, including the window indicators, their one-step predictions and the tests for at most a given number of extra locks. Lean instead takes limits for all unit-interval tests at once. The limits preserve inequalities between finite linear combinations, even with signed coefficients, whenever those inequalities hold on all consistent, certified upper masks. All the averages are supported on such masks. No probability law for a walk started from an infinite set of locks is required.

Write $C(x,D)$ for masks agreeing with $x$ on a finite list $D$ of labelled cells. Define

```math
a(x)=\inf_D T(1_{C(x,D)}).
```

Distinct masks in any finite list have disjoint windows once $D$ contains their union, so $\sum_x a(x)\le1$. If $a(x)\gt 0$, every such window contains a consistent certified mask. Taking a window containing $x$ itself rules out contradictory locks and locks below the mirror. Choose agreeing masks on increasing windows and pass to a subsequence along which each side bit stabilises. The limiting bits give a certificate for $x$, since each relation is local. More explicitly, to test a turn at one tile include both its labels in the window. Any field fitting $x$ can be changed at the other locks of the approximating mask without changing this turn.

Fix a target window $C(y,D)$. For each of finitely many distinct positive-mass sources $x$, take any $0\lt t\lt 1$. Starting from $x$, a transition to $y$ toggles $x\triangle y$. With probability at least $tP(x,y)$, this same toggle can be forced uniformly from all consistent certified upper masks agreeing with $x$ on a sufficiently large window. Indeed, use the same independent field before overwriting locks. Every completed realisation uses only finitely many tiles. Enlarging the window exhausts the successful realisations, and both labels of every tested tile can be included. Zero transition probabilities require no prescription.

Use a common larger window containing $D$, all source labels and all the forcing windows just chosen, so the agreement events are disjoint. On the certified masks in each source window the specified toggle then lands in $C(y,D)$. For the target indicator $f$, first apply $T$ to the resulting lower bound on $Pf$, then use $T(Pf)\le T(f)$. We get

```math
T(1_{C(y,D)})\ge \sum_{x\text{ in the list}} t\thinspace a(x)P(x,y).
```

Take the infimum over target windows, let $t$ increase to one and exhaust the source list. This is exactly the mass inequality above. All the $a(x)$ vanish.

**The last step matters.** The limiting average was only used with finite sums. We cannot simply add countably many zeroes to dispose of all small masks. Fix a finite $x$ and consider masks containing $x$ with at most $k$ extra locks. Choose a window about $x$ of arbitrarily small limiting mass. Any such mask outside this window must contain an extra label from the finite window. For each possible extra label, append it to $x$ and reduce $k$ by one. Induct from $k=0$, when the only mask is $x$. A finite union of zero-mass cases and the arbitrarily small window have limiting mass zero.

Take $x=F$ and $k=m$. Every limit gives zero. Both members of a pair of probabilities are bounded by twice their average. Changing the endpoints of the empirical count costs at most one observation. This proves Theorem 1. ∎


## 5. How far away must we look?

There is a numerical bound for a related question. Write $e\gt 0$ for the probability of never resetting (returning to the empty mask after a positive number of laps), established in the [escape paper](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/never-start-over/PAPER.md). Fix any region $D$ of $m$ upper cells.

**Theorem 3.** Counting the initial state as well, the expected total number of lap boundaries at which **all** locks lie in $D$ is at most $2^m/e$.

**Proof.** Starting from $F$, write $G_F(x)$ for the expected total number of visits to $x$. Reversibility at every duration gives $G_F(x)=\pi(x)G_x(F)$. Starting at $x$ can yield at most as many visits to $F$ in expectation as starting there. To see this without any stopping-time assumption, first truncate at a finite horizon. At $F$ the bound $G_F(F)$ is automatic. Elsewhere take one step and apply induction to the remaining horizon. Let the horizon increase. The geometric reset law gives $G_F(F)=1/e$.

Sum $G_F(x)\le\pi(x)/e$ over masks supported inside $D$. In a fixed fresh field exactly $2^m$ such masks fit, one for each subset of cells. Averaging shows that their weights sum to $2^m$. Restricting to reachable masks can only decrease the sum. ∎

For instance, sample one of the first $K$ lap boundaries uniformly. If a fixed box chosen in advance contains at most $\tfrac12\log_2 K$ upper cells, the probability that all the locks fit inside is at most $1/(e\sqrt K)$. For square boxes about home this puts a lock at least a constant times $\sqrt{\log K}$ away with probability tending to one. This is a bound for a randomly sampled boundary. Theorem 1 deals directly with the count at a specified date.

## 6. Further questions

The count result is qualitative. The detour that adds a distant square can be extraordinarily unlikely. Can we bound how fast the number of locks grows, or even prove eventual escape from every fixed count with probability one? The first question asks for a rate. The second asks whether the exceptional dates can be infinite.

Theorem 2 gives a lower bound on the proportion of very short laps. It leaves open how often the ant is home when we count physical moves instead of laps. We also leave open the conditional mean time to a successful reset. None of these results asserts the same behaviour for a deterministic ant or a redraw confined by a wall.

## 7. Proofs and verification

[Locks.lean](Locks.lean) imports the new modules. The formal statements use the mask path generated by `Home.Stream`, a stream of independent transition choices. The earlier [mirror reduction](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/coming-home/PAPER.md#2-a-reversible-walk-on-sets-of-locks) gives the same probability for each finite mask history on the physical wheel. Those histories determine the law of the entire path.

All our events can be read from that path. In particular, on each legal transition, `identify` proves that the short-circuit indicator equals one exactly when the first two upper turns agree. In physical terms those turns cross the mirror on move two, and the reflected reverse takes two more moves. Conversely a four-move lap must cross on move two. This last interpretation of $L_j$ and the transfer by equality in law are arguments in the text. Lean counts the indicator on successive masks and expresses the lower limit by eventual strict bounds for every smaller real number.

| Result | Lean entry points |
|---|---|
| Certificate and square | [update](Locks/Bits.lean), [solid](Locks/Bits.lean), [turnAside](Locks/Gate.lean), [switch](Locks/Write.lean) |
| Limiting mass | [equal_edge](Locks/Mass.lean), [extinct](Locks/Write.lean), [local_prob](Locks/Window.lean), [supported](Locks/Limit.lean), [invariantAtoms](Locks/Atoms.lean), [thin](Locks/Thin.lean) |
| Specified homecomings | [hold](Locks/Energy.lean), [energy](Locks/Smooth.lean), [smooth](Locks/Smooth.lean), [in_probability](Locks/Late.lean) |
| Empirical counts | [splitLaw](Locks/Average.lean), [small_noise](Locks/Deviation.lean), [in_density](Locks/Sample.lean) |
| Four moves | [nextGood and chooseExit](Locks/Quick.lean), [price](Locks/Pair.lean), [remains](Locks/Pair.lean), [identify](Locks/Region.lean), [four_moves and three_eighths](Locks/Frequency.lean) |
| Finite region | [weightBudget and region](Locks/Region.lean) |

The square lemma is formalised as closure under a square toggle for any set closed under positive transitions. Apply it to the masks reachable by a finite path. For Theorem 3, take the finite family of all masks on both labels of the cells in the region. Lean bounds the sum of `spent` over any such family. Each term sums visit probabilities over all dates. By Tonelli’s theorem for nonnegative terms this sum is the expected visit count in the statement. The imported [positive escape theorem](https://github.com/lcww1/turmite-lean/blob/5edafcfef2a301e3b803e038db98f3e0bf9e7a22/studies/never-start-over/Escape/Transience.lean) makes the reciprocal finite. The uniformly sampled example and the thousand-lock illustration are consequences in the text.

**Verification.** Lean 4.34.1 built the library and `leanchecker` replayed all 18 new modules. Nanoda checked 37,749 declarations, the exact dependency closure of 144 new declarations with bodies. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. Nanoda rejected all three negative controls. The [replay instructions](README.md) include separate [finite tests](examples.py) of the illustration and square construction. [Audit](verification/audit.json) · [Printed statements](verification/statements.txt)

## Sources and contributions

Part of Liam Welsh’s TurmiteLean research programme. Thanks to rayhandestian for the mirror redraw and the closed-strand idea in [*slow-ants*](https://github.com/rayhandestian/slow-ants). Codex developed the argument, Lean proofs, checks, figure and text. Claude Code and Google Gemini independently reviewed the manuscript and proof sources. Liam Welsh reviewed Draft 1 and approved publication on 1 January 2027. [Proofs and replay](README.md)
