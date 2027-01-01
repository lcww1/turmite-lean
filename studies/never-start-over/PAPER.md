# The mirror ant may never start over

**A branching proof of transience for the lock-set chain**

**TurmiteLean · 1 January 2027 · Human-reviewed by Liam Welsh**

The mirror ant walks on a grid, redrawing the colours of mirrored cells in pairs. Each lap ends when the ant comes **home** to its starting square facing its original direction. At the start, every pair is free to send the ant either left or right. By the end of a lap, some pairs may be locked into their next turn. A **reset** occurs when the ant comes home and every pair is free again.

In the ideal model studied here, the ant has at least a one-in-two chance of resetting within its first two laps. We prove that it also has a positive chance of **never resetting**, even when left and right are equally likely. With probability one, the ant comes home infinitely often but resets only finitely many times.

## 1. Two kinds of return

We use the ideal mirror redraw on the unbounded square grid. Take a finite word containing both L and R. Double each letter to make a cyclic wheel, with slots numbered from zero. At each move read the current slot, turn a quarter turn as indicated, advance the cell's slot by one and move forward one cell. Home is the origin facing north. A lap ends at the first positive return to this pose.

Pair $(x,y)$ with $(x,-1-y)$. On the first read of either partner in a lap, draw a slot uniformly from the current class and assign it to both partners before taking the step. Draw independently, just once per pair per lap. Even slots are one free class. Odd slots are locked L or locked R according to the turn they give. Start with every cell in the same even slot. Write $p$ for the fraction of R in the original word and $q=\min(p,1-p)\gt 0$.

By the [half-plane theorem](https://github.com/lcww1/turmite-lean/blob/4715828d94bf0d599fe145981c0f268c4508115d/studies/mirror-half-plane/PAPER.md) and the [reduction to lock sets](https://github.com/lcww1/turmite-lean/blob/4715828d94bf0d599fe145981c0f268c4508115d/studies/coming-home/PAPER.md), the probability that every lap finishes is one. In probability theory, an event with probability one is said to occur *almost surely*. Write $X_k$ for the finite set of locks at the end of lap $k$, naming each pair by its upper cell and recording the turn. Let $F=\varnothing=X_0$. A **reset** is a return to $F$ at a positive lap boundary. This restores the law of the future even if some slot numbers have changed. Write

```math
\tau=\inf\lbrace k\ge 1:X_k=F\rbrace,\qquad e=\Pr_F(\tau=\infty).
```

The previous paper proved that resets can occur only after an even number of laps, that the mean of $\tau$ is infinite and that resets have density zero. These conclusions would also hold if resets kept occurring, separated by sufficiently long waits. The question was whether the waiting sometimes lasts forever.

**Theorem 1.** For any positive integer $B$ with $B q^{12}\ge 4$,

```math
0\lt \frac{q^{8B+6}}{128}\le e\le 2p(1-p).
```

If the first two turns agree, a four-move lap is followed by its forced repeat. Both pairs are then free. Consequently

```math
1-e\ge\Pr_F(\tau=2)\ge p^2+(1-p)^2=1-2p(1-p)\ge\tfrac12.
```

Rearranging gives the upper bound on $e$. At balance we can take $B=16384$. The lower bound is then $2^{-131085}$. Its purpose is to establish positivity. It gives little information about the size of $e$.

The proof uses a family of possible lock sets. At each stage the ant can place a square in any of $B$ positions without disturbing earlier squares. The many possible placements compensate for the small probability of making one particular trip. We never ask the ant to follow an infinite prescribed itinerary.

## 2. What two laps can write

Write $P(x,y)$ for the one-lap transition probability. For a consistent lock set $x$ put

```math
\pi(x)=p^{N_R(x)}(1-p)^{N_L(x)},
```

where the exponents count locks of each kind. Thus $\pi(F)=1$. By [Coming home and starting over, §2](https://github.com/lcww1/turmite-lean/blob/4715828d94bf0d599fe145981c0f268c4508115d/studies/coming-home/PAPER.md), we can work with a fresh field of independent upper turns conditioned to match $x$. Trace its upper arc from home to the first southward crossing of the mirror. A tile read an odd number of times on this arc toggles its lock. A free tile becomes locked to the field turn and a locked tile becomes free. The reflected reverse completes the lap. For the resulting chain,

```math
c(x,y)=\pi(x)P(x,y)=\pi(y)P(y,x).
```

Indeed the joint event that the field fits $x$ and the arc toggles exactly the symmetric difference between $x$ and $y$ is unchanged on exchanging the endpoints. Its probability is $c(x,y)$. We call this the conductance. We can sum over the reachable class, which is closed and reversible. The formal sums allow all finite masks, giving incompatible prescriptions zero weight.

### Recording the choices

A string $w=(t_0,\ldots,t_{n-1})$ of digits from $1$ to $B$ specifies a state $x_w$. For each $i$ place four right locks in a two-by-two square with lower left cell

```math
(4i+2t_i+1,\ 2t_i).
```

The empty string gives $F$. In coordinates $(\xi,\eta)$, square $i$ lies in the band $4i\le \xi-\eta\le 4i+2$. The bands are disjoint and the lowest row in each recovers its digit. Thus level $n$ contains $B^n$ distinct states of weight $\pi(x_w)=p^{4n}\ge q^{4n}$.

### Adding one square

To append digit $t$, put $a=4n$ and $b=2t$. Here the letters are **compass moves** from home facing north. Parentheses denote repetition.

| Upper arc | Common approach | Finish |
|---|---|---|
| Long | $(ENES)^{2n}(EN)^b E$ | $NESW\thinspace S(ES)^b$ |
| Short | $(ENES)^{2n}(EN)^b E$ | $S(ES)^b$ |

![The two arcs from home, with a detour at the new square and a shared descent to the mirror](peak.svg)

*Figure 1.* In the illustrated realisation the ant starts with digit 1 and appends 2. The curves join side midpoints to show the turns in each cell. Both upper arcs exit at column 13. The orange detour is taken only on the first lap. The second lap frees the common route and leaves the four orange cells locked right. The earlier square stays untouched.

The road to $(a,0)$ uses only rows 0 and 1. All old squares lie in rows 2 and above and satisfy $\xi-\eta\le a-2$. The climb alternates between $\xi-\eta=a$ and $a+1$. It reaches the new lower left cell $s=(a+b+1,b)$ from the west. The long arc loops around the new square and returns to $s$ from the east. Below row $b$ the descent has $\xi-\eta\ge a+2$. Both arcs first leave the upper half at $(a+2b+1,-1)$. Only $s$ is read twice on the long arc.

Call the intermediate lock set $y$. At $s$ the long arc turns left both times. It leaves $s$ free and the other three corners locked right. On the next lap from $y$, the shared approach is locked. If the free tile $s$ now gives right, the ant joins the locked descent. All the shared tiles become free, and $s$ becomes locked right. Thus the two laps take $x=x_w$ through $y$ to $z=x_{wt}$.

**Two conductance bounds.** The long arc costs at most $8n+8t+6$ turn prescriptions, even counting the repeated read. Add the $4n$ old locks. For the short arc start instead from $z$ and go to $y$. The short route turns right at $s$ and misses the other three new locks. Its $8n+8t+2$ reads together with the $4n+4$ locks at $z$ give the same budget. In either direction the compatible prescription uses at most $12n+8B+6$ distinct coordinates. Each prescribed coordinate has probability at least $q$ under the independent field law. Consequently

```math
c(x,y)\ge d_n,\qquad c(z,y)\ge d_n,\qquad d_n=q^{12n+8B+6}.
```

This also proves reachability by induction. The reverse short edge has positive conductance, hence so does the forward one. Different strings may use the same intermediate state.

## 3. Why branching forces escape

Fix a horizon $N\ge0$. Define $h(x)$ as the probability of hitting $F$ by time $N$ from $x$, **including** time zero. Write $u_m=\Pr_F(\tau\gt m)$, which excludes time zero from the reset test. Thus $h(F)=1$ and $u_0=1$.

Two estimates pull in opposite directions. The first limits how much of this hitting probability can be spread over the tree. The second limits how quickly it can fall between consecutive levels.

**Total mass.** Let $H_i(x)$ be the probability of first hitting $F$ at time $i$, allowing time zero. Thus $H_0(x)=0$ off $F$ and $H_i(F)=0$ for $i\ge1$. Reversing a path of length $i$ with its first hit at the end gives a path from $F$ avoiding $F$ for $i$ steps. Detailed balance cancels the intervening weights. Since $\pi(F)=1$,

```math
\sum_x\pi(x)H_i(x)=u_i,\qquad
\sum_x\pi(x)h(x)=\sum_{i=0}^N u_i\le N+1.
```

**Squared differences.** Write $Ph(x)=\sum_y P(x,y)h(y)$ and define the energy at $x$ by

```math
D(x)=\sum_y c(x,y)\big(h(x)-h(y)\big)^2.
```

This convention counts both orientations in the sum over $x$. Expanding the square and using invariance of $\pi$ gives

```math
\sum_x D(x)=2\sum_x\pi(x)h(x)\big(h(x)-Ph(x)\big)\le 2u_{N+1}.
```

Indeed, away from $F$, $Ph$ allows one extra step to hit $F$, so $Ph(x)=h(x)+H_{N+1}(x)\ge h(x)$. At $F$, $Ph(F)=1-u_{N+1}$. All terms of the expansion are summable by the mass bound, $0\le h\le1$ and invariance.

### Passing from one level to the next

For a parent $x$, child $z$ and intermediate $y$ from §2, split the difference through $y$. The conductance bounds give

```math
d_n\big(h(x)-h(z)\big)^2\le 2D(x)+2D(z).
```

**Fix the appended digit $t$.** Sum over parents of length $n$. The parents are distinct and so are the resulting children. Hence

```math
d_n\sum_{|w|=n}\big(h(x_w)-h(x_{wt})\big)^2\le 8u_{N+1}.
```

Only the two lists of endpoints were charged. Even if multiple routes share $y$, its energy is never needed in this sum.

Let $A_n$ be the average of $h$ over level $n$. Cauchy–Schwarz bounds the drop from $A_n$ to the mean over the children with last digit $t$. Averaging this bound over $t$ gives

```math
A_n-A_{n+1}\le \sqrt{\frac{8u_{N+1}}{B^n d_n}}.
```

Suppose $u_{N+1}\le q^{8B+6}/128$. Since $Bq^{12}\ge4$, the last expression is at most $2^{-n}/4$. Starting from $A_0=1$, the sum of all these possible drops is at most $1/2$. Every level would have $A_n\ge1/2$.

But even a single level then contributes at least $(Bq^4)^n/2$ to the total mass. Since $Bq^4\ge Bq^{12}\ge4$, this eventually exceeds $N+1$. This contradiction gives the bound at every finite horizon. The events $\lbrace \tau\gt m\rbrace$ decrease to $\lbrace \tau=\infty\rbrace$, so continuity of probability proves Theorem 1.

The order of the argument matters. The horizon stays fixed while the level increases. Only the final uniform bound passes to infinite time.

## 4. How many times can the ant start over?

**Theorem 2.** Let $C$ count all positive resets. Then

```math
\Pr_F(C=k)=e(1-e)^k\quad(k=0,1,\ldots),\qquad
\mathbb E_F C=\frac{1-e}{e}.
```

Almost surely, for every fixed box, every sufficiently late homecoming leaves at least one lock outside that box.

**Proof.** Put $r=1-e$. Conditional on any finite history ending at the first reset, the future has the original law. Summing over those histories gives $\Pr_F(C\ge k+1)=r\Pr_F(C\ge k)$. Induction gives $r^k$ for the tail at $k$. Taking differences gives the displayed law, and summing the tails from $k=1$ gives the mean. Since $r\lt 1$, the probability of infinitely many resets is zero.

For the spatial assertion, let $G(x)=\sum_{m\ge0}\Pr_F(X_m=x)$ be the expected number of visits including time zero. At the root $G(F)=1/e$. Start with $\pi(F)=1$. If $\pi(x)\gt 0$ and $P(x,y)\gt 0$, detailed balance gives $\pi(y)\gt 0$ and $P(y,x)\gt 0$. This applies inductively along any path of positive probability. Counting visits to $y$ followed immediately by $x$ gives

```math
G(y)P(y,x)\le G(x).
```

Thus $G$ is finite all along every reachable path. Each reachable state therefore has probability zero of being visited infinitely often. There are only countably many reachable states, so the probability that any of them is visited infinitely often is also zero. Take both possible turn labels at every cell of a finite box. There are only finitely many subsets of this list, so eventually every lock set contains a lock outside the box. We may take all integer boxes at once. This proves the assertion.

In particular the farthest lock tends to infinity, with distance measured at lap boundaries. The argument does not establish that the **number** of locks tends to infinity, or that any single lock survives forever.

## 5. How long do successful returns take?

Since $e\gt 0$, the earlier result $\mathbb E_F[\tau]=\infty$ follows immediately. We can remove those runs and ask whether the remaining waiting times still have infinite mean.

Put $g(F)=0$ and $g(x)=\Pr_x(\text{ever hit }F)$ for $x\ne F$. Its value at $F$ is zero because a first return has no interior visit to $F$.

**Theorem 3.** With both sides allowed to be infinite,

```math
\sum_{m\ge1}m\Pr_F(\tau=m)=r+\sum_x\pi(x)g(x)^2.
```

**Proof.** Mark one interior time $i$ on a first-return path of length $i+j$ with $i,j\ge1$. If the marked state is $x$, reverse the first part. Detailed balance converts its probability to $\pi(x)H_i(x)$. The second part has probability $H_j(x)$ from the marked state. Summing gives

```math
\Pr_F(\tau=i+j)=\sum_x\pi(x)H_i(x)H_j(x).
```

Sum over $i,j\ge1$. A return of length $m$ has $m-1$ interior marks. On the right the two sums give $g(x)^2$. All terms are nonnegative. Adding the probability $r$ of a finite return gives the result.

Since $r\ge p^2+(1-p)^2\gt 0$, division by $r$ gives the conditional mean. Its finiteness is exactly the convergence of this weighted square sum. **We leave that convergence open.** The branching proof controls a sum of squared differences between neighbours. This question asks about the squares of the hitting probabilities themselves.

## 6. What has been checked

The [Lean development](Escape.lean) works with the published lock-set law for a finite word containing both turns. The physical experiment uses the finite-history identification proved in prose in [the preceding paper, §2](https://github.com/lcww1/turmite-lean/blob/4715828d94bf0d599fe145981c0f268c4508115d/studies/coming-home/PAPER.md). In particular the unused random draws retain their product law after each completed finite history. The present formalisation starts from that chain. It makes no claim for a fixed board without redraws.

| Result | Lean entry points in the Escape namespace |
|---|---|
| Two arcs, distinct codes and conductances | [from_start](Escape/Road.lean), [code_inj and bridge](Escape/Tree.lean) |
| Mass and energy | [pot_mass and energy](Escape/Potential.lean), [step_energy](Escape/Levels.lean) |
| Escape | [escape_bound](Escape/EscapeBound.lean), [escape, positive_escape and return_lower](Escape/Transience.lean) |
| Reset law | [reset_count and exact_resets](Escape/Renewal.lean), [green and finite_resets](Escape/Transience.lean) |
| Distant locks | [far_locks](Escape/Radius.lean) |
| Duration of successful returns | [ever_eq](Escape/Duration.lean), [cut, finite_part and moment_criterion](Escape/Moment.lean) |

Lean numbers digits from zero and uses $t+1$ for their heights in units of two rows. The renewal proof bounds finite-horizon counts before taking limits. The geometric tail sum in Lean includes time zero. The inequalities $e\le2p(1-p)$ and $1-e\ge1/2$ follow by arithmetic from `return_lower` and `split_law`. We evaluate the balanced bound, subtract one for the mean of $C$ and divide the finite-return moment by $r$ in the text. For the spatial claim, specialise `far_locks` to both turn labels at every cell of a box. The [replay instructions](README.md) separate the proof checks from [finite route examples](peak.py).

**Independent verification.** Lean 4.34.1 replayed all 12 new modules. Nanoda checked 31,009 declarations in the full dependency closure of 116 new declarations with bodies. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. All three negative controls were rejected. [Verification record](verification/audit.json) · [Printed statements](verification/statements.txt)

## Sources and contributions

Part of Liam Welsh’s TurmiteLean research programme. Thanks again to rayhandestian for the mirror redraw and the questions in [*slow-ants*](https://github.com/rayhandestian/slow-ants). Claude Code and Google Gemini contributed independent research consultations and reviewed the manuscript and Lean sources. Codex developed the argument, formalisation, checks, illustration and text. Liam Welsh reviewed Draft 1 and approved the revised opening and publication on 1 January 2027. [Proofs and replay](README.md)
