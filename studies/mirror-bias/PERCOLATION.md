# Why every bias is enough

**Technical supplement to [Any bias keeps the mirror ant near home](PAPER.md) · 1 January 2027 · Human-reviewed by Liam Welsh**

The mirror ant can walk a long way by following a chain of minority turns. How unlikely is a long connection if each tile independently has the minority sign with probability 49%? This supplement proves the exponential bound used in §3 of the paper. The proof concerns a single random field. The paper explains how to use it when old locks force some turns.

**Theorem S.** Fix either diagonal system described below. In this supplement $p$ denotes the probability of its selected sign. For every $0\le p<1/2$ there are constants $C>0$ and $D>1$ such that, for all corners $x,y$,

```math
\Pr_p(x\leftrightarrow y)\le C D^{-|y-x|_1},
\qquad |z|_1=|z_1|+|z_2|.
```

Here connection means a finite path of open bonds, allowing a path of length zero. For the application take $p=b$, the minority probability of the main paper. [subcriticalDecay](Bias/Subcritical.lean) allows any probability law on the two signs, independently repeated across tiles.

The estimate is classical. The proof below uses finite boxes until its final passage to the full lattice. The key count is the number of clusters touching the rim. If long connections stayed sufficiently likely below one half, a change of parameter would have to merge more such clusters than the rim could hold.

## 1. The finite criterion

Each square tile supplies a possible diagonal bond between two corners. For the right sign its endpoints have even coordinate sum. For the left sign they have odd sum. A bond is open if the tile shows the chosen sign. The two diagonal systems are dual to each other. At each tile exactly one of the two crossing bonds is open.

For a finite set *S* of corners containing a starting corner *x*, explore the open cluster of *x* using only bonds wholly inside *S*. Count every bond from that cluster to a corner outside *S*, even if the bond is closed. Call the expected count $\psi_p(S,x)$. Equivalently,

```math
\psi_p(S,x)=\sum_{\substack{u\in S,\ v\notin S\\ u\sim v}}
 \Pr_p(x\leftrightarrow u\text{ inside } S).
```

Here $u\sim v$ means diagonal neighbours on the selected lattice. A valid root has its parity. Extra vertices of the other parity are harmless.

> **Finite criterion.** If ψ is less than one for just one such set and valid starting corner, the probability that two corners connect by open bonds decreases exponentially with their distance.

Why can we use one set repeatedly? A path to a distant destination can leave the explored cluster more than once. Take its **last exit from the cluster**. The following corner has to lie outside *S*. Otherwise the open exit bond would have added it to the cluster. The rest of the path avoids every bond touching the cluster. Those bonds are the only ones needed to determine the cluster inside *S*.

[Lean factors the probabilities](Bias/Reached.lean) separately for each possible cluster. It then [adds over potential exits](Bias/Contract.lean), allowing overlaps. Ignoring whether the exit bond itself is open makes the upper bound weaker but simplifies both directions of the proof.

[Translation](Bias/MoveNet.lean) puts the same test at any valid root, using an even translation within one system and an odd translation to pass to the other at the same parameter. Choose an integer $N$ strictly larger than all root distances in $S$ and at least as large as the distance to every outside neighbour. Let $f(j)$ be the supremum connection probability over pairs at distance at least $jN$, allowing arbitrary finite sets of available bonds. For $j\ge1$ a root of the wrong parity contributes zero. For a valid root the destination is outside its translated test set. Given the explored cluster, the suffix after the last exit uses a restricted bond set independent of that exploration and crosses distance at least $(j-1)N$. Even when some internal bonds are unavailable, the expected exit count is at most $\psi_p(S,x)$ by monotonicity. Hence

```math
f(j)\le \psi_p(S,x) f(j-1),\qquad f(0)\le1.
```

Take $\rho$ strictly between $\psi_p(S,x)$ and one. With $D=\rho^{-1/N}$ and $C=\rho^{-1}$ the [contraction](Bias/Criterion.lean) gives Theorem S for every finite bond set by rounding distance down to a multiple of $N$. [Continuity from below](Bias/CylNet.lean) applies because every connecting path uses finitely many bonds. This proves the criterion.

## 2. If every test fails to contract

Assume $0\le p<1/2$ and $\psi_p(S,x)\ge1$ for every finite set and valid root on both lattices. A test on one lattice translates to the other. The following argument will lead to a contradiction.

Let $U$ be any finite vertex set containing a valid root $x$. Write $\theta_U(t)$ for the chance of reaching its exterior at opening probability $t$, testing all bonds incident to $U$. For a function $F$ of a finite bond set $E$, write $\Delta_e F$ for its value with bond $e$ forced open minus its value with that bond forced closed. [Differentiating one factor at a time](Bias/Russo.lean) gives

```math
\frac{d}{dt}\mathbb E_t F=\sum_{e\in E}\mathbb E_t\Delta_e F .
```

For the indicator of escape, each term counts the probability that changing that bond changes the answer. On failure, let $S$ consist of all vertices in $U$ unable to escape. The event that this set equals a specified $S$ is determined off its internal bonds. Every crossing bond must be closed and every vertex of $U\setminus S$ must escape without entering $S$. Conversely these conditions suffice. Conditional on this event the internal bonds remain independent with parameter $t$.

Whenever $x\in S$, opening any bond from its internal cluster to the complement of $S$ makes it escape. Thus the conditional expected sum of effects is at least $\psi_t(S,x)\ge\psi_p(S,x)\ge1$ for $t\ge p$. The first inequality between the two tests follows by monotonicity. Sum over the possible failure sets to get [the derivative bound](Bias/Sharp.lean)

```math
\theta_U'(t)\ge1-\theta_U(t).
```

Fix $p<q<1/2$. If $\theta_U(q)<1/2$, the derivative is at least $1/2$ throughout $[p,q]$. Otherwise the bound below is immediate. In both cases $\theta_U(q)\ge(q-p)/2$ uniformly in $U$.

**From one corner to many.** Starting from some corner of a sufficiently large fixed box, the chance of reaching outside any larger box can now be made arbitrarily close to one. Here “some corner” means that at least one of the starting corners succeeds.

More precisely, given any $\eta>0$ there is one finite starting box whose failure probability is at most $\eta$ for every finite test region at $q$, and therefore at all higher opening probabilities. Start with one valid root and the upper bound $r=1-(q-p)/2$ on its failure probability. Given a finite set of starting vertices with uniform bound $0<r<1$, take $\epsilon=r(1-r)/4$. Choose a finite region where failure is within $\epsilon$ of the actual supremum over regions. Use two [widely separated copies](Bias/Trap.lean) of that test. Translate by parity-preserving vectors far enough apart that even the incident bond sets are disjoint.

Their local failures are independent. Enlarge any target region to contain both tests. In this common larger region each copy can contribute at most $\epsilon$ extra failure probability. The union of the two starting sets therefore has failure probability at most $r^2+2\epsilon=(r+r^2)/2$. [Iterating](Bias/Amplify.lean) drives the upper bound to zero. Enclose the resulting finite starting set in a square. A test region need not contain the starting set, since any start already outside counts as success. Enlarging the test region can only increase failure.

## 3. Four paths from one square

Let $V_m=[-m,m]^2\cap\mathbb Z^2$ and let $E_m$ be its $(2m)^2$ unit tiles. Use the even corners as primary, the odd as dual. Take $m\ge2$ and an outer radius $n\ge m$. The test of escape from $V_n$ includes the tiles in $E_{n+1}$ so it sees the first step outside.

For every *t* between *q* and 1/2, the primary bonds have probability *t* and the dual bonds have probability 1 − *t*. Both probabilities are at least *q*. Choose a common inner square large enough that for each colour separately the probability of failure is less than $(1/8)^4$.

Take a path up to its first exit from the outer square. Its last vertex in the inner square lies on at least one of four sides. The remaining path uses no tile of the inner square. Call the existence of such an outward path from a given side a side event, allowing any path avoiding the inner tiles. By [rotation](Bias/Swivel.lean) the four side events have equal probabilities. The four failure events for one colour are decreasing in that colour’s bonds. By [Harris positive association](Bias/ProductLaws.lean), if a side fails with probability $r$, then $r^4$ is at most the chance that all sides fail, hence at most $(1/8)^4$. Thus $r\le1/8$. A union bound now gives probability at least 1/2 for the [four required paths](Bias/Alternation.lean) together. We ask for primary paths from the left and right sides and dual paths from the bottom and top. All four extend to the exterior of the larger square. No independence between colours is needed.

![Closed inner square with two separate primary arms](closed.svg)

![Open inner square joining both primary arms](open.svg)

*The green paths run towards the left and right, and the violet paths towards the top and bottom. Only the inner square changes. The dashed path shows the connection created inside it. In this example opening the inner square reduces the number of primary clusters meeting the outer rim from 38 to 37. The [example program](example.py) checks the paths and counts all components, including isolated rim vertices.*

## 4. Why two clusters must merge

With the inner primary bonds closed, suppose the two primary starting corners $x$ on the left and $y$ on the right were connected within $E_n$. Take such an oriented path from $x$ to $y$. At a dual vertex $z$, let $F(z)$ count signed crossings of the horizontal ray to its right. Count a rising step positively and a falling step negatively, using the lower endpoint’s row and requiring that endpoint to be strictly to the right of $z$.

Write $H_j(z)=1$ if $z_2<j$ and zero otherwise. Across an upward dual step from $u$ to $w$ whose tile is unused by the primary path, the [local crossing rule](Bias/Rays.lean) gives

```math
F(w)-F(u)=I(w,x)-I(w,y),\quad
I(w,x)=\mathbf{1}_{\{x_2=w_2,\ x_1>w_1\}} .
```

Indeed a primary step contributes the difference of these endpoint indicators for that step. On summing, internal endpoints cancel, even with repeated vertices. Reversing the dual step reverses the difference. Outside $V_n$ the count is zero except for $z_1<-n$, where it is $H_{y_2}-H_{x_2}$.

Compare $F$ to the following [reference function](Bias/Flux.lean).

| Position of the corner | $G(z)$ |
|---|---|
| $z_1\le -m$ | $H_{y_2}(z)-H_{x_2}(z)$ |
| $-m<z_1<m$ | $H_{y_2}(z)-H_0(z)$ |
| $z_1\ge m$ | $0$ |

It agrees with $F$ outside $V_n$. We check the [difference rule](Bias/Flux.lean) for $G$ on any upward dual step outside $E_m$. Within one strip, substitute $H_j(w)-H_j(u)=-\mathbf{1}_{w_2=j}$. In the left strip the strict comparison in $I(w,x)$ needs care at $w_1=-m$. There $w_2\ne x_2$ by opposite parity. In the middle strip the step is above or below the box, so $H_0$ cannot change. In the right strip both indicators vanish.

Now consider an upward step that changes strips. Its tile is above or below the square. At the endpoint on $z_1=\pm m$ the middle formula agrees with the side formula. Indeed this endpoint is strictly above or below the square, since the four corner vertices are even and a dual endpoint is odd. Use the middle formula at both endpoints. Its change is $-\mathbf{1}_{w_2=y_2}$, since this step cannot cross height zero. Here $I(w,x)=0$. If $w_2=y_2$, then $w_1<m$ since the alternative $w=y$ violates parity. So the change is exactly $I(w,x)-I(w,y)$. Thus $F=G$ at the bottom and top starting vertices of the dual arms, by following those arms back from the exterior. They use no primary path tile.

The same corner parity puts both dual starts strictly between the vertical sides. Since $m\ge2$, we can link them by an auxiliary [dual zigzag](Bias/Zigzag.lean) within $|z_1|\le m-1$, $|z_2|\le m$. Such a path exists by moving two units along a row with a pair of diagonal steps and moving between adjacent rows by a diagonal step. These tiles are inside $E_m$, hence unused by the primary path. Along this zigzag the difference rule makes $F-H_{y_2}$ constant. At the two ends it equals $-H_0$, which is $-1$ below and zero above. This contradiction is the [separation lemma](Bias/Separate.lean).

Opening all inner primary bonds connects the two starts, since the even corners in the square are connected by diagonal steps. To turn separation into a count we must still ensure that the forbidden connection covers the entire box in which clusters are counted.

## 5. Area grows faster than perimeter

Fix a global radius $n=m+2k$. Count primary components using $E_{n+1}$ that touch $V_{n+1}\setminus V_n$, including isolated rim vertices. Call this count $N$. It is bounded by $8(n+1)$. In Lean the opposite-parity singletons can be included as well, since they contribute a fixed constant. Opening a bond cannot increase $N$.

Place the inner square at each centre $(2i,2j)$ with $|i|,|j|\le k$. Each translation preserves parity and the block fits in $V_n$. For each placement use §3 with a **local** outer square of radius $n+2k+1$ centred there. This contains all of $V_{n+1}$, including its rim, and all tiles of $E_{n+1}$. Its arms reach the global rim and §4 rules out a connection anywhere in the global counting box with the inner tiles closed. The global field is the restriction of this larger independent field. Hence with probability at least $1/2$ changing the inner block from all closed to all open [merges at least two rim components](Bias/BlockMerge.lean). The larger test square costs nothing in this estimate.

Let $T$ be that block of $M=(2m)^2$ tiles and set $Y=-N$. Conditional on all outside tiles, open the block one tile at a time. The nonnegative differences telescope to the total gain. Each intermediate assignment of the other $M-1$ block tiles has probability at least $q^{M-1}\ge q^M$, since $t$ and $1-t$ are both at least $q$. Averaging gives the [block inequality](Bias/BlockInfluence.lean)

```math
\sum_{e\in T}\mathbb E_t\Delta_e Y
\ge q^M \mathbb E_t(Y_{\rm open}-Y_{\rm closed})\ge q^M/2.
```

There are $(2k+1)^2$ placements. Each tile can be in at most $M$ translated blocks, one per possible offset. [Adding the inequalities](Bias/Placements.lean) and using the derivative formula yields

```math
(2k+1)^2 q^M/2\le M\frac{d}{dt}\mathbb E_t Y .
```

Consequently the derivative of the expectation of −*N* has a lower bound proportional to area **throughout an interval of fixed positive length**. But the whole possible change in this expectation is at most the [number of rim vertices](Bias/Components.lean), which grows only like perimeter. For a large enough box these conclusions contradict the [mean value theorem](Bias/Perimeter.lean).

That contradiction proves the existence of a finite set with ψ < 1 for every 0 ≤ *p* < 1/2. It makes no assertion at equality. In particular we have proved the needed subcritical estimate without using an infinite-cluster uniqueness theorem.

## 6. Back to the ant

The [static estimate](Bias/Subcritical.lean) gives constants *C* > 0 and *D* > 1 such that the probability of an open connection from *x* to *y* is bounded by *C* / *D*<sup>distance</sup>. Distance here is |*y*₁ − *x*₁| + |*y*₂ − *x*₂| in the original corner coordinates. The constants are uniform over all corners.

The [exterior proof](Bias/Explored.lean) follows the corner that moves on minority turns. Both ends of every diagonal forced by an old minority lock are already recorded. On each new lap the interior field decides whether the ant leaves the box. A fresh exterior field then bounds how far its record of corners can grow. The [weighted estimate](Bias/Decay.lean) retains the weight of the starting corner on the right-hand side. This matters because the weights increase with distance from home. The [turning bound](Bias/Planar.lean) and the error estimate of §2 of the paper supply a lightly visited ring. Together these give the outer box.

**Exact scope.** The ant starts without locks. Its word contains both turns, with unequal frequencies. A new independent field is drawn each lap and old locks overwrite the corresponding tiles. Write $\ell=\lfloor\log_2 K\rfloor$ for $K$ completed laps. There are positive integers $u,v$ such that, with probability one, for all sufficiently large $K$ the following hold simultaneously.

- Put $r=\lfloor\ell/(8u)\rfloor$. Each upper cell of $[-r,r+1]\times[0,r]$ has been read on at least $r+1$ distinct laps.
- Every upper cell read through lap $K$ lies in $[-R,R+1]\times[0,R]$ with $R=v(\ell+1)$.

The constants depend on the word. The first date from which both bounds hold can depend on the run. The [inner count](Bias/Inside.lean) comes from the separate propagation argument of §4 of the paper, which also works at balance. The [count](Bias/Laps.lean) increases only once for a cell read twice during the same lap. The theorem does not measure physical moves or describe a fixed, unchanging field. The arbitrary-law generality belongs to the static estimate. The dynamical statement here is for word frequencies.

## Verification and sources

The percolation proof and its application occupy 27 of the 108 modules in the [combined library](Bias.lean). Lean 4.34.1 [replayed all 108 modules](verification/kernel.log). [Nanoda](verification/nanoda.log) checked the full dependency closure of 43,088 declarations for 633 requested declarations with bodies. The [audit](verification/audit.json) checks that the general theorem uses the new percolation argument and has no reliance on the earlier sufficient condition $25b^3<1$ from counting paths. Its only axioms are propext, Classical.choice and Quot.sound. See the [printed statements](verification/statements.txt), [negative controls](verification/controls.log) and [replay guide](README.md).

The subcritical result is classical. For the critical point of the square lattice see [Bollobás and Riordan on Harris–Kesten](https://arxiv.org/abs/math/0410359). For sharpness, including the work of Menshikov and Aizenman–Barsky, see [Duminil-Copin and Tassion](https://arxiv.org/abs/1502.03051). We adapted their finite-set method and the Margulis–Russo differentiation formula. Our ψ omits the opening probability factor in their boundary functional. The alternating paths follow [Zhang’s argument as discussed by Bollobás and Riordan](https://arxiv.org/abs/math/0606149). The comparison of area with perimeter is related to [Burton and Keane’s uniqueness proof](https://sites.math.northwestern.edu/~auffing/papers/BurtonKeane.pdf). We count finite boundary clusters over a parameter interval. We make no priority claim.

This supplement belongs to Liam Welsh’s [TurmiteLean research](https://github.com/lcww1/turmite-lean/tree/0799951d7fc4f116d4b565d6c61838029da837e7). Thanks to rayhandestian for [slow-ants and its ring argument](https://github.com/rayhandestian/slow-ants/blob/ed0fd838e71437a2ff47039e6a88783306b74fc7/docs/attempt.md#2-the-ant-stays-near-home). Codex developed the Lean proofs and prepared this supplement. Claude Code and Google Gemini advised on the proof and later reviewed this supplement separately. Both reviews prompted a more explicit parity check in §4. Liam Welsh reviewed and approved this supplement and the accompanying paper on 1 January 2027.
