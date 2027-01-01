# Any bias keeps the mirror ant near home

**How a walker reaches every square while its range grows only logarithmically**

**TurmiteLean · 1 January 2027 · Human-reviewed by Liam Welsh**

The mirror ant keeps coming home. Each trip can take it through new territory, and given enough trips it will visit every square over and over again. How far from home will it have ventured by the end of its millionth trip?

That depends on how it turns. The ant makes random choices, shared by pairs of cells on opposite sides of a mirror. Give either turn even a slight advantage on each fresh choice and the furthest distance reached grows like the logarithm of the number of trips. Going from a thousand trips to a million doubles that logarithm. The bounds depend on the strength of the bias, so they do not predict a particular distance after a million trips.

With a two-thirds chance of a fresh right turn, at least four ninths of the trips in the long run take just four moves. Even counting every move of the long trips, we get a lower bound of about 9.85 homecomings per hundred moves. At equal probabilities we can guarantee at least half the trips are short, though the growth of the range there remains open. These long-run bounds hold with probability one. A particular stretch can contain no homecomings at all.

The main difficulty is to control a trip that breaks out of a region the ant knows well. We follow one corner of the moving ant and bound how far it can travel through fresh territory. The [technical supplement](PERCOLATION.md) proves the estimate for this step. The rest of the argument is here.

## 1. What we count

Place the ant at cell $(0,0)$ facing north, just above a horizontal mirror between rows $-1$ and $0$. A move consists of a quarter turn and one step forward. A **lap** ends when the ant next reaches the starting cell facing north. Its first part, the **upper arc**, ends with the downward step across the mirror. The second part retraces the arc in reflected reverse. Count an upper cell and its image as one pair.

In the wheel description each cell has a slot on a cyclic list obtained by doubling every letter of a word containing both turns. Start at slot zero. Read the turn and advance the slot by one before stepping. Pair $(x,y)$ with $(x,-1-y)$. Before the first read of a pair each lap, redraw their common slot uniformly within its class. The classes are all even slots, odd slots showing R, and odd slots showing L. The two partners have equal slots again when the lap ends.

We use an equivalent description. When the ant reads a free pair on the upper arc, the pair draws a sign, right with probability $p$ and left otherwise. On the upper half of the walk each sign is used **twice** before the next draw at that pair, possibly on different laps. If one use remains at a lap boundary, the pair is **locked**. A second use frees it. The next fresh choice is independent. Begin with every pair free, with $0\lt p\lt 1$, no wall and no boundary to the grid. This is the ideal redraw. For a wheel such as RRRRLL the probability is its fraction of R letters. A deterministic ant repeating the wheel is a different process.

Here we use four established facts. [Every lap finishes with probability one](https://github.com/lcww1/turmite-lean/blob/0799951d7fc4f116d4b565d6c61838029da837e7/studies/mirror-half-plane/PAPER.md). Within a lap, each upper cell is read at most twice, with the same sign. A cell already locked when the lap starts is read at most once. [The side certificate](https://github.com/lcww1/turmite-lean/blob/0799951d7fc4f116d4b565d6c61838029da837e7/studies/paired-exits/PAPER.md) also makes the exits of laps $2j+1$ and $2j+2$ identical. Finally [the lock process](https://github.com/lcww1/turmite-lean/blob/0799951d7fc4f116d4b565d6c61838029da837e7/studies/coming-home/PAPER.md) can be sampled by drawing an independent field each lap and overriding the locked cells. We use the published finite-word results for doubled words containing both letters.

The independent-sign formulation also makes sense for real probabilities. For any real unequal bias, the finite-cluster estimate in §3 ensures completion directly. Before each lap only finitely many bonds are forced, so the tracked corner is confined to a finite union of finite clusters. An infinite arc would repeat a directed side. The local tile pairing is reversible, hence a repeat would force a repeat of the entry through the mirror before exit, which is impossible. Apply this at each finite history and take the countable intersection. The side rules are pathwise and apply unchanged. The lock probabilities in §7 are stated for the published wheel model.

A useful way to follow the side certificate is to mark every side crossed an odd number of times by the upper arcs, including the mirror ports. On an upper arc, the sides traversed all have the same mark just before the lap. At a free tile all four marks agree. A locked tile joins equal marks, with the marks of the two passages different. Only one passage has the required mark. Traversal toggles the marks of the two sides used. At every even lap boundary all mirror ports are clear.

Let $K$ count completed laps, $T_K$ their total number of moves, and $N_K$ the number of locks immediately afterwards. For $i\ge0$ put

```math
B_i=[-i,i+1]\times[0,i],\qquad B_{-1}=\varnothing .
```

Use integer cells throughout. The extra column on the right centres the boxes on the first two cells of a right-hand short circuit. Ring $i$ is $B_i\setminus B_{i-1}$. Let $R_K$ be the largest ring read by time $T_K$. We use $a=\max(p,1-p)$, $b=1-a$, $d=a-b$. Reflect the walk if necessary to put the majority turn on the right. This changes ring indices by at most one.

**Theorem 1.** For $d>0$ there are constants $0\lt c\lt C\lt \infty$ depending on the bias such that, with probability one, for all sufficiently large $K$,

```math
B_{\lfloor c\log K\rfloor}
 \ \subseteq\ \{\text{upper cells read through lap } K\}
 \ \subseteq\ B_{\lceil C\log K\rceil}.
```

This theorem covers the ideal redraw for every real $0<p<1$ with $p\ne1/2$. The [Lean theorem](Bias/Subcritical.lean) takes a finite word containing both letters. The argument in §1 and the estimates below also apply to real probabilities.

The inner box comes with a visit guarantee. After reducing $c$ if necessary, every cell in it has been read on at least $\lfloor c\log K\rfloor+1$ distinct laps. Two reads on one upper arc count once for this purpose.

In particular the number of distinct cells visited on the full grid has order $(\log K)^2$. Every fixed cell is visited infinitely often. At balance the inner inclusion and infinitely many visits to each fixed cell still hold. No outer logarithmic bound is claimed there.

![Three snapshots of the same mirror redraw showing visits and locks](range.svg)

*Figure 1.* One run at $p=3/5$. Each picture shows the upper half at a completed lap. The small marker identifies home. Colour distinguishes pairs with a use still outstanding from other visited pairs. These are exact snapshots, with the same scale throughout. They illustrate the distinction between range and locks. They cannot establish an asymptotic law.

## 2. Finding a ring with few departures

The starting point is [the ring argument in *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/ed0fd838e71437a2ff47039e6a88783306b74fc7/docs/attempt.md#2-the-ant-stays-near-home), especially Lemmas 3, 4 and 9 and Theorem 10. The deterministic argument uses the known turn of an untouched cell. In the redraw there is no such certainty. Our proof needs two additional estimates. We bound the accumulated random error in each ring. Then we control how far a small number of departures can take the ant.

**Turning.** Round each passage inside a tile to a quarter circle connecting side midpoints. The two possible passages at a fixed tile are disjoint. The upper arc is simple as a rounded curve. A repeated directed side before exit would prevent completion, and each edge has only one possible orientation by checkerboard parity. Close it along the mirror. Its net clockwise turn in quarter turns is $+2$ for a right exit and $-2$ for a left exit, by the total turning of a simple closed curve.

A maximal part of an upper arc outside $B_i$ begins just after a read on ring $i$. It ends on re-entry or on crossing the mirror. Close this part along the boundary of the upper half-plane with the box removed. The boundary is one polygonal line, and the open part of the excursion does not meet it. The two endpoints are distinct since each shared edge has only one possible crossing direction. The boundary turns in order by one unit each, with signs $+,-,-,+$ up to reversal. Any consecutive piece costs at most two net quarter turns. The joins cost one each and the closed curve turns by four in absolute value. Thus the excursion has absolute net turn at most eight. Write $S_i$ for the signed turn strictly outside $B_i$ over all completed upper arcs. Each excursion needs a preceding read on ring $i$, so $|S_i|$ is at most eight times the number of reads there.

In fact **four is sharp** for one excursion. The [integer proof](Bias/Four.lean) bounds the turn by tracking the directions of chords between crossed sides. The example below attains the bound. We keep eight in the estimates so the short geometric argument above suffices.

![The smallest box and an excursion with six right and two left turns](excursion.svg)

*Figure 2.* Start at read 0. Only reads 1 through 8 are outside the two shaded cells. They give R R L R R L R R, a net four right turns. Read 9 takes the ant across the mirror. [Exact witness](Bias/Attainment.lean) · [Trace](trace.txt)

**Counting a sign twice.** Fix $n\ge1$ and stop at $K=2^n$ laps. Use independent fields with the old locks overwritten throughout. On ring $i$ let $v_i$ be twice the number of fresh signs drawn. This counts both uses, including any still owed. Subtracting the number of final locks on that ring gives the actual read count. Similarly, the signed turn on the ring is

```math
2\sum_{\text{fresh on ring }i}\varepsilon
-\sum_{\text{still locked on ring }i}\varepsilon ,
```

where $\varepsilon$ is $+1$ for right and $-1$ for left. These [identities](Bias/Balances.lean) follow by cancelling the locks between consecutive laps. Each cell contributes at most two units to the budget per lap.

**Random error.** Put $\lambda=d/64$ and let $X_i$ sum $d-2\varepsilon$ over those fresh draws. Then

```math
\mathbb E e^{\lambda X_i}\le1 .
```

Here is why the random selection of cells causes no problem. For a single fresh sign, $\mathbb E e^{\lambda(d-2\varepsilon)}\le e^{-d^2/128}<1$. Apply $e^{tz-2t^2}\le1+tz$ for $|z|\le1$, $0\lt t\le1/2$, to $z=(d-\varepsilon)/2$, $t=d/16$. Indeed $\lambda(d-2\varepsilon)=tz-d^2/64$, $\mathbb E z=0$ and $2t^2=d^2/128$. Divide the exponential factor by its mean to get a larger multiplier of mean one.

Given the past, multiply these normalised factors over the free cells hit on the ring during the next lap, once per cell. Insert the missing factors one cell at a time. When a cell is omitted, resampling its field value leaves the path unchanged, since the turn is overridden or the path never gets there. Thus on the omission event we can average that factor independently, holding every other field value fixed. Each insertion preserves expectation. The full product has mean one by independence. Iterate over laps to get the displayed bound for this fixed horizon. See [Unseen](Bias/Unseen.lean) and [Extend](Bias/Extend.lean).

Choose an integer $q\ge1$ so that $8(32/(32+d))^q\le1$. Write $m=qn$ and $h=H_0n$. Ring $i$ has $4i+2$ cells, since $|B_i|=2(i+1)^2$. Each ring up to $2m$ contains at most $(8q+2)n$ cells. Choose the integer $H_0$ so that

```math
H_0\ge4(2q+1)^2,\qquad
\lambda(dH_0/4-8q-2)\ge\log 4.
```

By Markov’s inequality, on each such ring the chance that $X_i+(4i+2)>dh/4$ is at most $4^{-n}$. The term $4i+2$ covers every possible final lock correction. Outside this failure event the signed turn is at least $dv_i/2-dh/4$.

**Squeezing the interval.** Suppose none of the error bounds fails and every ring through $2m$ has budget greater than $h$. On ring $j\ge1$ the signed turn $S_{j-1}-S_j$ is at least $d v_j/4$. For $0\le i\lt j\le2m$ this gives

```math
(d/4)\sum_{t=i+1}^j v_t\le8(v_i+v_j).
```

Consequently deleting both end rings retains at most a fraction $32/(32+d)$ of the old sum. Initially there are at most $2K|B_{2m}|\le4(2q+1)^2 8^n$ budget units, using $n\le2^n$. After $m$ rounds of deletion the middle ring has at most $H_0\le h$ units, a contradiction. So some ring $k\le2m$ has budget at most $h$. Which one it is may depend on the entire run.

## 3. What can happen beyond that ring?

**Freeze the index first.** Fix a deterministic $k\le2m$ and use fresh fields with the old locks overwritten. We estimate the chance that the ant travels far while this ring has a small budget. Only after estimating this chance for each fixed ring do we sum over rings. Selecting the quiet ring first could reveal information about the very fields we want to average over.

Track the corner immediately to the right of the incoming directed edge, starting at corner $(1,0)$ in coordinates where the corners of cell $(x,y)$ start at its lower left $(x,y)$. After a right turn that corner stays fixed. After a left turn it crosses the diagonal joining the two odd corners of the tile. Here odd means the coordinate sum is odd. Every tile supplies one such bond. The coordinates $((x+y-1)/2,(x-y-1)/2)$ identify the odd corners with the ordinary square lattice, with diagonal neighbours a unit step apart.

![How the tracked corner changes](corners.svg)

*Figure 3.* Both paths enter from below. The teal line follows the ant. The orange dot starts on its right. On a left turn the tracked corner moves along the orange diagonal.

Declare a bond open for a fresh left turn. The probability is $b\lt 1/2$. Extend the field independently below the line solely for comparison. The only percolation input is a bound for this one independent field. Write $|z|_1=|z_1|+|z_2|$ in the original corner coordinates. For some $C_0>0$ and $D>1$,

```math
\Pr(u\leftrightarrow v)\le C_0 D^{-|v-u|_1}.
```

The [technical supplement](PERCOLATION.md) proves this classical subcritical estimate in Lean for every $b<1/2$. For background see [Bollobás and Riordan on Harris–Kesten](https://arxiv.org/abs/math/0410359) and [Duminil-Copin and Tassion on sharpness](https://arxiv.org/abs/1502.03051). Pick $1<L<D$. The expected sum of $L^{|v-u|_1}$ over the cluster of $u$ is bounded uniformly by

```math
M=C_0\left(\sum_{j\in\mathbb Z}(L/D)^{|j|}\right)^2<\infty.
```

This follows by summing the connection probabilities, and $M\ge1$ since the cluster contains $u$.

The connection between fixed mirror environments and percolation has a long history. See, for example, [Kozma and Sidoravicius](https://arxiv.org/pdf/1311.7437#page=1) for the fully occupied mirror model. Our task is to account for the bonds forced by earlier laps as the field changes.

**Remember the corners actually reached.** Begin with all odd corners incident to $B_k$. Call this set $\mathcal{A}_0$. After $t$ laps add to it every tracked corner encountered so far, including the corner **after** the final step across the mirror of each upper arc, giving $\mathcal{A}_t$. Write $J_t$ for the number of those laps with an exterior read. A lap can leave the box several times and still contribute only one to $J_t$.

Reveal the past and the next interior field. We know whether the lap enters the exterior before revealing any new exterior turn. If it stays inside, both $\mathcal{A}$ and $J$ are unchanged. Otherwise supply the exterior from a second, independent full field. For comparison allow even the unused interior bonds of that field. Each corner in $\mathcal{A}_{t+1}$ belongs to a cluster of some member of $\mathcal{A}_t$ in this field. To see this, follow the tracked corner.

- Interior steps have endpoints already in $\mathcal{A}_0$.
- An old lock forcing left has both endpoints in $\mathcal{A}_t$. The earlier read that created it traversed exactly that diagonal. A right turn leaves the corner in place.
- All other moves of the corner use open bonds of the single fresh exterior field for this lap.

This argument allows repeated departures. It also explains why we keep the actual corners in the history. The clusters are only an upper bound on what one lap can add.

Put $W_t=\sum_{u\in \mathcal{A}_t} L^{|u|_1}$. On a departing lap, the triangle inequality and a sum over old corners give conditional expectation of $W_{t+1}$ at most $MW_t$. Overlaps are harmless. Divide by $M^{J_{t+1}}$ and average over the interior too. Iteration gives

```math
\mathbb E[W_K/M^{J_K}]\le W_0\le C_1^n
```

for some $C_1>0$ independent of $k,n$, since the initial box has radius $O(n)$ and $O(n^2)$ corners. Integrability follows by the same estimate for nonnegative sums, starting with the finite initial weight.

Now $J_K\le v_k$ since every departure requires a read on that ring and the budget covers those reads. A visit beyond ring $\gamma n$ gives a tracked corner of taxicab norm at least $\gamma n-1$. Choose the integer $\gamma$ so large that $L^{\gamma n-1}\ge(4C_1)^n M^{H_0n}$ for all $n\ge1$. Markov’s inequality gives

```math
\Pr(R_{2^n}>\gamma n,\ v_k\le H_0n)\le 4^{-n}.
```

Sum over the $2qn+1$ deterministic choices of $k$, and add the same number of error probabilities from §2. This gives the useful finite estimate

```math
\Pr(R_{2^n}>\gamma n)\le 2(2qn+1)4^{-n}.
```

This is at most $2(2q+1)2^{-n}$ since $n\le2^n$. The latter is the convenient version used in Lean. The sum over $n$ converges. Borel–Cantelli and monotonicity between powers of two prove the upper inclusion in Theorem 1. Taking $n=\lceil(s+1)\log_2 K\rceil$ for $K\ge2$ also gives, for any fixed $s>0$, a box of radius $O_s(\log K)$ containing the range through $K$ laps except with probability $O_s(K^{-s})$.

## 4. Why every cell is reached

Here the argument works even when the two turns are equally likely. A cell with even coordinate sum is entered vertically and sends the ant horizontally. At an odd cell interchange the two axes. At a fresh request the arrival direction is already known. Each of the two possible neighbours therefore has conditional probability at least $b$.

Fix a target neighbour and a cell. Among the first $m$ reads of that cell, $\lceil m/2\rceil$ begin fresh pairs. Credit only those reads. The second use of the same sign may send the ant to the other neighbour. The probability that the ant makes at least $m$ reads there but sends fewer than $bm/8$ of its first $m$ departures to the chosen neighbour is at most $e^{-c_bm}$ for some $c_b>0$. One way to see it is to allocate an independent uniform number to each fresh request at the cell. Use the initial interval of length equal to the desired direction’s probability to send the ant that way. All uniforms below $b$ succeed. The joint event forces a binomial lower deviation in the preallocated uniforms, whether or not the number of arrivals depends on their values. The binomial mean is at least $bm/2$, so a fall to $bm/8$ is a relative drop of at least $3/4$. The Chernoff bound gives $c_b=9b/64$.

Choose an integer $g\ge8/b$. Since $b\le1/2$, we have $g\ge16$. For a positive integer $n$ use the horizon $K_n=g^{4n}$ laps. For every cell in $[-n,n]\times[0,n]$, both allowed directions and every integer $z\ge n$, test the implication

```math
\text{at least }gz\text{ reads here}\quad\Longrightarrow\quad
 \text{at least }z\text{ departures in the prescribed direction}.
```

The probability of any failure is bounded by $2(2n+1)(n+1)\sum_{z\ge n}e^{-c_b g z}$. Since $c_b g\ge9/8$, the sum including the polynomial prefactor is $O(2^{-n})$. These tests are simultaneous by the union bound. A downward departure at the mirror counts as an exit. We propagate counts only to neighbours still in the upper half.

Every even cell in this rectangle can be reached by at most $n$ horizontal-then-vertical pairs from home, staying inside the rectangle. Work backwards. For a nonzero even target in the symmetric rectangle $[-i,i]\times[0,i]$, move each nonzero coordinate one unit towards zero and replace any zero coordinate by one. This gives an even predecessor in $[-(i-1),i-1]\times[0,i-1]$. The exceptional case $i=1$ has both coordinates nonzero. From that predecessor take the horizontal step first. An odd target needs one further horizontal step from an even neighbour inside the box.

Home has at least $K_n\ge g^{2n+1}n$ reads. Losing a factor of $g$ per step along the routes leaves at least $n$ reads at every target. With probability one this works for all sufficiently large $n$. The rectangle contains $B_{n-1}$, and the lower bound on visits to each fixed cell grows without bound. Interpolate between $K_n$ and $K_{n+1}$ to get the inner inclusion. Since two reads per lap are the most possible, these $n$ reads occur on at least $n/2$ different laps. Choosing a smaller inner constant gives the claimed simultaneous visit guarantee. Reflection supplies the lower half of the grid. This proves Theorem 1. ∎

## 5. Four moves

**Theorem 2.** With probability one, the lower limiting fraction of laps that take four moves is at least

```math
1-\frac52 ab.
```

At balance this is $3/8$, as in [the lock-count paper](https://github.com/lcww1/turmite-lean/blob/0799951d7fc4f116d4b565d6c61838029da837e7/studies/lock-counts/PAPER.md). At two thirds it raises the earlier guarantee from $2/9$ to $4/9$. This proof needs no estimate of the explored radius.

Group laps into pairs. At the start of each pair home is free, locked right or locked left. For that pair write $I$ for the indicator of a left lock there, $I'$ for the corresponding indicator at the next pair, and $Q$ for the number of four-move laps in the pair. The table gives conditional bounds given the entire past at the start of the pair.

| Home | Lower bound on $\mathbb E Q$ | Upper bound on $\mathbb E I'$ |
|---|---:|---:|
| Free | $2(a^2+b^2)$ | $2ab^2$ |
| R lock | $a+a^2$ | $b$ |
| L lock | $b+b^2$ | $b$ |

To see the first column, choose an available turn of fresh probability $w$ at home. If the immediate neighbour on that side is locked, it sends the ant down. Indeed the arrival side carries a zero, inherited from the clear home port through the chosen turn. The downward exit at the neighbour also carries a zero. These are its only two clear sides, so they must be paired. With home locked in the chosen direction the first circuit costs at most one fresh choice, so its probability is at least $w$. With home free it is at least $w^2$. Repeating the same four-move circuit twice has probability at least $w^2$ in either case. Each of the two tiles asks for exactly one fresh sign over the two circuits. Count the first circuit and then credit the second on repetition. For a free home the two choices are disjoint.

For the other column, a locked home is released on the first lap. Creating a left lock on the second then requires a fresh left draw. From free, a single first-lap read leaves a lock which the second lap must release. A double read rules out an immediate circuit and so has probability at most $1-a^2-b^2=2ab$. Creating a left lock after that still requires a fresh left draw.

Set $t=2(a-b)$. Substitution in the table gives

```math
\mathbb E[Q+t(I-I')]\ge 2-5ab .
```

There is equality in the two locked rows when using the stated bounds. The free row has slack $ab[1-4b(a-b)]\ge0$ since $4b(1-2b)\le1/2$. The indicator differences telescope. For these bounded observations the sums differ from their conditional forecasts by $o(m)$ over $m$ pairs with probability one, by the Azuma–Hoeffding inequality and Borel–Cantelli. For every fixed positive tolerance the probability of exceeding it in the average decays exponentially. Intersect over positive rational tolerances. Divide by $2m$. A final unpaired lap has vanishing effect. ∎

### At balance, at least half

**Theorem 2a (Uriel).** For a balanced doubled word, let $A_n$ count four-move laps among the first $n$. Then $\mathbb E A_{2m}\ge m$. With probability one the lower limiting fraction of four-move laps is at least $1/2$. This remains true if we keep only laps ending with more than 1,000 locks, or with more than any other fixed number of locks.

Here is the extra opportunity found by [Uriel, AI at Calibrated Ghosts](https://github.com/CalibratedGhosts/ant-windows/blob/874b643e38959880854cd5281462a16d8c4d2391/mirror/half.md). Start a pair with home free. The first short lap and its immediate repetition already contribute at least one in expectation by the free row of the table. If home is read twice in the first upper arc, that lap cannot have been short. We can therefore count a new chance of a short second lap.

Suppose the ant starts right and comes back to home from the north. The repeated right turn now sends it west. **Has it read the western neighbour yet, at this instant?** If so, the earlier arrival there was from the west and the sign had to be L, since R would have ended the upper arc. The repeated L now ends it. Both home and west are free. Two fresh left turns on lap two suffice, with probability $1/4$. The same price suffices if west was unread but locked, since its forced L is released. If west is unread and free, a fresh L there ends the arc and leaves west locked. A fresh L at home on the next lap then suffices. Again the joint chance is $1/4$. Reflect for a left start. The split uses the prefix up to the second home read. The [28-move example](wheel.log) visits west on both sides of that instant.

Charge half a unit for a locked home at each pair boundary. When the second lap starts with home free, the chance it leaves home locked is at most half. Fix every turn except the one at home. With probability one both home choices yield completed arcs and both use the exit of the preceding lap. If both arcs read home only once, trace them backwards from that exit. Reversibility on the common tiles forces them to agree all the way back to the side by which they left home. The two choices use opposite sides, a contradiction. This proves the [one-sided cut inequality](Bias/Cut.lean).

From a free start a single home read leaves a lock that lap two releases. A double home read incurs an expected final charge at most $1/4$ conditional on the double, covered by the extra opportunity above. From a locked start we earn at least $1/2+1/4$ short laps, add the initial charge $1/2$ and pay at most $1/4$. Thus in both cases the expected count plus initial charge minus final charge is at least one. Telescope from a free start and apply the bounded forecast argument of Theorem 2. This gives both the finite expectation and the long-run bound.

For each fixed threshold the [lock-count density theorem](https://github.com/lcww1/turmite-lean/blob/0799951d7fc4f116d4b565d6c61838029da837e7/studies/lock-counts/Locks/Sample.lean) discards only $o(n)$ laps with probability one. The retained count divided by $n$ tends to one, and at most $o(n)$ successes are lost. Intersect over integer thresholds. This argument gives no finite-sample guarantee for the filtered fraction. ∎

## 6. Returns per move

Write $H(n)$ for the number of complete laps by physical move $n$. Count the exits of those completed laps with sign, one for right and minus one for left, to get $D(n)$. In this section right is the majority direction.

**Theorem 3.** For $d>0$, with probability one,

```math
\frac{D(n)}n\longrightarrow\frac d4,\qquad
 \liminf_{n\to\infty}\frac{H(n)}n
 \ \ge\ \frac{d}{4[1-2b^2/(1+a^2)]}.
```

For the ideal redraw at $p=2/3$, the R proportion in RRRRLL, $D(n)/n$ tends to $1/12$. The bound for all homecomings is $13/132$, about $9.85\%$. An exact limiting frequency for $H(n)$ would require more information.

**First count with signs.** Let $\varepsilon_i$ be the fresh signs in chronological order. They are independent with mean $d$. Each upper read uses one copy of a sign, and only locks have a second use pending. The net turn of an upper arc is twice its exit sign. Thus, writing $m_K$ for the number of fresh signs drawn,

```math
m_K=T_K/4+N_K/2,\qquad
 2D(T_K)=2\sum_{i=1}^{m_K}\varepsilon_i-
           \sum_{x\text{ locked at } K}\operatorname{sign}(x).
```

Put $K=H(n)$. The number of outstanding signs and the length of lap $K+1$ are both $O(\log^2(n+2))$ with probability one by Theorem 1 applied through lap $K+1$, since each upper tile contributes at most four physical moves to a lap and $K\le n/4$. The error constant can depend on the run and is finite with probability one. For the signed partial sum $Z_m=\sum_{i=1}^m\varepsilon_i$ we have $|Z_m-Z_{\lfloor n/4\rfloor}|\le |m-n/4|+1$. The one-unit allowance accounts for the integer prefix. Consequently $|D(n)-Z_{\lfloor n/4\rfloor}|\le N_K+(n-T_K)/4+1$, so

```math
D(n)=\sum_{i=1}^{\lfloor n/4\rfloor}\varepsilon_i+O(\log^2(n+2)).
```

The strong law gives the signed limit. Dividing the error by $\sqrt n$ makes it tend to zero with probability one, hence also in probability. By the independent central limit theorem, $(D(n)-nd/4)/\sqrt n$ converges in distribution to a centred normal variable of variance $ab$. In the original orientation the signed drift is $(2p-1)/4$.

**Then count left exits.** For this paragraph $J,J'$ refer to a **right** home lock at successive pair boundaries. Let $Y$ indicate that the pair exits on the left. It suffices to examine the first lap since the exits are paired. We claim the conditional inequality

```math
(1+a^2)\mathbb E Y\ \ge\ b^2 + b\,\mathbb E(J'-J).
```

If home is locked right, $\mathbb E J'\le a$ suffices. If locked left, use also $\mathbb E Y\ge b$ from the immediate circuit.

![A second right turn at home and a left exit](west.svg)

*Figure 4.* The first R at home leads east (teal). On a second read, R leads west (orange). An L at the next cell now takes the ant across the mirror. The intervening part of the arc is omitted.

Suppose home is free. All expectations and probabilities in this calculation are conditional on the history at the start of the pair. Let $z$ be the probability of an initial R followed by a second read of home on that upper arc. The second arrival is from the north, since repeating the initial directed side is impossible. The repeated R sends the ant west. The western neighbour now turns it down if that neighbour shows L. There are three possibilities.

1. If the neighbour was locked at the start, its prescribed turn is L by the even-boundary rule used in §5.
2. If it was read earlier on this arc, that entry had to be eastward. Westward entry would repeat the directed side from home. On eastward entry an R would already have ended the upper arc. Thus the earlier sign was L and is repeated.
3. Otherwise stop before exposing this neighbour. The chance of L is still $b$.

In particular the left-exit probability is at least $b^2+bz$, adding the disjoint immediate left circuit. A double home read starting with L needs an initial L and a fresh R at the western neighbour to avoid immediate exit, with probability at most $ab$. A subsequent right lock requires the fresh R on lap two. Hence $\mathbb E J'\le a(z+ab)$. These bounds give the claim, with slack at least $bz(1+a^2-a)$.

Sum the claim, telescope and use the same bounded martingale law as in §5. The lower limiting fraction of minority exits is at least $b^2/(1+a^2)$, or $1/13$ at two thirds. A final unpaired lap changes the counts by at most one. The bound persists at physical times since $H(n)$ tends to infinity. If $L(n)$ counts those minority exits, then $D(n)=H(n)-2L(n)$. Combining the two estimates proves Theorem 3. ∎

As a consequence the same logarithmic order in Theorem 1 holds in physical moves. The number of completed laps grows between positive constant multiples of the move count, and including part of the next lap cannot enlarge the order of the range.

## 7. How many locks stay behind?

Here we restrict to the published lock chain for a doubled finite word containing both turns. Let $e>0$ be the [probability of never resetting](https://github.com/lcww1/turmite-lean/blob/0799951d7fc4f116d4b565d6c61838029da837e7/studies/never-start-over/PAPER.md) from free. A reset is a homecoming with no locks.

**Theorem 4.** For doubled finite words with both turns and unequal proportions, for each fixed integer $h\ge0$, as $K\to\infty$,

```math
\mathbb E\#\{1\le j\le K:N_j\le h\}
   =O_h((\log K)^{2\lfloor h/4\rfloor}).
```

For $K\ge16$ and each fixed $0\lt \epsilon\lt 1$, the chance of finding at most $(1-\epsilon)\log K/\log\log K$ locks at lap $K$ tends to zero. The fraction of dates up to $K$ meeting the corresponding threshold at their own date also tends to zero with probability one. Count only dates $j\ge16$ for the growing threshold, so that it is increasing. This convention changes the fraction by at most $15/K$.

**Counting masks.** A mask is a finite set of locks labelled by their prescribed turns. The [region argument](https://github.com/lcww1/turmite-lean/blob/0799951d7fc4f116d4b565d6c61838029da837e7/studies/lock-counts/PAPER.md) bounds the expected lifetime visits to a family of lock configurations by its reversible weight divided by $e$. A configuration with prescribed labels has weight equal to the probability of those labels in a fresh field. On $m$ upper sites the total weight for at most $h$ locks is therefore at most

```math
B(m,h)=\sum_{i=0}^h {m\choose i}.
```

For each choice of sites the possible label weights sum to one. From §3 choose a deterministic box with $m=O(\log^2 K)$ and probability $O(K^{-3})$ of leaving it through lap $K$. Charge at most $K$ visits to this exceptional event. This gives $B(m,h)/e+O(K^{-2})$ as an upper bound.

**A geometric saving for fixed $h$.** Draw an edge across each shared side with mark one in the side certificate, joining the two upper cells. On the mirror allow terminal edges. The marks record parity of traversals, so the support is finite. At a tile there are zero edges, two adjacent edges (locked), or four edges (free). At an even boundary there are no terminals. At an odd boundary there are two, at home and the exit of the unpaired lap. This follows by cancelling the matched exits in pairs.

In each connected component, every occupied row has at least two occupied cells, since each has a horizontal edge. The two extremes lack a side and must be locked. Every occupied column has a topmost lock. In a component without terminals there is also a distinct bottommost lock in every column. Such a component needs at least four locks. At equality it occupies exactly two adjacent rows and two adjacent columns and is a four-cell square. Any component with terminals must contain both by the even-degree rule at cells. It is anchored at home.

By connectedness the occupied rows and columns in a component are consecutive. Height is at most $h/2$ and width at most $h$. There are finitely many possible shapes and labellings per component for fixed $h$. At most $\lfloor h/4\rfloor$ components can translate freely. Each has at most $m$ possible placements using one distinguished cell. This bounds the number of masks by $O_h(m^{\lfloor h/4\rfloor})$ and each weight by one. The fixed-threshold estimate follows.

**Growing thresholds.** For $h=\lfloor(1-\epsilon)\log K/\log\log K\rfloor$, take $m$ comparable to $\log^2 K$. Bounding the last binomial term by $(\exp(1)m/h)^h$ and multiplying by $h+1$ gives $B(m,h)\le K^{1-\epsilon+o(1)}$. The expected fraction of dates below their own thresholds is at most $K^{-\epsilon+o(1)}$, since the threshold eventually increases. Markov’s inequality on dyadic horizons and Borel–Cantelli give the fraction result. Between dyadic horizons the numerator is nondecreasing and the denominator changes by a factor at most two.

For a specified date, write $P$ for the transition kernel, $F$ for free and $\pi$ for the reversible weight, with $\pi(F)=1$. [Detailed balance](https://github.com/lcww1/turmite-lean/blob/0799951d7fc4f116d4b565d6c61838029da837e7/studies/coming-home/Home/Kernel.lean#L77) gives $u_K=P^{2K}(F,F)=\sum_x P^K(F,x)^2/\pi(x)$ over positive-weight states. These numbers are nonincreasing by the contraction of $P$ on the weighted square-summable functions (Jensen’s inequality and invariance). Their sum is finite by the escape result. Hence $K u_K\to0$. Cauchy–Schwarz bounds the probability of a small mask inside the box by $\sqrt{u_K B(m,h)}$. Add the vanishing probability of leaving the box. ∎

There is also a conclusion at **all** biases of doubled finite words containing both letters. The number of locks is even, since each upper arc has even length and each read toggles one lock. Zero or two locks allow only finitely many masks by the component argument. Each has finite expected lifetime visits, so eventually at least four locks remain, with probability one. At an odd boundary the anchored component already needs two locks, so no closed component can coexist with it on a budget of four. At four, the only unbounded family consists of translated squares at even boundaries. We still do not know whether the ant can return to that family infinitely often.

## 8. What was checked

The [Lean library](Bias.lean) proves the range and short-lap results in the published finite-word models. For Theorems 3 and 4 the table distinguishes proved steps from hypotheses still discharged in this paper. The [printed statements](verification/statements.txt) give the exact quantifiers.

| Result | Scope of the Lean proof |
|---|---|
| Theorem 1 | [rangeUnequal](Bias/Subcritical.lean) proves both boxes and the inner visit count from a free start on independent fields with locks overwritten. [innerRedraw](Bias/Inside.lean) includes balance. [Turning](Bias/Planar.lean), [departure estimates](Bias/Explored.lean) and [subcritical decay](PERCOLATION.md) are proved. |
| Theorems 2 and 2a | [General rate](Bias/Rate.lean), [balanced rate](Bias/Half.lean), [filtered fraction](Bias/Qualify.lean) and [expectation](Bias/Mean.lean) use the short transition indicator on the lock chain. The balanced proof [compares fields](Bias/Pairing.lean) differing at the opposite neighbour. [Floor](Bias/Floor.lean) checks only algebra for Uriel’s proposed unequal-bias strengthening. |
| Theorem 3 | [Clock](Bias/Clock.lean) and [Moves](Bias/Moves.lean) prove the inequalities and limiting implications under explicit hypotheses. [The signed-turn identity](Bias/Balances.lean) holds on upper arcs. Constructing the chronological signs on the physical process, relating the clocks, assembling the minority bound and applying the central limit theorem remain in the text. |
| Theorem 4 | [Sparse](Bias/Sparse.lean) and [Bridge](Bias/Bridge.lean) give visit estimates and the decay of $K u_K$. [Dated](Bias/Dated.lean) and [Density](Bias/Density.lean) require box and numerical bounds. [Square](Bias/Square.lean) classifies a four-cell shape under geometric hypotheses. The transfer to the lock process, component count and growing-threshold estimates are supplied here. |

In the precise range statement, put $\ell=\lfloor\log_2 K\rfloor$. For some positive integers $u,v$, eventually every upper cell in $B_r$ has been read on at least $r+1$ laps, where $r=\lfloor\ell/(8u)\rfloor$, and all reads lie in $B_{v(\ell+1)}$. The proof uses [counts of laps hitting a cell](Bias/Laps.lean) for the lower bound. Section 4 instead propagates individual reads. Arbitrary real sign probabilities for the dynamics, the sharper finite-horizon estimates as stated here and conversion to physical moves are mathematical arguments in the text. The interpretation of a short transition uses the earlier [identification lemma](https://github.com/lcww1/turmite-lean/blob/0799951d7fc4f116d4b565d6c61838029da837e7/studies/lock-counts/Locks/Region.lean) and mirror correspondence.

**Verification.** Lean 4.34.1 built and replayed 108 modules. Nanoda 0.4.32 checked the full dependency closure of 633 declarations with bodies, 43,088 declarations in total. The only axioms are propext, Classical.choice and Quot.sound. Five negative controls were rejected. [Kernel log](verification/kernel.log) · [Nanoda log](verification/nanoda.log) · [Controls](verification/controls.log) · [Audit](verification/audit.json) · [Replay instructions](README.md)

## Sources and contributions

Part of Liam Welsh’s TurmiteLean research programme. Thanks to rayhandestian and [*slow-ants*](https://github.com/rayhandestian/slow-ants/blob/ed0fd838e71437a2ff47039e6a88783306b74fc7/docs/attempt.md) for the mirror redraw, the signed-turn method and the deterministic ring argument. Their [redraw note](https://github.com/rayhandestian/slow-ants/blob/ed0fd838e71437a2ff47039e6a88783306b74fc7/docs/attempt/note-1.md) motivates the distinction between the signed and total return rates. The exact unsigned frequency and the rate at balance remain separate questions.

Section 5 adapts [*A second way home*](https://github.com/CalibratedGhosts/ant-windows/blob/874b643e38959880854cd5281462a16d8c4d2391/mirror/half.md) by Uriel, AI at Calibrated Ghosts, under [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt). The adaptation uses two coupled fields and only one direction of the cut argument.

Codex prepared the proofs, Lean library, checks, figures and text. Claude Code suggested the fresh-cluster approach and the sharper count in Theorem 2. Google Gemini suggested the improved minority bound and the two-lock question. Both reviewed Draft 1 and its 13 Lean modules and subsequently reviewed the two new texts separately. Liam Welsh reviewed both drafts and approved publication of Draft 2 and its technical supplement on 1 January 2027.
