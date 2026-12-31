# Coming home and starting over

**When does the mirror ant forget its locks?**

**TurmiteLean · 31 December 2026 · Human review by Liam Welsh**

The mirror ant (a grid walker that redraws the colours of mirrored cells together) can come home in four moves. In four more it can leave every tile free to turn either way again. The chance of starting over within two laps is at least one half. Yet the expected number of laps to this first reset is infinite, however strongly the turns are biased, provided both turns are possible. Along almost every run the fraction of lap boundaries at which the board is entirely free tends to zero.

A reset restores the starting law for all future poses even if the colour indices have changed. We prove the result for the ideal mirror redraw. Whether a first reset eventually occurs with probability one remains open.

## 1. The two returns

Take a finite word containing L and R and duplicate each letter. The resulting wheel has slots numbered from zero. Read a quarter turn from the current slot, increment the slot cyclically and move forward by one cell. Start on the unbounded square grid at the origin facing north. A lap ends on the first strictly later visit to this pose, called home.

The mirror lies between rows $0$ and $-1$. Pair $(x,y)$ with $(x,-1-y)$. At the first read of either member in a lap, choose a slot uniformly within its current class and assign it to both members before taking the step. Draw independently on different requests. There is just one draw per pair per lap. The even slots form the free class. The odd slots are locked R or locked L according to their turn. Begin with the whole board in one even slot. On a free draw the probability $p$ of R is the fraction of R in the original undoubled word.

At lap boundary $r$, let $X_r$ record the locked mirror pairs and their turns. We use the upper cell to name a pair. Write $F$ for the empty set, so $X_0=F$. Put

```math
\tau=\inf\lbrace r\ge1:X_r=F\rbrace,\qquad C_n=\#\lbrace 1\le r\le n:X_r=F\rbrace.
```

A missing reset has time infinity. The [half-plane theorem](https://github.com/lcww1/turmite-lean/blob/ca35804baf634cb2c51fd2b65d731629e98ed3ed/studies/mirror-half-plane/PAPER.md) ensures that all laps finish almost surely. The clock in this paper counts laps.

**Theorem 1.** For every such wheel and free start, resets occur only at even lap boundaries almost surely, and

$$
\Pr(\tau=2)\ge p^2+(1-p)^2,\qquad \mathbb E[\tau]=\infty.
$$

$$
C_n/n\longrightarrow0\quad\text{almost surely}.
$$

Lean checks these assertions for the lock-set chain below. The identification of its law with successive returns of the physical sampler uses the argument in §2. Section 6 gives the formal scope.

To see the lower bound, suppose the first two upper turns agree. The ant completes a four-move circuit. The two upper tiles are locked to those turns on the next lap. The ant repeats the circuit and frees both. A first lap alone cannot reset the board. The upper route starts on row zero and exits to row $-1$, making an odd number of vertical moves. By the checkerboard orientation these moves come exactly from tiles with odd coordinate sum. At least one such tile is read an odd number of times and ends locked. On every later lap the same parity calculation applies to the set of changed locks. The number of locks on odd-sum tiles therefore changes parity at each lap. It can vanish only at an even boundary.

At balance the [paired-exits theorem](https://github.com/lcww1/turmite-lean/blob/ca35804baf634cb2c51fd2b65d731629e98ed3ed/studies/paired-exits/PAPER.md) already gives infinite mean *physical length* for every fixed lap. That alone says nothing about the number of laps to a reset. Our argument uses no estimate of a lap's length.

## 2. A reversible walk on sets of locks

The reduction uses the [class and certificate arguments](https://github.com/lcww1/turmite-lean/blob/ca35804baf634cb2c51fd2b65d731629e98ed3ed/studies/mirror-redraw/PAPER.md) and [upper-path symmetry](https://github.com/lcww1/turmite-lean/blob/ca35804baf634cb2c51fd2b65d731629e98ed3ed/studies/paired-exits/PAPER.md). At a return the partners have equal colours. Reveal independent turns on free upper tiles, keeping the turns of the locks. The walk in the upper half follows that frozen field to its first downward crossing. The lower half is its reflection in reverse order and makes no further draws. Each upper tile is read at most twice. A double read starts free and takes the same turn twice. These are the facts that make it possible to forget the individual slots.

**Why a fresh field works.** Prepare an independent sequence of tickets. Each ticket carries three independent uniform ranks, one for each class, with the range of each rank equal to the size of its class. On the first request for a pair in a lap, take the next ticket and use only the rank for the current class. This includes requests for a locked pair whose turn is forced.

Fix a lap index $r$. On the probability-one event that the first $r$ laps finish, partition histories by the exact finite ticket prefix consumed by their end. This is a countable partition since the wheel is finite. The fact that a prefix ends lap $r$ is decided by that prefix alone. Conditional on any such prefix of positive probability, the unused tickets retain their product law.

The prefix fixes the classes, recorded by a finite lock set $x$. Consider a proposed finite upper route from home to its first exit. It must respect all locks, use the same turn on repeated reads, and stay in the upper half until its final move. List its distinct initially free tiles in order of discovery, with prescribed turns $t_1,\ldots,t_b$. Its conditional probability is

$$
\prod_{i=1}^{b}w_{t_i},\qquad w_R=p,\qquad w_L=1-p.
$$

To justify this in both directions, extend the prescribed turns to a full upper field agreeing with $x$ and reflect it below the mirror. Choose slot representatives of those turns in the opening classes, with equal slots at partners. The frozen upper arc and its reflected reverse form a closed lap. The opening certificate depends only on classes, so it still applies. It rules out a second read of an initially locked tile. A twice-read free tile takes the same turn twice because its first slot is even. Thus supplying the prescribed free turns in order realises the route, and any realisation must supply them. The product sums over all slot representatives giving those turns.

Assign independent turns on the upper grid, conditioning them to agree at the locked tiles. Exactly the same finite route event has the displayed probability, since its only remaining constraints concern distinct free tiles. A consistent finite lock prescription has strictly positive probability. Almost-sure closure therefore survives the conditioning. Equivalently one can overwrite the lock coordinates of a fresh independent field. The formal [fresh draw lemma](Home/Fresh.lean) verifies the latter equality of probabilities.

The distinct finite upper routes give disjoint events of total conditional probability one in the frozen experiment. Since each has the same probability in the physical sampler, they exhaust that experiment too. The lower half consumes no new tickets. Upon completion the certificate and equal partner colours are restored for the next lap. Summing over the countably many routes with a given updated lock set gives the same transition in both experiments. This depends on the completed prefix only through $x$. Starting with $F$, induction gives equality of the joint laws at every finite number of lap boundaries, and hence the law of the whole sequence. The same argument records the route at each step of this induction. At a reset the class field is again entirely free. Conditional on any completed prefix ending in a reset, future poses consequently have the original law. No independence of successive lap lengths is assumed.

**The transition.** For a reachable lock set $x$, write $A_x$ for the fields agreeing with all its locks and let $\mu$ be the fresh product law. The weight is

$$
\pi(x)=\mu(A_x)=p^{N_R(x)}(1-p)^{N_L(x)}.
$$

Here $N_R,N_L$ count upper locks. For a completed upper arc in field $f$, let $D(f)$ contain the cell and turn of each tile read an odd number of times. Use $\triangle$ for symmetric difference. The new lock set is $y=x\triangle D(f)$. A single visit locks a free tile or frees a locked one. Two visits to a free tile leave it free. An untouched lock keeps its turn. This updates a mirror pair just once using the upper count, since the lower partner has the same count.

For any such $f$ agreeing with $x$, the new locks agree with $f$ too. Replay **the same route in the same direction** from $y$ in field $f$. The exit is unchanged and the second update restores $x$. Thus, writing $P$ for the transition probabilities,

$$
\pi(x)P(x,y)=\mu\lbrace f\in A_x:D(f)=x\triangle y\rbrace=\pi(y)P(y,x).
$$

Every finite route fixes only finitely many turns, so the events are measurable. The half-plane theorem gives total probability one to finite arcs even after conditioning on any consistent finite pattern of positive mass. In the formal extension, masks may include arbitrary finite constraints. Contradictory masks have zero weight and an absorbing row. The algebraic update would leave a twice-read lock unchanged. The certificate rules that case out on the physical component reachable from $F$.

Detailed balance makes $\pi$ invariant. It also shows that every possible finite sequence of states can be followed back with positive probability. There is no assertion here that $\pi$ has finite total mass.

## 3. Four locks arbitrarily far away

Choose any integer $j\ge0$. From home, follow east, north, east, south, repeated $j$ times, then one east. The ant enters $u=(2j+1,0)$ heading east. The two laps then take different routes.

- Lap one continues north, east, south, west, south.
- Lap two repeats the common approach and turns south immediately at $u$.

![Two upper arcs. The first traces a square at column three. The second omits it and leaves four right locks.](square.svg)

*Figure 1.* For $j=1$ the upper paths last ten and six moves. Both exit at $+3$. Shaded cells are locked after the indicated lap. The two turns at the unshaded contact on lap one leave that tile free for the shortcut on lap two. The horizontal dashed line is the mirror. The dashed circle traces the cycle left behind.

On lap one the tile $u$ turns left twice. This is the only repeated tile of the upper path. It stays free. The three other tiles of the square lock right. The common approach before $u$ has no repeated tile, so the locks it creates force the same approach on lap two, and those locks are then cleared. At $u$ a right turn now completes the square of four right locks. Each finite prescription has positive probability. For $j=0$ the two routes reduce to the shortcut in the preceding paper.

Let $s_j$ be this four-lock set. All $s_j$ are distinct and have weight $p^4$. Their combined mass is infinite. There is no uniform lower bound here on the chance of constructing $s_j$ in two laps. The constant is its reversible weight.

## 4. From mass to a waiting time

For intuition suppose that $\tau$ has finite mean. Every reachable state must then hit $F$ almost surely. Otherwise one could follow a positive-probability route from $F$ to it, after the last intermediate visit to $F$, and escape forever. For $x\ne F$, reverse the order of states in each prefix of length $k$ from $F$ to $x$ with no intervening reset. Detailed balance cancels all intermediate weights. The expected number of visits to $x$ before the reset is $\pi(x)$ times the probability of ever hitting $F$ from $x$. The states $s_j$ alone would contribute infinite expected occupation, a contradiction.

### A version that also counts missing resets

Write $u_n(x)$ for the probability of avoiding $F$ at the next $n$ instants starting from $x$, and $h_n(x)$ for the probability of first hitting $F$ at instant $n$, allowing time zero. Thus $u_0=1$ and $h_0$ is the indicator of $F$. Both satisfy one-step recursions, with the check for $F$ on opposite ends of the step. Detailed balance moves a step across the weighted sum, giving

$$
\sum_x\pi(x)h_n(x)u_k(x)=u_{k+n}(F).
$$

Take $k=0$ and sum over $n$. All terms are nonnegative, so

$$
\mathbb E_F[\tau]=\sum_{n\ge0}u_n(F)=\sum_x\pi(x)\sum_{n\ge0}h_n(x).
$$

This identity includes the initial visit to $F$. If the left side is finite, the tail sum is finite at every nonempty state reached in one or two positive-probability steps, by the recursion for $u_n$. For each nonempty such state the partial hitting probability through time $n$ plus $u_n$ equals one. The partial hitting probability therefore tends to one. Applying this only to the $s_j$ is sufficient. This is the proof implemented in Lean.

### How rare are many resets?

We can prove a stronger statement than zero density. For each positive integer $a$ there is a constant $0\le\rho_a\lt 1$ such that

$$
\Pr(C_{am}\gt m)\le\rho_a^m\qquad (m\ge1).
$$

Fix $0\lt q\lt 1$. Starting at $x$, discount the waiting time to the next strictly positive visit to $F$, stopping the clock at $N$. Write $D_N(x)$ for the expectation of $q$ raised to this truncated waiting time. It is nonincreasing as $N$ increases. Counting the waiting steps gives

$$
D_N(x)+(1-q)\sum_{i=0}^{N-1}q^i u_i(x)=1.
$$

At $F$, choose $N$ so that the undiscounted sum exceeds $a$. By continuity the sum still exceeds $a$ for $q$ sufficiently close to one. Comparing with the first $a$ terms of the geometric series shows $D_N(F)\lt q^a$.

For any starting state $x$, write $C_n$ for the number of subsequent visits to $F$ through time $n$. Induction on $n$ gives

$$
q^n\Pr_x(C_n\gt k)\le D_N(x)D_N(F)^k,\qquad k\ge0.
$$

For $n=0$ the event is empty. Condition on the first step. At a nonempty successor $y$ the required count is unchanged and the induction bound contributes $D_N(y)D_N(F)^k$. At $F$ one visit has been made, leaving the bound $D_N(F)^k$ for $k\gt 0$, and the bound $q^n\le1$ for $k=0$. Multiplication by $q$ and averaging give $D_{N+1}(x)D_N(F)^k$, which suffices. Take $x=F$, $n=am$ and $k=m$. Since $D_N(F)^{m+1}\le D_N(F)^m$, the claimed bound follows with $\rho_a=D_N(F)/q^a$.

The first Borel–Cantelli lemma gives $C_{am}\le m$ eventually for each $a$. Monotonicity between grid points and a countable intersection prove Theorem 1. Even a last reset causes no problem in this proof. Reset instants also have zero density in moves since each lap takes at least four moves.

## 5. What a pair of laps can leave behind

Consider the side certificate of the [dilation theorem](https://github.com/lcww1/turmite-lean/blob/ca35804baf634cb2c51fd2b65d731629e98ed3ed/studies/even-dilation/THEOREM.md). From a free start the marked sides begin empty. At each return the finite upper arc flips its sides. At every upper tile the number of marked incoming sides equals the number of marked outgoing sides. Equal incoming bits mean free and then all four agree. Otherwise the tile is locked to the unique pairing connecting equal bits. Thus an everywhere-free finite marking is zero, by connectedness and finiteness of the marked support. The home bit flips once per lap, so only even boundaries can be resets.

An odd lap adds an unmarked arc. Its even partner removes a marked arc with the same entry and exit. It can leave a closed cycle behind, exactly as in Figure 1. All ports are clear again. This gives a geometric explanation of the four-lock states.

**Extension to other starting classes.** Even for a uniformly locked start, completed odd and even partners have the same downward port. Only odd columns are possible exits. For a uniform initial board the corner labels in the [uniform certificate](https://github.com/lcww1/turmite-lean/blob/ca35804baf634cb2c51fd2b65d731629e98ed3ed/studies/even-dilation/EvenDilation/Corollaries.lean) agree on home and every such port. An odd lap flips home and one downward port. The next lap follows sides bearing the new home bit and therefore must take that port. The pair restores agreement at the ports. For a free start, lap two stays within the sides of lap one and cannot be longer. The same length comparison can fail from a locked start. With RRLL starting at slot one, the first lap takes four steps. Choosing L at both free upper tiles on the next lap gives twenty steps, with both exits at column one. The reset theorem itself uses a free start.

### A constructive reachability argument

Which finite markings are possible at an even boundary? This supplementary paper argument is independent of the proof of Theorem 1. Start with any finite marking on the upper grid that satisfies local conservation and has all ports clear. We claim it can be produced from zero by a finite sequence of positive-probability choices. The empty marking needs no steps, so assume at least one side is marked.

Take a shortest directed route in the upper half-plane from home to a tile incident with a marked side, allowing either turn. Such a route exists since each elementary square in the checkerboard orientation is a directed cycle, and adjacent squares overlap. Stop at the first contact. All earlier tiles are unmarked. A shortest route has no repeated tile, so the turns along this prefix can be prescribed. The entering side at contact is unmarked, even if contact occurs at the home tile itself. The tile is therefore mixed, with one marked and one unmarked passage.

Complete the compatible pairings using right turns outside a finite set containing the prefix, the contact and all tiles incident with marks. The home arc is finite. To see this, extend the turns to the full plane using a right-turn exterior. Altering finitely many pairings among disjoint four-cycles can only reconnect finitely many such cycles. Cutting at the mirror gives finite arcs. The marked passage at contact belongs to a cycle since the marks are finite and no port is marked. This cycle shares no side with the home arc.

Flip the home arc. All four sides at contact are now marked. For the next lap retain the same pairings except at contact. Exchanging the two successors there inserts the marked cycle into the home arc. The new arc traverses the old prefix, the entire cycle and the old suffix. Each of the original two passages through contact occurs once. At every tile used twice by the combined route both entries now have bit one, so the tile is free. It exits at the same port. The second flip erases exactly that cycle from the original marking. Iterate. Reverse the finite sequence by replaying each arc in its original direction. Each route requires only finitely many choices, so the construction from zero has positive probability. For an odd marking with just home and one downward exit marked, first remove a compatible home arc. During these reductions the state is an abstract marking. In the reverse construction from zero, every compatible choice at a free tile is available with positive probability and the certificate update realises each flip in the actual redraw.

**A finite network interpretation.** We now consider a chain on markings. The reduction works in a finite network of two-input, two-output tiles allowing either matching. Connect all non-port boundary outputs bijectively to the non-port inputs. Require that every tile be reachable from home by a directed route inside the network ignoring turn settings. Keep the mirror ports open. In the even sector all input port bits are zero. In the odd sector only home has input bit one. A turn field thus fixes each port arc's bit, including the exit of the home arc.

Give a compatible pair of bits and turns the product weight of its turns. Conditional on bits, the compatible turns are exactly the prescribed locked turns and independent free choices. Flipping the home arc with turns fixed is a weight-preserving involution between sectors. One lap maps each normalised sector law to the other. Indeed, draw the turns conditional on the marking, flip the arc and discard the turns. Cycle erasure connects every even marking to the empty marking, and removing a home arc connects each odd marking to an even one. Reversibility of these moves makes the finite chain irreducible.

In either sector, each closed cycle has two possible bit assignments. Summing over bits gives the following weight for the auxiliary turn field at the beginning of a lap under the sector law, up to normalisation.

```math
p^{\#R}(1-p)^{\#L}\thinspace 2^{\#\text{closed cycles}}.
```

The finite linked boundary differs from the [*slow-ants* walled redraw](https://github.com/rayhandestian/slow-ants/blob/5464914f1d16bfb7cd578d759d192cbb52e830d1/docs/mirror.md). The source discussion already describes the factor of two per closed loop. Related loop updates occur in [Evertz, Lana and Marcu](https://arxiv.org/abs/cond-mat/9211006). We make no claim here about a limiting Potts boundary condition or the sampling law of the ordinary deterministic ant.

## 6. What the formal proofs cover

Lean 4.34.1 checks a chain on finite sets of cell and turn pairs. It builds the kernel from the frozen upper walk and its product measure. At each lap an independent random choice is available for each possible current state. Reading only the component for that state gives the chain law. The construction avoids any assumption about the recurrence of the empty state.

| Claim | Where it is proved |
|---|---|
| A unique finite upper update almost surely, with transition probabilities summing to one, detailed balance and invariance | [Arc](Home/Arc.lean) and [Kernel](Home/Kernel.lean) |
| Keeping the locks and drawing fresh turns elsewhere gives the conditional kernel | [Fresh](Home/Fresh.lean) |
| The parity update (`arc_counts`, `board_update`) and a possible transition for each completed reduced lap (`lap_transition`) | [Bridge](Home/Bridge.lean) |
| Only even reset times (`resets_even`) and the two-lap lower bound | [Parity](Home/Parity.lean) and [Short](Home/Short.lean) |
| Infinitely many translated four-lock states, prefix reversal, the occupation identity and divergence | [Squares](Home/Squares.lean), [Excursion](Home/Excursion.lean) and [Mean](Home/Mean.lean) |
| Chain law and survival probabilities | [Process](Home/Process.lean) |
| Infinite integral of the waiting time, geometric bound and almost-sure zero density | [Discount](Home/Discount.lean) and [Frequency](Home/Frequency.lean) |
| Shared exits for completed pairs on physical tapes from any uniform start | [UniformExits](Home/UniformExits.lean) |

The formal waiting time counts the initial segment of boundaries with no positive reset yet. This counts time zero and excludes the reset itself, giving exactly $\tau$ even when the wait is infinite. Zero density is expressed by the equivalent integer statement that for every positive integer $a$, eventually $aC_n\le n$.

The equality of all finite history probabilities between the physical slot sampler and the chain is proved on paper in §2. The Lean bridge checks the update for a completed reduced lap. It does not identify the entire physical process law. The conversion to move density, the locked-start length example, cycle erasure and the finite-network interpretation are also paper arguments. The free-start length comparison uses the earlier paired-exits result. The [checks and reproducibility record](README.md) distinguish the independent proof check from the finite examples.

**Independent verification.** Lean replayed the 13 source modules. Nanoda checked 30,910 declarations in the dependency closure of 133 selected declarations with bodies. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. All three negative controls were rejected.

## 7. What remains open

**Does an all-free reset occur eventually with probability one?** The reversible measure has infinite mass. The chain could be null recurrent or transient. Theorem 1 rules out positive recurrence and allows either possibility. Nor does it establish the limiting fraction of physical steps that end a lap. That question counts every arrival home, including arrivals with locks arbitrarily far away.

## Sources and contributions

Part of Liam Welsh’s TurmiteLean research programme. The mirror redraw and the motivating questions come from rayhandestian’s [*slow-ants*](https://github.com/rayhandestian/slow-ants). Claude Code and Google Gemini contributed independent research consultations and reviewed the manuscript and proof sources. Codex developed the proofs, Lean implementation, checks, diagram and manuscript. Liam Welsh reviewed Draft 1 and approved it for publication on 31 December 2026. [Proofs and replay](README.md) · [Nanoda verification](verification/audit.json)
