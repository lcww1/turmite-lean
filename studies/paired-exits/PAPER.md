# Paired exits and infinite means in the mirror redraw

**TurmiteLean · 31 December 2026 · Human review by Liam Welsh**

From a free start, the mirror ant can take a shortcut on its second lap, but it must leave the upper half of the board through the same exit. Once the first lap has ended, its length bounds the second. Yet at balance the second lap has infinite mean because the distance to that shared exit already has infinite mean.

We prove that **every lap has infinite mean** from a free start at balance, even though all laps finish almost surely. From a uniformly locked start each fixed lap has bounded support, including at balance. The proofs use the certificate of the [dilation theorem](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/even-dilation/THEOREM.md), the [mirror redraw](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/mirror-redraw/PAPER.md) and the direct [half-plane return theorem](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/mirror-half-plane/PAPER.md). The new step answers the question about even laps left open in §6 of that last paper.

## 1. What is being averaged?

Take a finite word $v$ containing L and R. Double each letter to form a colour wheel. For example, `RL` gives `RRLL`. The colours are the individual slots, numbered from zero. At a move, turn left or right by a quarter turn according to the current slot, advance the slot by one modulo the wheel length, then move forward one cell. Home means the origin facing north. Starting at home, a lap lasts until the first strictly later visit to that pose.

The mirror lies between rows $0$ and $-1$. Every cell has a partner on the opposite side. At the start of a lap the two partners have equal colours. On the first encounter with either partner in that lap, redraw their common colour uniformly within its class before reading it. Use fresh independent draws for these choices. The three classes are all even slots (free), odd slots showing L (locked left) and odd slots showing R (locked right). Redraw only once per pair per lap. The board initially has one colour throughout.

A free draw turns right with probability $p$, the fraction of R in $v$. Balance means $p=1/2$. Slot zero, the usual blank start, is free. Starting at the second slot of a doubled letter is locked.

**Theorem 1.** Write $L_r$ for the length of lap $r$, numbered from one. For a free start at balance,

$$
\Pr(\text{all laps finish})=1,\qquad \mathbb E[L_r]=\infty\quad\text{for every }r\ge1.
$$

There is a separate expectation for each fixed $r$, over draws from the initial board. This says nothing by itself about a time average on one trajectory. It concerns the ideal redraw on the unbounded grid. A wall, a deterministic colour sequence and the limiting frequency of returns raise different questions.

## 2. The second lap can lose a loop

Cut the board at the mirror. Call the cut edge at column $j$ port $j$. A completed lap starts by entering the upper half at port zero and leaves it at a unique downward port $M_r$. The lower path is the reflected upper path in reverse order. The downward crossing occurs exactly halfway through the lap. These facts follow from the [half-lap symmetry](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/corner-counts/Corner/HalfLap.lean) applied to the revised opening described below. The checkerboard orientation forces upward crossings at even columns and downward crossings at odd ones.

![Two upper paths with the same entry and exit. The second detaches a loop.](shortcut.svg)

*Figure 1.* The first upper turns are `RLRRRL`. At the highlighted tile $(1,0)$ the ant turns left on both visits. Those two visits leave it free for the next redraw. The tiles visited once are locked. A new right turn at $(1,0)$ leaves the dotted loop behind. The upper turns are now `RR`. The full lengths are 12 and 4. Both exits are at $+1$. The dotted loop is no longer visited on lap two.

**Theorem 2.** From a free start, for any allowed bias, successive completed laps in pairs have the same downward crossing,

$$M_{2s}=M_{2s-1}\quad(s\ge1).$$

If an odd lap finishes at absolute time $t$, its successor must finish within another $t$ moves, whatever the future draws. For the first pair we have the sharper geometric information

$$2(|M_1|+1)\le L_2\le L_1.$$

### The certificate

Record a side of the grid by the cell entered and the heading on arrival. The checkerboard orientation allows only two incoming sides at each cell. When turns are frozen, the two incoming sides map bijectively to the two outgoing sides. A contour is the orbit of this map from home. No directed side repeats before return.

A certificate assigns one bit to each side. Paired sides have the same bit and the two incoming bits add modulo two to the cell’s colour parity. Three facts explain the proof.

1. The all-zero certificate works on the initially free board.
2. A redraw preserves the same certificate. A locked tile keeps its turn. At a free tile the two incoming bits agree, so all four bits agree and either pairing works.
3. Completing a lap flips exactly the bits along its contour. This is the [certificate update](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/even-dilation/EvenDilation/Dilation.lean) applied to the opening after the last redraw.

The last point needs care because the walk chooses which pairs to redraw. During the lap, keep an opening board incorporating the redraws made so far, with the visit increments counted separately. Only finitely many pairs have been revised at any finite time, so the opening still agrees with the initial uniform board outside a finite set. Revising an untouched pair changes no earlier step. The prefix still follows the revised frozen board. If both incoming sides of a cell are used, they carry the same bit because they belong to one contour. Their sum is even, so the opening slot was even. The first increment therefore leaves the turn unchanged for the second visit. On the final step this gives one symmetric frozen board that explains the entire completed lap. Its first return is the observed return. Reflection and the certificate update now apply to this same contour.

### Why an even lap must end

The home bit flips once per lap. Immediately after an odd lap it is one. Any side with bit one must have appeared among the $t$ pre-move poses already observed, since all bits started at zero. Each prefix of the next lap has a revised frozen board with the same certificate. Every side it uses has the home bit, one.

Suppose the ant did not return within $t$ more moves. In the frozen board explaining that prefix, any repeated side would force an earlier return to home by injectivity. The poses at offsets $0$ through $t$ are therefore $t+1$ distinct sides, each found among just $t$ earlier poses. This is impossible. The bound is deterministic, even for a continuation of probability zero.

### Why the port is the same

Before the first lap all downward port bits are zero. The first lap marks exactly one of them. Its successor must take a marked downward port and clears it. Both laps also flip the home bit, restoring zero. Induction repeats this argument for every pair.

For the first pair every side on lap two belongs to lap one, since there were no marks before lap one. This need not persist between later partners. A later even lap can use marks left by an earlier pair. To reach column $M_1$ and cross down requires at least $|M_1|$ horizontal moves and one downward move. Reflection gives the stated lower bound. ∎

**The loop can return.** To replay Figure 1 and continue it, use the wheel `RRLL` starting at slot zero. On lap one choose slot 2 at $(1,0)$ and on lap three choose slot 0 at $(0,0)$. For every other draw, keep the index already present. Each choice is legal. Lap three repeats the shortcut and frees $(1,0)$ again. Lap four takes the old detour. The four lengths are $12,4,4,12$ and all four exits are at $+1$. This [finite replay](checks/examples.py) shows why we cannot replace the bound by $L_{2s}\le L_{2s-1}$ in general.

## 3. The distance already has infinite mean

We need a bound on the exit column. A lower bound on the *time* spent on lap one alone would tell us too little about lap two. A long detour can disappear.

On the free first lap, assign independent turns to all upper tiles before starting. Revealing a turn only when a tile is first visited has the same law. To read the paths in either direction, label each tile by its turn on vertical entry. This changes the label on one checkerboard parity. Starting at an odd port is now allowed in this description, by tracing the same arc backwards. At balance the result is still a field of independent fair pairings, invariant under a shift by one column.

The [half-plane theorem](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/mirror-half-plane/PAPER.md) pairs every port with another almost surely. Write $M(i)$ for the mate of port $i$ in this first field. Reversal gives $M(M(i))=i$, and the two endpoints have opposite parity. No port is its own mate. In particular $M(0)=M_1$. The parity proof from [the first redraw paper, §5](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/mirror-redraw/PAPER.md#5-finite-laps-with-infinite-mean-length) gives the following one-sided statement.

$$\sum_{n\ge0}\Pr(M(0)>n)=\infty.$$

Indeed, if this sum were finite, then by stationarity the probabilities that $M(-n)\gt 0$ would be summable. By the first Borel–Cantelli lemma only finitely many matching pairs would straddle the cut between ports zero and one. A pair straddles a cut when its endpoints are on opposite sides, regardless of how its arc travels. The same conclusion would hold simultaneously at every integer cut.

Moving the cut one port changes this count by exactly one in absolute value. The parity therefore flips under a unit shift and is invariant under a two-column shift. Mixing of the independent field under the latter shift forces the parity to be constant almost surely. A unit shift preserves the law and flips that constant, a contradiction. ∎

## 4. From the first pair to every lap

Work on the common space of random fields used for the redraw. On the event that the first exit is farther right than $n$, the shared port forces $L_2\ge 2(n+2)$. We may discard the null set of nonreturns by the half-plane recurrence theorem. Transferring that event to the physical pose trace gives, for every integer $n\ge0$,

$$
\Pr(M(0)>n)\le\Pr(L_2>n).
$$

The sum of the right-hand side is $\mathbb E L_2$, so this expectation is infinite. Containment also gives the infinite mean of lap one. In Lean we reuse the published proof for all odd laps and apply the new comparison to the even laps. Each completed first lap gives a finite upper bound on its successor. Those history-dependent bounds do not give a finite mean over histories.

**The restart.** The earlier [two-lap reset](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/mirror-half-plane/MirrorProbability/Reset.lean) has positive probability. In the reduced experiment, reserve a ticket carrying an independent letter for every new mirror pair in a lap, including when the opening is locked and the ticket’s letter is ignored. Require the first four tickets to be R. The ant makes the same four-move circuit twice. It uses two tickets per lap. All pairs are free again. The unused suffix of the tape has the original law. The colour indices need not be the initial ones, but the restored classes suffice for the pose law.

This event has probability $1/16$ at balance. It is only a sufficient event. The published [restart inequality](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/mirror-half-plane/MirrorProbability/Odd.lean) now gives

$$
\Pr(L_{r+2}>n)\ge \tfrac1{16}\Pr(L_r>n).
$$

Apply it successively to the two initial infinite tail sums. Every fixed lap has infinite expectation. The published recurrence theorem supplies the simultaneous almost-sure finiteness. This proves Theorem 1 without assuming independent laps. ∎

## 5. Why the initial class matters

**Theorem 3.** From a uniformly locked start, each fixed lap has bounded support and finite mean, at every bias allowed by the model.

Suppose a lap starts at time $t\le B$. No earlier move could have changed a cell outside the box $[-B,B]^2$. At any earlier time $s\lt t$ the two coordinates have absolute value at most $s$, and reflection can add at most one. Outside the box the next frozen turn is therefore the original locked turn.

A contour that reaches a cell outside $[-B-1,B+1]^2$ has entered a neighbourhood where all the turns agree. Four moves there complete a small circuit. Since the frozen map is injective, the home contour itself then returns in at most four moves. Otherwise its distinct poses lie in the enlarged box. Counting all four headings at every cell gives the deliberately loose bound

$$
C(B)=4+4(2B+3)^2.
$$

Start with $B_0=0$ and put $B_{r+1}=B_r+C(B_r)$. Inductively $L_{r+1}\le C(B_r)$ almost surely. No bound uniform in $r$ is asserted. ∎

The behaviour of long-time averages and the exact tail at balance remain open here. Away from balance, finiteness of the mean for free starts is a separate question. The proof of Theorem 3 uses the uniform locked exterior and does not apply to that case.

## 6. What was checked

Lean numbers laps from zero. The published `Gap k b` says that lap $k+1$ starts and lasts longer than $b$ moves. The duration is its sum of tail indicators, with zero for a lap that never starts and infinity for a lap that starts and fails to finish. The new proof identifies those events with the actual integer return gaps on recurrent traces. The measure `physicalLaw` is the law of poses from uniform colour draws within the required classes. The trace starts at home almost surely. The definitions `Lap` and `History` specify consecutive returns. The corollary `History.duration_eq` identifies the duration at each such return with the number of moves to the next one.

| File | Main result |
|---|---|
| [Trace](Paired/Trace.lean) | `lift_lap` tracks the revised opening, all poses of the lap and the certificate update. |
| [Geometry](Paired/Geometry.lean) | `first_two` and `pair_flips` prove containment for the first pair and the exit and displacement assertions. |
| [History](Paired/History.lean) | `forced_physical` bounds the next return from a free start after any odd number of laps, on every physical draw tape. |
| [Span](Paired/Span.lean) | `first_right_span` proves divergence of the first field’s rightward tail sum. |
| [Mean](Paired/Mean.lean) | `second_tail` and `all_infinite` transfer the event and prove the expectation statement. |
| [Returns](Paired/Returns.lean) | `every_lap` combines almost-sure finiteness, successive pairs with equal exits and infinite means. |
| [Locked](Paired/Locked.lean) | `locked_finite` proves a bound and finite expectation for every fixed index. |
| [Corollaries](Paired/Corollaries.lean) | `physical_pair` and `physical_first_two` apply to completed laps on any physical tape. The explicit constants follow from `reset_probability` and `cap_formula`. |

The pathwise conclusions for completed pairs use the [equality of physical and reduced traces](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/mirror-half-plane/MirrorProbability/Uniform.lean) and need no recurrence assumption. The almost-sure statement that such pairs continue indefinitely uses the direct half-plane proof. The main result uses the finite-word probability law. The bound in §5 holds pointwise in the field representation and almost surely under the physical law.

Lean 4.34.1 replayed the eight new modules. Nanoda 0.4.32 independently checked 31,109 declarations reached from 57 new theorems and nine definitions or abbreviations. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. The proof uses no Harris nonpercolation assumption. The [replay instructions and independent check](README.md) record the exact scope and the three negative controls. Lean verifies the theorems for the stated model. The illustration and the interpretation of that model are separate from the proof terms.

## Sources and contributions

This work continues Liam Welsh’s [TurmiteLean](https://github.com/lcww1/turmite-lean) programme. The mirror redraw and the questions that inspired it come from rayhandestian’s [*slow-ants*](https://github.com/rayhandestian/slow-ants/blob/5464914f1d16bfb7cd578d759d192cbb52e830d1/docs/mirror.md). Claude Code and Google Gemini independently identified the shared first exit as a route to the even-lap result during research planning. Codex developed the proofs, Lean implementation, illustration and manuscript. Claude Code and Google Gemini independently reviewed the manuscript and the first seven Lean modules. Their comments led to the four-lap example, clearer treatment of orientation and a further module giving the physical statements and explicit constants. Liam Welsh reviewed Draft 1 and approved it for publication on 31 December 2026. [Proofs and replay](README.md) · [Nanoda verification](verification/audit.json)
