# Exact lap repetition for generalised Langton’s ants with even runs

**TurmiteLean research note · Draft 4 · 30 December 2026**

[Proof guide and replay](README.md) · [Finite checks](CHECKS.md) · [Sources and authorship](#8-sources-and-authorship)

## From a blank grid

A square stores an index into a nonempty word of left and right turns. At each move the ant reads its square, turns through a right angle as instructed, advances that square’s index cyclically and moves one square forward. Start with every index zero and the ant at the origin facing north. **Home** means that cell *and* that heading. A **lap** runs from one occurrence of home to the next, starting with time zero.

Write $D_k(u)$ for the word obtained by repeating **each letter** of $u$ consecutively $k$ times. Count runs cyclically, joining the ends if they agree. The initial letter is distinguished throughout. For example, `LRRL` has two runs of length two, yet starts one letter inside its L run.

**Blank-grid theorem.** Suppose every cyclic run of $u$ has even length. The ant returns home infinitely often. For every positive integer $k$, the ant of $D_k(u)$ traces each lap of $u$ exactly $k$ times in succession, with the same cells and headings, before taking up the next lap. If $T_i$ is a return time of $u$, the board at time $kT_i$ for $D_k(u)$ has exactly $k$ times the index of each square at $T_i$ for $u$.

| Word | First lap lengths | Corresponding times at home |
|---|---|---|
| `LLRR` | 4, 4, 20 | 0, 4, 8, 28 |
| `LLLLRRRR` | 4, 4, 4, 4, 20, 20 | 0, 4, 8, 12, 16, 36, 56 |

The doubled ant first reaches the sixth distinct cell at move 18. The base ant reaches it at move 10. Simply halving the time would give move 9, when the base ant has seen only five cells.

The general theorem also covers certified nonblank boards. It gives an occupation bound at arbitrary scaled times and a corrected crossing count. For blank starts with all cyclic runs divisible by $2k$, Section 6 determines exactly which phases preserve the plain or corrected count modulo $2k$.

The [Lean development](README.md#proof-guide) uses the repository’s [literal walker](../../TurmiteLean/Highways/WordWalker.lean) and [turn conventions](../../TurmiteLean/Parity/Walker.lean). It covers the dilation and phase theorems, the occupation bound and the counterexample. The deduction about growth exponents is on paper. The simulations and the torus discussion are separate from the Lean proofs.

## 1. Positions, contours and certificates

Fix a word $v=v_0\ldots v_{n-1}$ of length $n\ge1$. Write $X_k$ for the ant of $D_{2k}(v)$. Its states are represented by the integers $0\le s<2kn$, and its turn in state $s$ is $v_{\lfloor s/(2k)\rfloor}$. Indices are always reduced modulo the length of the walker’s own word. The **base ant** $X_1$ uses $D_2(v)$.

### A side records the position

Cells have centres $(a,b)\in\mathbb Z^2$, with north in the positive second direction. Colour the cells by $a+b\bmod 2$. Each step changes the colour and exchanges a vertical heading for a horizontal one or conversely. Consequently the ant enters colour-zero cells across their north or south sides and leaves across their east or west sides. The roles reverse for colour-one cells.

Each grid side is an entry side of just one cell and an exit side of its neighbour. Its crossing direction is determined. Thus one side encodes the entire position, meaning the cell entered and the heading. Home is the south side $e_0$ of the origin, crossed northwards. At time zero the ant is placed there, with no crossing yet counted.

For example, the origin has two possible incoming headings. Read across a row to trace a turn through the cell.

| Enter across | Heading | Exit on L | Exit on R |
|---|---|---|---|
| South side | North | West side | East side |
| North side | South | East side | West side |

### Freeze the letters

For a fixed field of letters $r$, define $F_r(e)$ by entering the corresponding cell at $e$ and turning as its letter directs. Either letter pairs the two entries of each cell bijectively with its two exits. Thus $F_r$ permutes the grid sides. Its orbits are **contours**. Each cell contributes at most two distinct entry sides to a contour.

For a base board $\sigma$ let $r_\sigma(x)=v_{\lfloor\sigma(x)/2\rfloor}$. A **certificate** for $\sigma$ assigns a bit $\ell(e)$ to each side, subject to two conditions.

1. **C1.** The bit is constant along contours, so $\ell(F_{r_\sigma}(e))=\ell(e)$.
2. **C2.** If $e,e'$ are the two distinct entry sides of $x$, then $\sigma(x)\equiv\ell(e)+\ell(e')\pmod 2$.

The two exit labels therefore reproduce the two entry labels, possibly in the other order.

### Starting boards

Start $X_1$ on $\sigma^0$ with $0\le\sigma^0(x)<2n$ at every cell and $X_k$ on $k\sigma^0$. This scaling is well defined from indices modulo $2n$ to indices modulo $2kn$. Both ants start at $e_0$. We assume the following throughout the general theorem.

- **H1.** The base board is constant outside finitely many cells.
- **H2.** The base board has a certificate.

## 2. Dilation theorem

Under H1 and H2 there are successive base return times $0=T_0<T_1<\cdots$. Write $\sigma_i$ for the base board at $T_i$. Freeze its letters and take the contour $\Gamma_i$ through $e_0$, of length $L_i$. Let $c_i(x)$ count the entry sides of $x$ on $\Gamma_i$. Let $a_i(q,x)$ count how many of the first $q$ sides of this traversal enter $x$, beginning with $e_0$ and excluding the position reached after step $q$.

1. **One lap.** The base ant follows $\Gamma_i$ once and first returns after $L_i$ moves. Thus $T_{i+1}=T_i+L_i$ and $\sigma_{i+1}=\sigma_i+c_i$ modulo $2n$.
2. **Positions.** For $k\ge1$, $0\le m<k$ and $0\le q\le L_i$, the position of $X_k$ at $kT_i+mL_i+q$ is that of $X_1$ at $T_i+q$.
3. **States.** At that same time the index at $x$ is

$$
k\sigma_i(x)+m c_i(x)+a_i(q,x)\pmod{2kn}.
$$

In particular, after any $0\le m\le k$ complete rounds the board is $k\sigma_i+m c_i$ modulo $2kn$. At $kT_i$ every entry is exactly $k\sigma_i(x)$ in canonical representatives.

Positive lengths and the recurrence for $T_i$ partition time into blocks of length $kL_i$. Division within a block gives a unique triple $(i,m,q)$ with $m<k$ and $q<L_i$. Allowing $q=L_i$ in the theorem also describes each endpoint from the preceding round.

## 3. Proof

**Lemma 1.** Every contour of a board satisfying H1 is finite.

*Proof.* An infinite orbit of a permutation uses infinitely many different sides and hence infinitely many cells. It must enter a cell whose entire three-by-three neighbourhood has the background letter. Four equal turns take the orbit around a single corner and back to the entering side. A permutation orbit containing that cycle cannot be infinite. ∎

**Lemma 2.** Suppose the ant is home on a certified base board $\sigma$ and its frozen home contour $\Gamma$ is finite, of length $L$. Let $c$ count its entries per cell.

- **(a)** A cell with $c(x)=2$ starts in an even state.
- **(b)** The next $L$ moves follow $\Gamma$ exactly, with no earlier return.
- **(c)** The new board is $\sigma'=\sigma+c$ modulo $2n$.
- **(d)** Flipping the labels on $\Gamma$ gives a certificate for $\sigma'$.

*Proof.* Two entries on $\Gamma$ have the same bit by C1, so C2 gives even parity. Now follow $\gamma_j=F_{r_\sigma}^j(e_0)$ for $0\le j<L$. These sides are distinct. Inductively, at $\gamma_j$ the current cell has either not yet been used in the lap or has been used once via its other entry. In the second case its starting index $s$ was even, hence at most $2n-2$. The first increment did not wrap and did not change the letter. The actual turn therefore agrees with the frozen turn in both cases. This proves the traversal, the first return and the claimed increments.

Write $\ell'=\ell+\mathbf{1}_\Gamma$ modulo two. The number of flipped entry labels at $x$ is $c(x)$, which gives C2. The new bits still agree along the **old** pairing, since $\Gamma$ is a whole contour. Wherever the letter changes, either one increment started at an odd index, or two increments started at an even index. In either case the resulting index is even, including a wrap to zero, since reduction modulo $2n$ preserves parity. By the new C2 the two entry bits agree. Both exit bits agree with them along the old pairing. Any new pairing therefore preserves the bits as well, proving C1. ∎

Only finitely many cells changed. Lemmas 1 and 2 now iterate, proving part 1.

**Lemma 3.** Put $s=\sigma(x)$. If $0\le p<kc(x)$, or if $p=0$ at any cell, then $ks+p<2kn$ and the letter of $X_k$ at index $ks+p$ agrees with the frozen base letter at $s$.

*Proof.* For $p<k$ the index is below $k(s+1)\le2kn$, and division by $2k$ gives integer quotient $\lfloor s/2\rfloor$. The remaining case has $c(x)=2$. By Lemma 2, $s$ is even. Hence $ks+p<k(s+2)\le2kn$ and the quotient is $s/2$. ∎

**Proof of parts 2 and 3.** Induct on $i$, with $X_k$ at home on $k\sigma_i$ at time $kT_i$. This holds initially. Suppose it has followed the contour through $m$ whole rounds and the first $q<L_i$ moves of the next. At the cell about to be used the number of prior increments in the block is

$$
p=m c_i(x)+a_i(q,x)\le (m+1)c_i(x)-1<k c_i(x).
$$

Indeed the present entry is still unused in this round. Lemma 3 gives the next frozen turn, completing the step induction. Counting the entries already used at each cell gives the state formula, including $q=L_i$. After $k$ rounds the ant is back home on $k(\sigma_i+c_i)=k\sigma_{i+1}$ modulo $2kn$, at time $kT_{i+1}$. ∎

## 4. Which starts are covered?

**Corollary 1.** An even-valued board satisfying H1 has the zero certificate. This includes a blank board.

**Corollary 2.** In a certified board, changing an even index to any other even index preserves the certificate. The two entries and hence all four sides there already have the same label. The argument works for any collection of such changes. Finitely many preserve H1.

**Corollary 3.** Every constant board has a certificate. The blank-grid theorem follows for both pairing phases.

*Proof.* Only the odd constant case needs construction. All contours are four-cycles around corners. Give the contour around $(a+\tfrac12,b+\tfrac12)$ the label $a\bmod 2$. At a cell the two entries approach from opposite directions. Turning left selects opposite corners for those two entries, as does turning right. The corresponding values of $a$ differ by one, giving C2. C1 holds by construction. Complementing every bit gives the equivalent convention used in Lean.

For a word $u$ of even cyclic runs, every place where the letter changes has the same index parity. Thus either $u=D_2(v)$ or moving the last letter to the front yields $D_2(v)$. A constant word counts as one run of its full length. Put $e=0$ in the aligned case and $e=1$ in the shifted case.

The blank $u$ walker has the same positions and displayed letters as $X_1$ on the constant board $e$. The latter’s stored indices exceed the former’s by $e$ modulo the word length. For $D_k(u)$ the corresponding offset is $ke$. These relations persist under each increment. Subtracting the offsets in part 3 gives the blank state relation too. ∎

The theorem compares each starting field with its scaled copy. For instance, `LRRRRLLL` qualifies as an even-run base word. It is not the letterwise doubling of `LLRR` or `LRRL`.

## 5. Consequences

Assume H1 and H2.

**Corollary 4 (returns).** The times at home for $X_k$ are exactly $kT_i+mL_i$ with $0\le m<k$. This follows from the first return in part 1 and the repeated positions in part 2. Infinitely many returns exclude an eventual highway, meaning that for some threshold $s$, period $p>0$ and fixed nonzero vector $d$, the occupied cell at $t+p$ is the cell at $t$ translated by $d$ for every $t\ge s$.

**Corollary 5 (footprints).** Let $V_k(t)$ be the set of cells occupied at times $0,\ldots,t$, including the final landing. For $0\le q\le kL_i$,

$$
V_k(kT_i+q)=V_1(T_i+\min(q,L_i)),\qquad
V_1(\lfloor t/k\rfloor)\subseteq V_k(t)\subseteq V_1(t)
$$

where the inclusions hold at every $t\ge0$. The first round visits every cell of the block. This proves the equality by induction over blocks. For $t=kT_i+q$ within the block, $\lfloor t/k\rfloor\le T_i+\min(q,L_i)\le t$, giving the inclusions.

For either area $|V_k(t)|$ or maximum distance $\max_{(x,y)\in V_k(t)}\max(|x|,|y|)$, define the upper and lower exponents by the limsup and liminf of $\log f(t)/\log t$ as $t\to\infty$. Both exponents are independent of $k$. For $t\ge1$ both observables are at least one. As $t$ increases, $\lfloor t/k\rfloor$ runs through every integer and $\log\lfloor t/k\rfloor/\log t\to1$. The inclusions also transfer an $O(\log t)$ distance bound in either direction by comparing $t$ and $kt$. This gives no particular growth rate for `LLRR`.

**Corollary 6 (occupation).** Up to $kT_i$, each side has been crossed, and each cell acted in, $k$ times as often as up to $T_i$ in the base walk. This counts moves, excluding the initial placement from crossings. The shares are equal for $i\ge1$. Each completed base lap contributes $k$ copies of its counts.

There is a uniform error bound between returns. Write $H_k(t,p)$ for the number of occurrences of a fixed position $p$ at times $0\le s<t$, before the first $t$ moves. Then

$$
\left|H_k(kt,p)-kH_1(t,p)\right|\le k-1.
$$

*Proof.* Completed blocks cancel. Write $t=T_i+q$ with $0\le q<L_i$. Each position occurs at most once per traversal of the contour. If it has appeared in the first $q$ positions, the first $kq$ positions of the repeated block contain at least one copy and at most $k$. If absent from that prefix, it cannot have appeared in the last traversal by time $kq$, since $kq\le(k-1)L_i+q$. There are then at most $k-1$ copies. ∎

**Corollary 7 (crossing residue).** Fix an initial certificate $\ell^0$. At any return let $N(e)$ count physical crossings so far. On every contour of the letters then displayed by $X_k$,

$$
N(e)+k\ell^0(e)\pmod{2k}
$$

is constant. For an even initial base board take the zero label.

*Proof.* Let $N_1$ count base crossings up to $T_i$. Lemma 2 gives the certificate $\ell^0+N_1$ modulo two at that time. At $kT_i+mL_i$ with $m<k$ we have $N=kN_1+m\mathbf{1}_{\Gamma_i}$. By Lemma 3 the letters still agree with the frozen base letters. Multiplying the base certificate by $k$ and adding a constant on one whole contour preserves constancy modulo $2k$. ∎

**Corollary 8 (state residues).** At the same return the index at $x$ is $m c_i(x)$ modulo $k$, by part 3. This constrains the board at returns.

**Corollary 9 (mirror symmetry).** If the initial base board is symmetric under $S(a,b)=(a,-1-b)$, every $X_k$ board is symmetric at every return.

*Proof.* Reflection fixes the undirected home side and reverses the permitted crossing directions. A turn run backwards and reflected has the original handedness. Thus $S F_r S=F_r^{-1}$ for symmetric $r$, and the home contour maps to itself. Reflection sends exits from $x$ to entries at $S(x)$. A closed contour uses as many exits as entries at $x$, so $c_i(S(x))=c_i(x)$. The update and all intermediate return boards preserve the symmetry. ∎

## 6. Exactly which phases preserve crossing counts?

A [question in *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/docs/mirror.md#L296-L302) suggests counting crossings modulo an even number $g$ when every run length is a multiple of $g$. Its three examples `RRRRRRRRLLLL`, `RRRRLLLL` and `RRRRRRLLLLLL` start at run boundaries and satisfy the suggested property. We can decide the question for every initial phase.

**Phase theorem.** Fix $g=2k$ with $k\ge1$. Let $w$ contain both letters and have every **cyclic** run divisible by $g$. From the distinguished initial index count the number $r$ of consecutive identical letters before the first change. Start on a blank board. In both statements, constancy means constancy on each contour of the current board at every positive return.

- The uncorrected count $N$ is constant modulo $2k$ in this sense **if and only if** $2k$ divides $r$.
- Some fixed labelling $\ell$ of the sides by nonnegative integers makes $N+k\ell$ constant in this sense modulo $2k$ **if and only if** $k$ divides $r$. A bit labelling suffices whenever a correction exists.

*Necessity.* For the first $r$ laps the ant takes the same four turns around a corner. At time $4r$ it is home and the letter of the origin has switched. The next side on the newly displayed contour has never been crossed, while $e_0$ has been crossed $r$ times. Plain equality requires $r\equiv0\pmod{2k}$. Reducing a corrected equality modulo $k$ requires $r\equiv0\pmod{k}$.

*Sufficiency.* All change indices, meaning the indices of the new letters, are congruent to $r$ modulo $2k$. When $2k$ divides $r$, the word splits from index zero into constant blocks of length $2k$. It is $D_{2k}(v)$ and the zero-label case of Corollary 7 applies. This includes starts inside long runs such as `RRRRLLLLRRRR` at $g=4$.

When $k$ divides $r$, collapse constant blocks of length $k$ starting at zero. The resulting word $u$ has even cyclic runs. Corollary 3 identifies the blank $D_k(u)$ walk with the scaled walk whose initial board is zero or $k$. Corollary 7 gives the zero label or the initial corner label. The identification preserves both the crossing history and the letters shown, as required. ∎

A constant word of length divisible by $g$ is already $D_g(v)$ and the plain conclusion holds without defining $r$.

| Word | $r$ | What happens modulo four |
|---|---:|---|
| `RRRRLLLL` | 4 | The raw count works. |
| `RRLLLLRR` | 2 | At time 8 the counts 2 and 0 disagree. Adding twice the initial corner label works at every return. |
| `RLLLLRRR` | 1 | At time 4 the counts 1 and 0 disagree even after arbitrary even offsets. |

**A stronger obstruction for the third word.** Could arbitrary fixed offsets $f(e)$ modulo four rescue `RLLLLRRR`? Let $b$ be the side entering $(1,0)$ heading east. The following table can be checked by stepping the word, then following the frozen letters from home at each indicated time. [Lean calculation](EvenDilation/Obstruction.lean)

| Positive return time | Frozen steps from $e_0$ to $b$ | $N(e_0)$ | $N(b)$ |
|---|---:|---:|---:|
| 4 | 5 | 1 | 1 |
| 32 | 1 | 4 | 2 |

At both returns the two sides lie on the same contour. The first row requires $f(e_0)=f(b)$ modulo four. The second requires a difference of two. Therefore no time-independent additive correction works for this word at modulus four. The general phase theorem concerns offsets of the form $k\ell$. We leave open whether arbitrary fixed additive offsets fail for all mixed words satisfying its run hypothesis with $k\nmid r$.

## 7. Applications and limits

### Which measurements can be compared?

The critical-point table in *slow-ants* records `RRLL` and `RRRRLLLL`. Its authors single out only the first as a test of the heuristic. The blank-grid theorem relates their paths exactly, giving a consistency check between the measured series. [Critical-point discussion](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/docs/mirror.md#L307-L350)

Another pair illustrates why the observation time matters. The external program counts steps around a particular corner. In our coordinates these are the four pre-move positions $(0,0,N)$, $(1,0,E)$, $(1,-1,S)$ and $(0,-1,W)$. Only the first is a return position. We reproduced this statistic by direct simulation. [Definition in the original code](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/mirror.c#L94-L155), [base data](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/data/mirror.json#L11-L21), [doubled data](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/data/mirror_fours.json#L67-L92)

| Word | Moves | Steps around the corner | Comparison |
|---|---:|---:|---|
| `RRRRLL` | 49,999,992 | 18,537,370 | Base return |
| `RRRRRRRRLLLL` | 99,999,984 | 37,074,740 | Matched return |
| `RRRRLL` | 50,000,000 | 18,537,373 | Inside a lap |
| `RRRRRRRRLLLL` | 100,000,000 | 37,074,746 | Scaled observation time |
| `RRRRLL` | 100,000,000 | 37,074,034 | Same move count as the preceding row |

Only the first pair is guaranteed exact by the return formula. For the four poses together, summing the errors in Corollary 6 gives [an error bound](EvenDilation/Occupation.lean) of $4(k-1)$ at scaled times. For the next pair the bound is four, and the observed error is zero. At equal horizons the counts differ by 712. This comparison establishes no limiting share.

Whenever a move starts at one of the four specified poses, record the heading and the current indices at $(0,0)$, $(1,0)$, $(1,-1)$ and $(0,-1)$ in that order. Over the first $10^8$ moves in total, this gives 131 distinct records for `RRRRLL` and 296 for `RRRRRRRRLLLL`. Those records include intermediate positions. Corollary 8 alone does not predict their number. We did not rerun the randomised samplers. [Our data](data/home.csv)

### Two boundaries of the argument

**Odd runs.** The theorem starts with an even-run base. For each of the 450 mixed literal words $u$ of lengths 2–8 with an odd cyclic run, compare its $i$-th positive return time $T_i$ with return $2i$ of $D_2(u)$. We ran $u$ for 400,000 moves and $D_2(u)$ for 800,000. A missing return $2i$ within that horizon would also disprove equality with $2T_i$. In fact every word has an observed unequal pair, with the first such $T_i$ at most 3,496. This is finite evidence. It leaves open whether every mixed word with an odd cyclic run must fail this test. [Experiment and weaker test](CHECKS.md#odd-runs)

**Other boards.** A certificate is sufficient. We make no claim of necessity. On a torus with both dimensions even, the same proof of repeated laps and board updates works without H1 since all contours close. The local corner condition used in 1995 requires an even number of incident odd-state diagonals at each grid vertex. On the torus this need not give a certificate. The [appendix](CHECKS.md#an-even-torus) gives a small example.

## 8. Sources and authorship

- [Gale, Propp, Sutherland and Troubetzkoy, *Further Travels with My Ant* (1995), §§3–4](https://arxiv.org/pdf/math/9501233) give the recurrent contour and mirror argument. They credit Rümmler, Troubetzkoy and Propp for the proof and its generalisation. Their property (1) says the first visit to a twice-used cell preserves orientation. Lemma 2 gives a parity reason for it, using zero-based states here.
- TurmiteLean contains the [side-label certificate for `LLRR`](../../TurmiteLean/Parity/Certificate.lean) and a [paired-return proof](https://github.com/lcww1/turmite-lean/blob/748bb014b8eb3cdbd3dcae10b881fa91584897d8/TurmiteLean/Highways/PairedReturns.lean). See also [Josh Miller’s paired-return work](https://github.com/josh150/matched-ants) and the [side-label argument in *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/docs/mirror.md#L39-L97).
- An unpublished note in this programme, *The trajectory-dilation theorem for L²R² and its refinements*, version 4 of 21 September 2026, already showed that from a board of zeros with finitely many twos, the $L^{2k}R^{2k}$ walker on the scaled board repeats each `LLRR` traversal $k$ times. It includes intermediate visit counts. A [public Lean study](https://github.com/lcww1/turmite-lean/blob/b6363a65edbba1b33ecfabc65a33be55ebb675a9/docs/m2_growth_clock_integration_report.md) includes the blank `LLRR` to `LLLLRRRR` footprint formula. The present proof is self-contained.
- This note develops the result for arbitrary doubled words, both pairing phases and certified starts. It gives a uniform occupation bound and resolves the crossing-count question with an explicit phase criterion. No priority claim is made.

Liam Welsh’s turmite research programme supplied the earlier results and the publication project. Claude Code drafted the original note and formalised the first proofs. Codex revised the exposition, extended the proofs and rebuilt the checks. The AI reviews of Draft 4 are described in the [proof guide](README.md).

Liam Welsh was the sole human reviewer of Draft 4 and approved it for publication on 30 December 2026.
