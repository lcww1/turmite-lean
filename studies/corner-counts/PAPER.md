# Exact local colour counts for even dilations of generalised Langton’s ants

**TurmiteLean research note · Draft 2 · 31 December 2026**

## Abstract

For the ant with rule `RRRRRRRRLLLL` starting on a blank grid, the mirror model in *slow-ants* allows 524 local records. The walk produced 296. We prove that **exactly 296 records occur over the entire infinite walk**, all before time 29,680. A signed crossing count rules out a local path that the turn rules alone appear to permit. A verified replay of 14,840 moves of the shorter rule `RRRRLL` then gives the full set of records for every positive integer dilation of that base. A second replay gives exact counts of 130 and 201 for two dilations of `RRLL`. Lean verifies these conclusions and a linear growth bound for all even-run words. The appendix gives a separate counting argument for the size of the catalogue.

## 1. The question

A word $w$ of length $n$ assigns a left or right turn to each index $0,\ldots,n-1$. The ant starts on an infinite all-zero square lattice at the origin, facing north. It reads the current index, turns through a right angle, increments the index modulo $n$ and moves forward one cell. Time $t$ means that $t$ moves have already been made. A colour here is the **full index**. Two colours that prescribe the same turn remain distinguishable.

Place four cells around the south-east corner of the origin, in clockwise order

$$
 A=(0,0),\qquad B=(1,0),\qquad C=(1,-1),\qquad D=(0,-1).
$$

At just the four poses $(A,\mathrm N),(B,\mathrm E),(C,\mathrm S),(D,\mathrm W)$, record the heading and the four pre-move indices in order $A,B,C,D$. Different headings give different records. Only the first pose is **home**. We include time zero.

This is the observable studied by [rayhandestian’s *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/mirror.c#L94-L155). Its [mirror analysis and experiments](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/docs/mirror.md#L264-L302) prompted the following question. Of the 524 records allowed by the model for `RRRRRRRRLLLL`, could any of the 228 still missing occur later?

**Theorem 1.** For `RRRRRRRRLLLL`, the entire set of records has size 296. Every member occurs at some $0\le t<29{,}680$.

| Heading | North | East | South | West | Total |
|---|---:|---:|---:|---:|---:|
| Distinct records | 88 | 73 | 62 | 73 | **296** |

We prove both inclusions. Sections 2 and 3 restrict every possible observation to a finite catalogue. Section 4 exhibits a completed lap for each local pattern needed to realise that catalogue. The second step requires a finite computation. The first is what makes its conclusion valid for all future time.

### What we use from exact lap repetition

Write $D_k(w)$ for the word obtained by repeating **each letter** $k$ times. A lap starts at a home pose and ends just before the next home pose. A word is *pair-aligned* if $w_{2j}=w_{2j+1}$ for every consecutive pair starting at zero and $n$ is even. For example, doubling each letter of the pair-aligned word `RRRRLL` gives `RRRRRRRRLLLL`. Throughout this paper $n$ is the length of the **base** $w$.

We use [the exact lap repetition theorem](https://github.com/lcww1/turmite-lean/blob/7fc924cd2b7edd14c0101406b1a720e28bfaca93/studies/even-dilation/THEOREM.md#2-dilation-theorem). For a blank pair-aligned base it gives infinitely many finite laps. Freeze the displayed letters at a return. The path up to the next return follows a closed contour in this frozen field. A crossing records the cell entered and the incoming heading. At offset zero we label the home pose by the crossing that closes the contour. At the blank start this labels the initial pose without counting a move. Each crossing occurs at most once in a lap. Both the parity of the cell coordinates’ sum and the heading axis alternate at every move. Hence an even cell is entered vertically and an odd cell horizontally. Each cell has only two possible entries and is visited at most twice. A double visit requires an even starting index.

If a base lap begins at time $T_r$ with board $\sigma$ and has length $\ell$, the expanded ant traverses the same contour $k$ times starting at $kT_r$. For a cell $X$ let $c_X$ count visits in the entire base lap and $a_X(t)$ count visits strictly before offset $t$ within it. In copy $m$, where $0\le m<k$, the index at absolute time $kT_r+m\ell+t$, with $0\le t<\ell$, is

$$
 k\sigma(X)+m c_X+a_X(t) \pmod{kn}. \tag{1}
$$

Every observation of the expanded ant has this form. Equation (1) is why measuring at intermediate poses gives more information than just comparing return times.

## 2. A catalogue from two cells

### Reflection and the order of visits

Reflect by $M(x,y)=(x,-1-y)$ and reverse the direction of a crossing. The two reversals of handedness preserve the turn. On a symmetric frozen field this map takes the crossing with index $t$ to that with index $\ell-t$ modulo $\ell$, since it fixes home and reverses the order of the contour.

The length $\ell$ is even by the checkerboard colouring. The crossings are distinct, so the only fixed indices are $0$ and $\ell/2$. A fixed crossing is precisely one through the mirror line. The contour therefore crosses upward at home and downward halfway round. If $X_t$ is the pre-move cell at offset $t$, then

$$
 X_{\ell-1-t}=M(X_t).
$$

All pre-move cells in the first half have $y\ge 0$ and all in the second half have $y<0$. The full visit counts are symmetric. Incrementing the initial indices by these counts preserves symmetry, so the same argument applies at the next return, starting with the blank board. The [certificate of the earlier paper](https://github.com/lcww1/turmite-lean/blob/7fc924cd2b7edd14c0101406b1a720e28bfaca93/studies/even-dilation/THEOREM.md#3-proof) also propagates at every return.

The four opening indices are consequently $(i,j,j,i)$. Every visit to $A$ or $B$ occurs in the upper half. Retain just these entries. We use italic letters for cells, such as $B$, and fixed-width symbols for entries, such as `B` and `b`.

| Entry | Incoming heading | On R | On L |
|---|---|---|---|
| `A` at $A$ | North | Forces `B` | Leaves west |
| `a` at $A$ | South | Leaves west | Forces `B` |
| `B` at $B$ | East | Ends the upper half | Leaves north |
| `b` at $B$ | West | Leaves north | Ends the upper half |

The entry list $s$ begins with `A`, and no entry repeats. A later return from outside the two cells can use only `a` or `b`. Entry `B` must immediately follow `A` turning right or `a` turning left. For example, on RL the first two entries must be `AB`. A later `b` ends the half, so if both `a` and `b` occur they appear in that order. On LR, `a` forces `B` and ends the half on the next move. If `b` occurs it must therefore precede `a`, or stand alone after `A`. The latter possibility is excluded below.

| Frozen turns at $A,B$ | Lists after the plane test, before the index tests |
|---|---|
| `RR` | `AB` |
| `RL` | `AB`, `ABa`, `ABb`, `ABab` |
| `LR` | `A`, `AaB`, `AbaB` |
| `LL` | `A`, `AaB`, `Ab`, `AaBb` |

### The four records that require a plane argument

The local rules alone appear to permit `Ab` under `LR`. We show something stronger. **Whenever the full home contour enters $B$ from the east, it must also cross the south side of $B$.** With a right turn at $B$, only entry `B` can make that crossing. Both cells lie in the upper half, so `B` cannot occur later in the reflected half. This rules out `Ab` under LR while allowing `AbaB`. Under LL, `b` itself crosses the south side.

![The shared endpoint P lies to the right of the home crossing. Q lies to the left of the westward crossing. The side joining P to Q must be used.](crossings.svg)

*Figure 1. The arrows show crossings, with the intermediate path omitted. The dotted side joins two vertices whose signed counts differ by one.*

Cell centres have integer coordinates, and grid vertices have half-integer coordinates. For each grid vertex $V$ define $F(V)$ by casting an eastward ray from $V$. Count northward crossings of the sides along this ray as $+1$ and southward crossings as $-1$, over the **whole** closed contour. Equivalently, cast a northward ray and count westward crossings as $+1$ and eastward crossings as $-1$. To see the equality, follow the indicator that the cell centre is north and east of $V$. A northward crossing of the eastward ray or an eastward crossing of the northward ray raises it by one. The reverse motions lower it by one. Other moves leave it unchanged. The sum of these changes is the first count minus the second and vanishes on a closed contour.

Orient each grid side in its permitted direction of crossing. The parity of the cell and the heading axis force this direction, so the reverse crossing cannot occur. For a side $e$ write $l(e),r(e)$ for its endpoints to the left and right of an ant crossing it. Subtract the two parallel rays from those endpoints, choosing rays along the side. All terms except the side itself cancel, giving

```math
 F(l(e))-F(r(e))=\mathbf{1}_{\{e\text{ is used}\}}. \tag{2}
```

A right turn preserves the right endpoint of the two consecutive sides. A left turn preserves the left endpoint. Since the difference in (2) is one for both sides, in either case the values at **both** corresponding endpoints agree. Following the entire contour gives a common value $h$ on right endpoints and $h+1$ on left endpoints.

In Figure 1, $P=(1/2,-1/2)$ is the right endpoint of the home crossing and $Q=(3/2,-1/2)$ the left endpoint of entry `b`. These are respectively the right and left endpoints of the southward crossing from $B$ to $C$. Their values differ by one. Equation (2) forces that crossing. This argument uses the plane. It assumes no corresponding separation property on a torus.

### Three index tests

1. If `a` occurs, $i$ is even.
2. If both `B` and `b` occur, $j$ is even.
3. For `Ab`, $i$ and $j$ have the same parity.

The first two are the double-visit rule. For the third, recall that the certificate assigns a bit to every grid side. It is constant along each frozen contour, and the two entry bits at a cell sum to the initial index modulo two. The used entries `A` and `b` have the same bit. Since $A$ turns left, the frozen successor of `a` is `B`, so those bits are also equal. Summing the two pairs gives the claim.

Call $(i,j,s)$ a **signature**. The tables and tests define an upper catalogue of signatures. We have made no assumption that the walk attains them all.

## 3. From signatures to records

Let $x$ count the entries `A` and `a`, and $y$ the entries `B` and `b`. From here on $x,y$ denote visit counts. The full lap adds $(x,y,y,x)$ to the four indices. For copy $m$ put $p=ki+mx$ and $q=kj+my$. If `B` occurs, let $u,v$ count visits to $A,B$ strictly before that entry. Apply the modulus $kn$ to every component of the following table.

| Heading | Condition | Four indices in clockwise order |
|---|---|---|
| N | Always | $(p,q,q,p)$ |
| E | `B` occurs | $(p+u,q+v,q,p)$ |
| S | `B` occurs and turns right, or `b` occurs and turns left | $(p+x,q+y,q,p)$ |
| W | `B` occurs | $(p+x,q+y,q+y-v,p+x-u)$ |

The north row is the opening of a copy. At east neither lower cell has been entered. South is the midpoint crossing from $B$ to $C$ when that crossing occurs. By then all visits to the upper cells are complete.

For west, let the east crossing have index $t$. Its reflected reverse has index $\ell-t$. Pre-move cells before $\ell-t$ correspond in reverse order to those with indices $t,\ldots,\ell-1$. This suffix **includes the east entry itself**. It accounts for $y-v$ visits at $C$ and $x-u$ at $D$. This is also the distinction between reversing a crossing and reversing the cell on which the ant is about to act.

For example, the `RRRRLL` base lap from time 8,284 to 8,344 has $i=0$, $j=4$ and list `ABab`. In the second copy for $k=2$ we have $p=2$, $q=10$, $x=y=2$, $u=1$ and $v=0$. In order N, E, S, W the records have indices

$$
 (2,10,10,2),\quad (3,10,10,2),\quad (4,0,10,2),\quad (4,0,0,3).
$$

### Why four tempting records are impossible

For the double of `RRRRLL`, suppose we temporarily restore `Ab` under LR. It would contribute only north records. The parity test requires $i,j$ to have the same parity, with $i$ in $`\{4,5\}`$ and $j$ in $`\{0,1,2,3\}`$. Its first-copy north record agrees with that of the list `A` at the same starting indices. In the second copy $x=y=1$, so $p=2i+1$ and $q=2j+1$. The four resulting tuples are

$$
 (9,1,1,9),\quad(9,5,5,9),\quad(11,3,3,11),\quad(11,7,7,11).
$$

Each displays LR and has both $p$ and $q$ odd. In a genuine LR list, either `A` occurs alone and $q$ is even, or `a` also occurs and $p$ is even. The other letter pairs cannot give these tuples, since at the start of a copy each cell still displays its initial letter. The exclusion therefore removes exactly four distinct records, taking the count from 300 to 296.

### A finite criterion for all future times

Let $\mathcal R(w,k)$ be the union of these rows, with headings, over all catalogue signatures and $0\le m<k$. Count repeated rows only once.

**Theorem 2 (upper bound and finite coverage).** For every nonempty pair-aligned base and every $k\ge1$, the all-time record set is contained in $\mathcal R(w,k)$. If every catalogue signature has occurred in a completed base lap by time $T$, the all-time set is exactly $\mathcal R(w,k)$ for every $k\ge1$. All its members occur before time $kT$.

*Proof.* Equation (1) covers every time, and every actual lap satisfies the classification above. This gives the inclusion. Conversely, take any listed row and a completed base lap witnessing its signature. In its $k$ copies the expanded walker produces the prescribed row in the specified copy. Its last possible observation in these copies precedes the expanded end of that lap, which is at most $kT$. ∎

Coverage is sufficient for equality. A base can leave part of its own catalogue unvisited. For instance, using `RRRRLLLL` as the base at $k=1$ gives 220 candidates. Viewing the same word as the double of `RRLL` gives an exact set of size 130.

### Two return boards suffice

A convenient feature of the classification is that one can verify coverage **without saving paths inside laps**. At consecutive returns compare the two opening indices $(i,j)$ with their successors $(i',j')$. When $n>2$ the residues $i'-i,j'-j$ modulo $n$ are exactly $x,y$, since both visit counts are at most two.

The first bit tells whether `a` occurs, which is equivalent to $x=2$. The second bit records `B`. It is one if $A$ turns right, and equals the first bit if $A$ turns left. Subtracting the second bit from $y$ gives the third bit, the presence of `b`. The table in §2 fixes the list uniquely from those three bits and the two letters. For the east prefix, $u=1$ for a right turn at $A$ and $u=2$ for a left turn. Entry `b` precedes `B` precisely when it is present and $B$ turns right. Thus the three bits also fix $v$.

This is the representation used in Lean. The table is a way for the reader to follow the argument. The formal proof derives the restrictions on the three bits and the four row formulas directly from the contour.

## 4. The exact counts

**Proof of Theorem 1.** For `RRRRLL`, the index tests leave 57 signatures. There are 16 choices for `AB` under RR. Under RL there are eight for `AB`, four each for `ABa` and `ABb`, and two for `ABab`. Applying the same tests to LR and LL gives 14 and 9.

For each signature take both copies and form the rows of §3. The table counts distinct outputs within each initial letter pair.

| Frozen turns | Signatures | North | East | South | West |
|---|---:|---:|---:|---:|---:|
| RR | 16 | 32 | 32 | 32 | 32 |
| RL | 18 | 24 | 24 | 12 | 24 |
| LR | 14 | 20 | 12 | 12 | 12 |
| LL | 9 | 12 | 5 | 6 | 5 |
| **Total** | **57** | **88** | **73** | **62** | **73** |

To check the addition, the north, east and south rows reveal $(p,q)$ in their last two entries, in reverse order. For west, reversing and negating the four indices gives an east row for the reversed spelling, with the same two initial letters, as shown in the appendix. Thus different letter pairs do not overlap. Equivalently, the Lean proof forms a single list, keeps the heading with each tuple and removes repeats globally. Before removal there are $114+86+62+86=348$ rows. Removing 26 north, 13 east and 13 west duplicates leaves **296**. This proves the upper bound.

For the other inclusion, Lean verifies that all 57 signatures occur by base time 14,840. In the separate trace the last new signature has opening pair $(4,5)$ and list `A`, on the lap from 14,836 to 14,840. By Theorem 2 every row therefore occurs before $2\cdot14{,}840=29{,}680$. The exact count requires no closed counting formula. ∎

The following table compares the motivating examples. The mirror column gives the [analytical count in *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/docs/mirror.md#L264-L302). For `RRRRRRLLLLLL`, the randomised mirror sampler produced 446 distinct records in the reported run, while the model allows 495. The last column gives the first time at which our direct run of the expanded word reached the stated count.

| Expanded word | Base | $k$ | Mirror count | Catalogue image | Last new time in replay |
|---|---|---:|---:|---:|---:|
| `RRRRRRRRLLLL` | `RRRRLL` | 2 | 524 | **296** | 29,676 |
| `RRRRLLLL` | `RRLL` | 2 | 220 | **130** | 28,986 |
| `RRRRRRLLLLLL` | `RRLL` | 3 | 495 | **201** | 43,498 |
| `RRRRLLLLLLLL` | `RRLLLL` | 2 | 464 | 284† | 5,384,378 |

† Lean proves the upper bound of 284. The matching lower bound comes from direct simulation. Both bounds for the other three rows are proved in Lean.

The last addition in the first row was the north-facing tuple $(9,10,10,9)$. Its time can be read directly from the last witness lap. That lap has length four, so the second copy starts at $2\cdot14{,}836+4=29{,}676$, with $p=2\cdot4+1$ and $q=2\cdot5$. The direct replay checks that this is its first appearance.

The 29 signatures for `RRLL` occur by 14,512 base moves. This gives a second infinite family, including the exact counts of 130 and 201 before times 29,024 and 43,536. For `RRLLLL` the external replay obtains all 72 signatures by 2,692,196 base moves. All four last-new times in the table are measurements.

### Verification boundary

The companion Lean project uses the literal walker and exact dilation modules at [TurmiteLean revision 7fc924c](https://github.com/lcww1/turmite-lean/tree/7fc924cd2b7edd14c0101406b1a720e28bfaca93/studies/even-dilation). The Lean theorem `upper` proves the first part of Theorem 2 for every nonempty pair-aligned base and every positive multiplier. Section 3 proves the reverse inclusion under the coverage hypothesis for all such bases. The Lean theorem `certify` verifies the implication from a successful finite replay for $2<n\le8$. This replay checks the opening and closing indices of base laps. The two complete certificates, `sixAll` and `fourAll`, cover every positive multiplier of `RRRRLL` and `RRLL` respectively. The resulting claims quantify over all natural times.

The replay packs three bits per cell in a $32\times32$ window, with the board interpreted as zero elsewhere. Every write checks its coordinates. An out-of-window write permanently invalidates the replay. The proof relates an accepted transition to the literal unbounded walker. At each positive home return the replay sets a bit indexed by the opening indices and the two visit counts recovered from the preceding return. The invariant proves that a set bit has a genuine completed lap as a witness. The lower length restriction ensures that counts 0, 1 and 2 are distinct residues. The upper restriction lets a base index fit in three bits.

A Python script proposes checkpoint values at intervals of at most 320 moves. Lean proves each transition between checkpoints by kernel reduction, composes the blocks and verifies the final coverage test. The script supplies no mathematical premise. The counts use a duplicate-free list with a proof that its members are exactly the records in question. A separate C++ walker steps the expanded spelling directly and checks the boundary of its own window. A further direct check reads the two copies of the first witness lap for each signature and recomputes the table from 348 rows. The [296-row witness file](checks/records296.csv) gives a time and the four indices for each observed heading.

## 5. Linear growth even when coverage fails

**Theorem 3.** Let $w$ be any nonempty word with even cyclic run lengths, including a starting phase inside a run. Let $C_w(k)$ count the distinct records ever seen by $D_k(w)$. For every integer $k\ge 1$,

$$
 k\ \le\ C_w(k)\ \le\ 32 n^2 k.
$$

In particular, for a fixed base this count grows linearly in $k$.

*Proof.* Start with the pair-aligned case. There are at most $n^2$ opening pairs, eight choices for the three bits, $k$ copies and four headings. These bounds hold whether or not the catalogue fills.

All changes of turn in an even-run word have the same index parity. If the pairs straddle index zero, rotate the last letter to the front and start the rotated base at uniform index one. The [phase identification](https://github.com/lcww1/turmite-lean/blob/7fc924cd2b7edd14c0101406b1a720e28bfaca93/studies/even-dilation/THEOREM.md#4-which-starts-are-covered) gives the same poses, with a constant offset $k$ modulo $kn$ on the expanded indices. This is a bijection on records. The uniform starting board has the required certificate and symmetry, so the upper argument still applies.

For the lower bound, the first $k$ copies of the very first lap start with home records. Their origin indices advance by a fixed $`x\in\{1,2\}`$ between copies. The span $(k-1)x$ is less than $kn$, since $n\ge2$. The $k$ indices are distinct even after reducing modulo $kn$. ∎

For comparison, applying the mirror count directly to an expanded pair-aligned word gives $k^2$ times its base mirror count, since the three expressions at the start of the appendix are homogeneous of degree two. The shared copy number in (1) constrains the local colours jointly. This explains why the gap can grow even if the mirror count works perfectly for the base. The number of distinct records alone says nothing about their relative frequencies or a limiting distribution.

## Appendix. Counting the overlaps

This appendix is a paper proof. The Lean results in §§1–5 do not require the following simplification of the finite union.

Let $w$ be a pair-aligned base containing both turns, with $R$ right and $L$ left letters, so $n=R+L$. Write $d_j=1$ if $j$ divides $k$ and $d_j=0$ otherwise. Let $N_k,E_k,S_k,W_k$ be the four sizes in $\mathcal R(w,k)$. These are upper bounds for the walk, with equality whenever the coverage condition of Theorem 2 holds.

**Proposition.** At $k=1$ the expressions agree with [the mirror count in *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/mirror.py#L78-L87),

$$
 N_1=n^2,\qquad E_1=W_1=Rn+\frac L2\left(n+\frac R2\right),\qquad
 S_1=R^2+\frac32 RL+\frac34L^2.
$$

For every $k\ge1$ we obtain

$$
 N_k=kN_1+(k-1)\left(\frac74 RL+L^2\right)-d_2\frac{RL}{4}-d_3\frac{RL}{2},
$$

$$
 E_k=W_k=kE_1+(k-1)\left(RL+\frac{L^2}{4}\right)-d_3\frac{RL}{2},
 \qquad S_k=kS_1.
$$

The corrections at multiples of two and three count coincidences between different signatures. Theorem 2 and the two coverage witnesses give the following exact counts.

| Base | All-time count | First six values |
|---|---|---|
| `RRRRLL` | $167k-36-2d_2-12d_3$ | 131, 296, 453, 630, 799, 952 |
| `RRLL` | $76k-21-d_2-6d_3$ | 55, 130, 201, 282, 359, 428 |

**Proof.** Use the notation of §3. The starting pair $(p,q)$ in each copy still displays the two initial letters. A cell visited twice starts at an even index and stays inside its expanded pair at every copy start. A cell visited once stays in its single expanded letter at each copy start. An unvisited cell keeps its opening index throughout. Thus distinct initial letter pairs cannot collide when $(p,q)$ is known. All opening values $p,q$ are already in $[0,kn)$.

For fixed multiplicities $(x,y)$ the pair $(p,q)$ determines $i,j,m$. A multiplicity of one gives $m$ as a residue modulo $k$. If both multiplicities are two, $i$ and $j$ are even, so $p$ modulo $2k$ gives $2m$. Subtraction then gives the opening indices.

### North

For a right turn at $A$, type $(1,1)$ contributes $kRn$. On RL, type $(2,1)$ is available when $i$ is even, and $(1,2)$ when $j$ is even. At $m=0$ both are already counted. At $m>0$ their two residues modulo $k$ differ, so each contributes $(k-1)RL/2$ before mutual overlaps. Type $(2,2)$ lies on the $(1,1)$ diagonal by advancing both phases together within their pairs.

To compare $(2,1)$ at $m$ and $(1,2)$ at $m'$, reduce both coordinates modulo $k$. Equality requires $m'\equiv 2m$ and $m\equiv 2m'$. Substitution gives $3m\equiv0\pmod{k}$. Nonzero solutions exist only when $3$ divides $k$, and then there are two.

* At $m=k/3$, $m'=2k/3$, the second description uses $(i,j-1)$ with $i$ even and $j$ odd.
* At $m=2k/3$, $m'=k/3$, it uses $(i+1,j)$ with $i,j$ even.

Pair alignment makes each change legal and gives $RL/4$ coincidences in each direction. The north subtotal with first letter R is therefore

$$
 kRn+(k-1)RL-d_3RL/2.
$$

For a left turn at $A$, type $(1,0)$ contributes $kLn$. For LL add $(1,1)$ with equal parities, contributing $(k-1)L^2/2$ new rows. For either second letter add $(2,1)$ with $i$ even, contributing $(k-1)Ln/2$. At positive copy numbers these three families are distinguished by their residue pairs $(m,0)$, $(m,m)$ and $(2m,m)$ modulo $k$.

For LL, type $(2,2)$ is contained in the equal-parity diagonal. For LR, type $(2,2)$ contributes $(k-1-d_2)LR/4$. Its second coordinate is a multiple of $k$ at zero and, for even $k$, halfway through. Those rows already occur in $(1,0)$. It cannot meet $(2,1)$ at positive $m$, because $p$ modulo $2k$ fixes $m$ and the second residues then differ. Adding the two north subtotals gives $N_k$.

### East and west

In an east row the last two indices are $q,p$. Subtract the index at $D$ from that at $A$, and the index at $C$ from that at $B$. These mirror-pair differences recover $u,v$ modulo $kn$. Since $kn\ge4$, the prefix pairs are distinguishable.

* For $(u,v)=(1,0)$ take exactly the north subtotal with first letter R.
* For $(2,0)$, type $(2,1)$ gives $kLn/2$. Type $(2,2)$ for LL gives another $(k-1)L^2/4$. The first coordinate modulo $2k$ fixes $m$, so these types coincide only at $m=0$.
* For $(2,1)$, only `AbaB` contributes, giving $kLR/4$.

For west restrict to lists containing `B`. In the reversed spelling $`w'_t=w_{n-1-t}`$ keep the same list and set $i'=-i-x$, $j'=-j-y$ modulo $n$ and $m'=k-1-m$. Both multiplicities are positive. The reversed word at the first transformed index reads the original letter at $i+x-1$, which is the same letter as at $i$ by pair alignment when $x=2$. The same holds at $j$. The double-entry parity restrictions persist, and applying the transformation twice returns the original choice. Indeed $p'\equiv-(p+x)$ and $q'\equiv-(q+y)$ modulo $kn$, with $u,v$ unchanged. Negating the four west indices and reversing their order gives $(p'+u,q'+v,q',p')$, the new east row. The east formula depends only on $R,L$, so $W_k=E_k$.

### South

The same mirror-pair differences, $A-D$ and $B-C$ in terms of indices, recover $`x,y\in\{1,2\}`$ modulo $kn$. These residues are distinct for $kn\ge2$. The last two indices recover the opening pair. For RR there are $R^2$ choices of starting indices. For RL the lists `ABb` and `ABab` contribute $RL/2+RL/4$. For LR the lists `AaB` and `AbaB` give the same total. For LL the lists `Ab` and `AaBb` give $L^2/2+L^2/4$. Each choice gives $k$ distinct outputs. This proves the stated formulas. ∎

## Sources and contributions

The earlier recurrence and symmetry arguments are due to the work described by [Gale, Propp, Sutherland and Troubetzkoy, *Further Travels with My Ant* (1995), §§3–4](https://arxiv.org/abs/math/9501233). We thank [rayhandestian’s *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/docs/mirror.md) for the mirror analysis, the corner observable and the experimental puzzle. The [original counting code](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/mirror.py#L78-L87) credits Claude Opus 5.6 for the mirror count. The present paper uses [*Exact lap repetition for generalised Langton’s ants with even runs*](https://github.com/lcww1/turmite-lean/blob/7fc924cd2b7edd14c0101406b1a720e28bfaca93/studies/even-dilation/THEOREM.md) from Liam Welsh’s TurmiteLean programme.

Codex developed the companion argument, prepared the Lean formalisation and wrote the manuscript for Liam Welsh’s TurmiteLean programme. Claude Code and Google Gemini independently reviewed the preliminary argument and Draft 2. Liam Welsh reviewed Draft 2 and approved it for publication on 31 December 2026. [Review record](README.md#review-and-approval)
