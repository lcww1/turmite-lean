# What the doubled ant remembers

**Reconstruction and exact counting for even dilations · TurmiteLean · 31 December 2026 · Human review by Liam Welsh**

## Abstract

Watch an ant at the four cells around its starting corner. Suppose we know its turn word but have lost the order of the observations. We prove that the north and south records of the doubled walk determine the set of lap signatures of the original walk. With finite multiplicities they recover the full histogram. Either way we can reconstruct the corresponding records at every dilation. We then show that four counts determine the number of distinct records at every positive multiplier. The same four-count rule works separately for each heading and each positive multiplicity. Both results apply to incomplete catalogues and to shifted starting phases.

## 1. A question about lost information

The base rule `RRRRLLLL` returns to the origin facing north for the 330th time at exactly move 5,000. For each positive integer $k$, replace each letter by $k$ consecutive copies of itself and watch the first $5{,}000k$ moves. Count the distinct corner records as defined below.

| Multiplier | 1 | 2 | 3 | 5 | 12 | 17 |
|---|---:|---:|---:|---:|---:|---:|
| Distinct records | 115 | 247 | 373 | 643 | 1,561 | 2,227 |

The first four counts determine the last two. There is a second way to predict them. Take the observations at multiplier two, throw away the east and west records, discard the order of everything that is left and remove duplicates. Those data alone suffice. Keep duplicates instead and we can predict how often each record occurs.

The [mirror redraw paper](https://github.com/lcww1/turmite-lean/blob/16218515e6b8b1751f1eeb7dc305f1c4c11ea00d/studies/mirror-redraw/PAPER.md) asked which features of a rule survive randomisation. Here the ant is the **ordinary deterministic ant**, with no redraws. What survives when an observer forgets time?

### Conventions

A cell initially holds index zero. The ant turns according to the indexed letter L or R, increments that index modulo the word length, and moves one unit. North increases the second coordinate. A lap runs from the pose at the origin facing north to the next occurrence of that pose. Our known base word $w$ has even length $n\ge 2$ and even cyclic runs, including the constant words of even length. The dilation repeats letters individually.

The four cells in clockwise order are $A=(0,0)$, $B=(1,0)$, $C=(1,-1)$ and $D=(0,-1)$. We observe the ant at A facing north, B facing east, C facing south or D facing west. A record consists of the heading and the four indices in that fixed order, immediately **before** the move. With $T$ a completed base return, the observation window is

$$
0\le t<kT.
$$

The landing at $kT$ would add the opening of the next lap. We exclude it even if its record has been seen before.

We work in pair-aligned coordinates. If letters 0 and 1, 2 and 3, and so on agree, no correction is needed. Otherwise move the last base letter to the front and add $k$ modulo $kn$ to every observed colour. The aligned base then begins at index one. For this shifted case, add 2 modulo $2n$ before decoding the doubled records. To report reconstructed records at multiplier $k$, subtract $k$ modulo $kn$. All rotations use the known spelling of the word.

## 2. A lap in four integers

We use the [lap repetition theorem](https://github.com/lcww1/turmite-lean/blob/7fc924cd2b7edd14c0101406b1a720e28bfaca93/studies/even-dilation/THEOREM.md) and the [corner catalogue and row formula](https://github.com/lcww1/turmite-lean/blob/83d472277e4ecb61c9307509a11e86cff4e693a8/studies/corner-counts/PAPER.md#2-a-catalogue-from-two-cells). Each base lap becomes a block of $k$ consecutive copies of that lap. These copies cover the entire walk because the base returns infinitely often. The shifted case is covered too. In the earlier Lean proofs, `blank_is_ant` gives the offset conversion and `uniform_start` makes the uniform board of index one admissible. It is symmetric under reflection, as required by `upperStart` in the corner catalogue. Every designated pose occurs at most once per copy. Reflection reverses the second half of a lap, and the four opening indices have the form $(i,j,j,i)$.

In the upper half write `A` for entry into A facing north, `a` for entry facing south, `B` for entry into B facing east and `b` for entry facing west. Put $x$ equal to the number of entries into A and $y$ equal to the number into B. The following is the earlier catalogue, with the counts made explicit.

| Turns at indices $i,j$ | Ordered entries and counts $(x,y)$ |
|---|---|
| RR | `AB` (1,1) |
| RL | `AB` (1,1), `ABa` (2,1), `ABb` (1,2), `ABab` (2,2) |
| LR | `A` (1,0), `AaB` (2,1), `AbaB` (2,2) |
| LL | `A` (1,0), `AaB` (2,1), `Ab` (1,1), `AaBb` (2,2) |

A double visit requires an even opening index in that cell. For `Ab` the two indices have the same parity. A **valid signature** satisfies the table and these restrictions. Within each row the count pairs are distinct. Given $w,i,j$, the counts therefore determine the ordered entries. We may use $(i,j,x,y)$ as the signature without forgetting the order *within* a lap.

For copy $m$ with $0\le m\lt k$ write $p=ki+mx$ and $q=kj+my$. If `B` occurs, let $u,v$ count the entries into A and B strictly before it. Read the following four-tuples modulo $kn$.

| Heading | When present | Record indices |
|---|---|---|
| N | Always | $(p,q,q,p)$ |
| E | `B` occurs | $(p+u,q+v,q,p)$ |
| S | `B` turns right or `b` turns left | $(p+x,q+y,q,p)$ |
| W | `B` occurs | $(p+x,q+y,q+y-v,p+x-u)$ |

The opening coordinates $p,q$ themselves never wrap. A coordinate advancing by two starts even, at most $n-2$. Thus even its last copy starts below $kn$. The same bound for increments zero and one follows from $i,j\le n-1$.

## 3. The decoder

**Theorem 1.** For a known base word, the unordered north and south rows generated at multiplier two by any set of valid signatures determine that set uniquely. For any finite histogram of valid signatures, the generated row multiplicities determine the original histogram. In either case the decoded data determine the corresponding records at every positive multiplier.

**Consequence for the walk.** At any completed base return $T$, use the doubled records on $[0,2T)$ to recover the signatures on $[0,T)$, with their multiplicities if available. Taking the union over all laps gives the same statement for the all-time sets.

**Proof.** Use the row catalogue in §2, with the offset correction in §1 for shifted spellings. Throughout the decoder, represent doubled indices by integers from 0 to $2n-1$. Each signature contributes two north openings. Their first two coordinates are $(2i,2j)$ and $(2i+x,2j+y)$. Set aside any north row in which both are even. Every other north row belongs to the second copy. The following tests recover the increments.

| Parities of $p,q$ | Recovered $(x,y)$ |
|---|---|
| Odd, odd | (1,1) |
| Even, odd | (2,1) |
| Odd, even | (1,2) if the letter of the aligned word at $\lfloor p/2\rfloor$ is R, otherwise (1,0) |

In the last case $x=1$, so the letter tested is exactly the opening turn at A. If it is R the next entry is `B`, and the even value of $y$ is positive. If it is L, `B` cannot occur because A has no second visit. Entry `b` alone would give an odd count. Thus $y=0$. Recover $i=(p-x)/2$ and $j=(q-y)/2$. No selected row causes a negative subtraction.

Only $(2,2)$ remains. Both `B` and `b` occur. The turn is frozen across those two entries, so exactly one exit goes south into C. That crossing ends the upper half, with all visits to A and B finished and neither lower cell read. Select a south row $(a,b,c,d)$ precisely when

$$
a-d\equiv b-c\equiv 2\pmod{2n},
\qquad c\equiv d\equiv0\pmod4.
$$

Since $n$ is even, 4 divides $2n$, so the divisibility tests are independent of the representatives. The two differences are $x,y$ modulo $2n$. Their possible values 0, 1 and 2 are distinct even at $n=2$. Both opening indices of a double visit are even. Hence the first copy has $d=2i$ and $c=2j$ divisible by four, while in the second they are both two modulo four. Return $(d/2,c/2,2,2)$.

![North and south tests for two signatures with the same opening](decoder.svg)

*Figure 1.* Two valid signatures for RRLL with opening indices 0 and 2. They share their first north row. The outlined row identifies each signature without any knowledge of the other rows in its lap.

Each occurrence of a valid signature has exactly one selected row, and that row identifies its source. Applying the test to a set gives the exact support. Applying it to a multiset gives the histogram. The lap repetition theorem partitions the physical window into exactly these blocks. The same identifying row works whenever the signature appears, which proves the all-time support statement by taking the union over laps. Finally, apply the four-row table to every decoded signature at the desired multiplier. Add the weights of coincident records. ∎

### What if only north is observed?

With finite multiplicities we can dispense with south. At each opening with **both** $i,j$ even, count all north rows beginning with $(2i,2j)$. No second copy can have both coordinates divisible by four. Such a copy would need direction $(2,2)$, whose two coordinates are two modulo four. Subtract the already decoded occurrences at this same opening. The remainder is the count of $(2,2)$. At other openings that direction is forbidden. This subtraction requires finite counts.

North sets alone can lose information. For `RRLL`, take the two valid signatures $(0,2,1,1)$ and $(1,3,1,1)$. Adding $(0,2,2,2)$ contributes the north openings $(0,4)$ and $(2,6)$ at multiplier two. These are already the first openings of the two original signatures. The north set stays the same, while the number of north observations rises from four to six and two south rows appear. This example compares catalogue subsets without asserting that either is an actual blank walk.

### Coverage at just one multiplier

Let $H$ be any subset of a valid catalogue $G$. The doubled record sets generated by $H$ and $G$ are equal precisely when $H=G$. The argument uses only validity, so it applies even to signatures that the ant has never attained. Because the smaller set of records is included in the larger one, equality of their cardinalities suffices. This gives an all-multiplier coverage test. A deficit at a finite cutoff cannot rule out a later discovery.

## 4. Four counts suffice

**Theorem 2.** Fix the base word and any set of valid signatures, independently of $k$. Write $C(k)$ for the number of distinct generated records at multiplier $k$, either for one heading or for all four. There are coefficients $a,b,c,d$ such that for **every** positive integer $k$,

$$
 C(k)=ak+b+c\thinspace \mathbf 1_{2\mid k}+d\thinspace \mathbf 1_{3\mid k}.
$$

For a fixed finite histogram with positive integer weights the same formula holds for the number of records of any given positive multiplicity. In both statements $2a,2b,2c,d$ are integers. An indicator is one when its subscript holds and zero otherwise.

**Proof.** Separate headings and group their rows as follows. North needs only $(p,q)$. At east the final two coordinates in reverse order recover $(p,q)$ and the differences recover $(u,v)$. Here $u$ is 1 or 2 and $v$ is 0 or 1. At south the same final coordinates give $(p,q)$ and the differences recover $(x,y)$, both positive and at most two when this row exists. Each of these two-element ranges remains distinguishable modulo $kn$ even when $kn=2$.

At west negate and reverse the four coordinates modulo $kn$. This is a bijection onto east-form rows with the same $u,v$. Replace the two starting indices by the representatives of $-i-x,-j-y$ modulo $n$ in the range from zero to $n-1$, and replace $m$ by $k-1-m$. For the first coordinate the identity is

$$
 k(-i-x)+(k-1-m)x=-ki-(m+1)x.
$$

The same identity holds for the second coordinate. For fixed $x,y$, applying the transformation twice restores the original starting indices modulo $n$, so no two signatures merge. Because $n$ is even, the transformed starts of double visits are still even. The transformed data need not be legal signatures of the original word. We only use their integral starts, allowed directions and even starts for coordinates advancing by two. These properties ensure that the transformed openings do not wrap.

Within each group divide the two opening coordinates by $k$. A signature now contributes the $k$ distinct points

$$
  (i,j)+t(x,y),\qquad t\in\lbrace 0,1/k,\ldots,(k-1)/k\rbrace.
$$

The geometric segment includes its start and excludes its end. The possible directions are $(1,0),(1,1),(1,2),(2,1),(2,2)$. It remains to count intersections of finite nonempty families of these sampled segments.

### Parallel segments

For equal directions a displacement along the line between two integral starts is an integral multiple of the direction. For $(2,2)$ this uses evenness of both starts. Thus such segments coincide or are disjoint. The only unequal parallel directions are $(1,1)$ and $(2,2)$. A unit segment can overlap just the first or just the second half of the long segment. In the first half the common samples solve $2m=m'$ and in the second $2m=k+m'$, with $0\le m,m'\lt k$. Their counts are $\lceil k/2\rceil$ and $\lfloor k/2\rfloor$, respectively. These are linear combinations of $k$, one and the even indicator with half-integer coefficients. An intersection demanding both halves is empty.

### Nonparallel intersections

A family containing two nonparallel directions has at most one common point. Membership in the half-open segments is independent of $k$. Given a common point, write its parameter on segment $i$ as $t_i$. Taking a determinant with any nonparallel direction $d_j$ shows that $t_i\det(d_i,d_j)$ is an integer because the starts are integral. Thus the reduced denominator of $t_i$ divides that nonzero determinant. Each segment has a nonparallel partner in the family, since it cannot be parallel to both of the chosen directions. The common point is sampled by every segment exactly when each $kt_i$ is an integer, or equivalently when each reduced denominator divides $k$.

![Two segments with a common point at thirds and two overlapping diagonals](intersections.svg)

*Figure 2.* On the left the two segments meet at $(2/3,10/3)$. On the right the two diagonals are separated vertically for clarity. Their common samples lie at parameters 0, 2/5 and 4/5 on the unit segment when the multiplier is five. Filled dots denote included samples and open circles denote excluded ends.

The only nonzero absolute determinants are 1, 2 and 3. The value 3 occurs only between $(1,2)$ and $(2,1)$. If any parameter has denominator 3, every direction nonparallel to its own must be the other member of that pair. Each of these directions has only itself as a parallel direction in the list. All denominators then divide 3. Otherwise every denominator divides 2. The least common denominator can therefore be 1, 2 or 3. A separate correction for multiples of six never arises. The intersection contributes zero, a constant one, or a single divisibility indicator.

### From intersections to counts

Apply inclusion and exclusion within each group. For multiplicities, first count the points covered by *exactly* a specified nonempty subset of the signatures. Take their intersection and exclude every remaining signature by inclusion and exclusion. Every point in the resulting part has weight equal to the sum of the specified weights, because each signature gives distinct samples within this group. Sum the parts of the desired positive weight, then sum the disjoint groups. Equivalently, one can handle any test on the list of signatures covering a record. To add a signature, first count as if it were absent. On its sample set subtract the count under that assumption and add the count with it present. Repeating the procedure reduces the test to intersection counts. Outside all the sample sets a test for a positive multiplicity or for membership fails, so the size of the ambient grid is never needed.

Both arguments use only integer linear combinations of nonempty intersection counts. This proves the formula and the coefficient bounds. ∎

### South has no collisions

There is a useful special case. Each south record tells us its own direction $(x,y)$ from the two modular differences. Within that direction the parallel argument shows that different valid starts have disjoint samples. The same start and direction give the same signature. Thus each signature with a south crossing contributes exactly $k$ distinct south rows, each with its original weight. Even after restricting to one positive multiplicity the south count is exactly $k$ times the count at one. For the complete `RRLL` catalogue this gives $13k$.

### Why half-integers matter

Take just the two valid signatures in Figure 1. Their north record sets have $k$ members each and share $\lceil k/2\rceil$. Their union has size

$$
 2k-\lceil k/2\rceil=\tfrac32 k-\tfrac12+\tfrac12\thinspace \mathbf 1_{2\mid k}.
$$

This example concerns a subset of the catalogue. It makes no assertion that these two signatures occur alone in a blank walk.

## 5. Recovering the formula

Since neither 1 nor 5 is divisible by 2 or 3, we obtain

$$
\begin{aligned}
 a&=(C(5)-C(1))/4,& b&=C(1)-a,\\
 c&=C(2)-2a-b,&d&=C(3)-3a-b .
\end{aligned}
$$

For the 5,000-move example this gives $132k-17-6\thinspace \mathbf 1_{3\mid k}$. At multiplier 12 it gives $1{,}584-17-6=1{,}561$. The all-time count for the same rule follows by applying the published `RRLL` formula at $2k$. It is $152k-22-6\thinspace \mathbf 1_{3\mid k}$. The 330 completed laps cover only 50 signatures, and extending those same laps to more multipliers cannot reveal any additional signature.

### The doubled walk as a check on the catalogue

We used the earlier reported return times and independently walked both the base and its double. We decoded the double before comparing its histogram with the direct base histogram. In all five cases the decoded support equals the full legal catalogue. Both decoding methods recovered the exact frequencies.

| Base | Base return $T$ | Completed laps | Signatures | Distinct records at two |
|---|---:|---:|---:|---:|
| `RRLL` | 14,512 | 572 | 29 | 130 |
| `RRRRLL` | 14,840 | 1,550 | 57 | 296 |
| `RRLLLL` | 2,692,196 | 274,069 | 72 | 284 |
| `RRRRLLLLLL` | 1,909,260 | 138,425 | 193 | 800 |
| `RRLLRRLLLL` | 2,930,896 | 213,670 | 193 | 800 |

For example, the `RRLLLL` catalogue gives 116, 284, 444 and 796 at multipliers 1, 2, 3 and 5. Its formula is $170k-54-2\thinspace \mathbf 1_{2\mid k}-12\thinspace \mathbf 1_{3\mid k}$. Coverage in this example remains a computational result. The [earlier proof status](https://github.com/lcww1/turmite-lean/blob/83d472277e4ecb61c9307509a11e86cff4e693a8/studies/corner-counts/PAPER.md#verification-boundary) is unchanged.

## 6. Direct tests

The short-run experiment enumerated all 240 distinct paired spellings and their one-place rotations through length 12, including 114 shifted spellings. For each we chose the last return at or before 5,000 moves. The code uses an unbounded dictionary of visited cells, so indices larger than 15 are represented exactly. It made 3,360 direct comparisons over 129,150,720 moves in the comparison runs, excluding the preliminary searches for a return.

For each of the 14 multipliers we compared the entire histogram obtained from the doubled records with a direct walk of the expanded word. Using only multipliers 1, 2, 3 and 5 we predicted the counts at 4, 6, 7, 8, 9, 10, 11, 12, 13 and 17. The 2,400 held-out comparisons checked each heading and every observed positive multiplicity, including categories with zero records at some multipliers.

We also tested 378 catalogue histograms built from 126 aligned words. Each word contributed the full catalogue with unit weights and two deterministic weighted selections. These tests include subsets without any assumption of dynamical attainability. All checks matched. The finite experiments test the implementation and examples. The general claims rest on the proofs above.

## 7. Verification boundary

The [Lean decoder](Companion/Decoder.lean) uses the published `legal`, `Flags` and `row` definitions. It proves that a valid signature contributes exactly one selected row and that arbitrary permutations preserve the recovered signature multiset. It also verifies the recovery of the three entry flags from the counts and known turns. A separate membership proof covers arbitrary sets. It shows that one doubled north and south record set is contained in another exactly when the same inclusion holds for their valid signatures.

The [sampling proof](Companion/Sampling.lean) verifies the determinant argument for arbitrary families with a common rational point and a nonparallel partner for each direction. It proves the exclusion of a least denominator of six and the four-value inversion. The [counting proof](Companion/Counts.lean) verifies the shared-sample counts for the two diagonal halves. It also proves the passage from intersection counts of the stated form to distinct counts and positive multiplicities, including the coefficient bounds and four-count prediction. The input to this last result is a finite list of candidate records at each multiplier, without duplicates for ordinary cardinalities, and a test for each signature.

The reduction from the physical observation window to row blocks, the north-only subtraction, the west transformation, and the full geometric reduction to the checked intersection cases remain paper arguments. The [short comparisons](checks/coverage.py) and [five longer replays](checks/large.py) are numerical.

The accompanying [RRLL check](verification/North.lean) verifies the legality conditions for the three signatures in the north-only example, equality of north supports, the change from four north observations to six and the difference in the south-entry flags. This check concerns catalogue subsets.

Nanoda independently checked the exported Lean terms for the decoder, sampling and counting results and this example, together with their dependencies. This leaves the paper arguments and computational examples above with their stated scope.

## Sources and contributions

This note builds on Liam Welsh's [TurmiteLean research programme](https://github.com/lcww1/turmite-lean) and the questions raised by [rayhandestian’s *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/ed18b385fee8495b467977a8d4aef97cc1b038a5/docs/mirror.md). Codex developed the manuscript, proofs and checks. Claude Code and Google Gemini independently reviewed the arguments and Draft 1. Their comments prompted the explicit return time, the formulation for arbitrary sets, the north-only counterexample and the example with half-integer coefficients. Liam Welsh reviewed Draft 1.2, including the independent proof check, and approved it for publication on 31 December 2026. [Proofs and replay](README.md) · [Nanoda verification](../mirror-half-plane/verification/README.md)
