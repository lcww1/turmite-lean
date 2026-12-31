# What the mirror redraw remembers

**TurmiteLean research note · 31 December 2026**

## Abstract

Two ants can turn according to different instructions, read different colours on almost 40% of their moves, and still take exactly the same path. We classify the path laws of the randomised mirror walk introduced in *slow-ants*. For nonconstant rules with even cyclic runs, the law of the positions and headings from blank is determined exactly by the fraction of right turns and one of three initial classes. Lean verifies the pathwise coupling and equality of finite pose histories with multiplicities in a reduced sampling model. A separate argument using square-lattice percolation shows that every lap ends almost surely. For an aligned balanced rule every odd-numbered lap nonetheless has infinite mean length. We test the coupling on two ten-letter rules and separately obtain complete corner catalogues for their deterministic ants.

## 1. Two experiments that look alike

Take the rules `RRRRLLLLLL` and `RRLLRRLLLL`. The first has runs of four and six. The second has runs of two, two, two and four. Both give four right turns per ten letters. On an initially blank grid the ordinary ants disagree on their third turn. In the mirror experiment we can arrange that they agree forever.

The distinction matters for a question raised in the [31 December update to *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/ed18b385fee8495b467977a8d4aef97cc1b038a5/docs/mirror.md#L326-L444). There, five pairs of randomised walks took the same steps when given common random numbers. Each longer rule was formed by repeating every letter of its partner. For the ordinary ant such a dilation repeats each lap several times, as proved in our [earlier study](https://github.com/lcww1/turmite-lean/blob/7fc924cd2b7edd14c0101406b1a720e28bfaca93/studies/even-dilation/THEOREM.md). Here the two randomised walkers agree at the **same physical time**. Their rules need not be dilations of one another.

We first give the model and theorem. Sections 3 and 4 prove the coupling. Section 5 concerns the length of a lap. Section 6 compares the two experiments. Section 7 identifies precisely what Lean checks.

## 2. The model and classification

Use the infinite square lattice, with north increasing the second coordinate. The head starts in cell $(0,0)$ facing north. Every cell holds a colour, an index into a word $w$ of length $n$. All indices start at zero. An ordinary move reads the letter, turns left or right through a right angle, increases the index by one modulo $n$ and advances one cell. A pose consists of the cell and incoming heading. A lap begins at the initial pose, called home, and ends on the next arrival there. The landing move belongs to the lap just completed.

We require both letters, with every cyclic run of identical letters of even length. The word is **aligned** if indices 0 and 1 agree, 2 and 3 agree, and so on. Otherwise the pairs straddle the starting index. Call this the **shifted** case. Moving the last letter to the front and adding one to all colour indices, modulo $n$, then gives aligned coordinates. The blank board in those coordinates is uniformly one. A rotation of coordinates does not alter a turn.

### How the redraw works

The two flags of colour $i$ are the parities of the numbers of L and R among the first $i$ letters. Equal flags define a class. Complementing either flag everywhere, as in [the source implementation](https://github.com/rayhandestian/slow-ants/blob/ed18b385fee8495b467977a8d4aef97cc1b038a5/slow.py), leaves the partition intact. Rotation translates each parity by a fixed bit because both letter totals are even.

Reflect the cell $(x,y)$ to $(x,-1-y)$. At the first read of either member of a reflected pair during a lap, draw uniformly from the current cell's class. Write the chosen index to **both** cells and stamp the pair. Then take the ordinary move, including the increment of just the cell read. Later reads of the pair in that lap use the stored indices. Clear all stamps upon landing home. Fresh draws use independent randomness.

In aligned coordinates an even index has passed only whole pairs. Both flags are zero. An odd index has passed one extra letter, the very letter it will read again. There are precisely three classes.

| Class | Indices in aligned coordinates | Turn after redraw |
|---|---|---|
| Free | All even indices | R with probability $p$, otherwise L |
| Locked R | Odd indices carrying R | R |
| Locked L | Odd indices carrying L | L |

Here $p$ is the number of R letters divided by $n$. Exactly half the R letters are in the free class, as are half the L letters. Locking fixes a turn. Several indices may still be available.

**Theorem 1.** Two such mirror redraws from blank have the same probability law on the entire sequence of poses if and only if they have the same $p$ and the same initial class. The initial class is free for aligned words. For shifted words it is locked to the first letter. With these parameters equal there is a coupling in which the poses agree at every step.

For example, `RLLR` starts locked R. Its double `RRLLLLRR` starts free. The former must turn east first, while the latter can turn west. For a class of size $s$, a rank $u$ between zero inclusive and one exclusive selects position $\lfloor us\rfloor$ in its zero-based list. In ascending index order $u=3/8$ produces exactly this disagreement. All five pairs in the [published redraw tests](https://github.com/rayhandestian/slow-ants/blob/ed18b385fee8495b467977a8d4aef97cc1b038a5/tests/test_mirror.py) are aligned. The shifted pair occurs in a separate deterministic comparison.

## 3. Why a locked cell cannot be read twice

The difficulty is that an odd index becomes even after a move. A second read in the same lap could then reveal information about the order of the letters. We prove that this second read is impossible.

### A certificate on the grid

Orient each side according to the checkerboard rule. Cells with even coordinate sum are entered vertically, the others horizontally. Freeze the turn in every cell. Its two incoming sides are paired bijectively to the two outgoing sides, so each directed side has a unique successor and predecessor. A contour follows these successors.

A certificate assigns a bit to each side. Paired sides have the same bit. The sum modulo two of the two entry bits is the colour parity in aligned coordinates. The [certificate lemmas of the dilation paper](https://github.com/lcww1/turmite-lean/blob/7fc924cd2b7edd14c0101406b1a720e28bfaca93/studies/even-dilation/THEOREM.md#3-proof) give the following facts.

* A constant board has a certificate. The all-even board permits zero labels. For a uniform odd board the contours are four-step circuits about grid corners. Label a circuit about $(a+1/2,b+1/2)$ by the parity of $a$. Opposite corners in a cell have opposite labels. There is no finite-support requirement on the labels.
* On a board constant outside finitely many cells, the home contour closes. Before closing it uses any directed side at most once. An infinite simple path would reach a cell whose entire three-by-three neighbourhood has the exterior turn. Four successive equal turns there would repeat a side, contradicting simplicity.
* A cell visited twice by this contour starts even. Its two entries have the same label since the label is constant along the contour. Consequently both reads make the same turn. On completing the contour, incrementing each colour by its visit count and flipping the bits along the contour gives a new certificate.

**Lemma 1.** Replacing a colour by any member of its class preserves the same certificate. At a locked cell the parity and the pairing stay unchanged. At a free cell the entry bits agree, and therefore all four incident bits agree. Either pairing works. ∎

### A finite witness for a moving walk

At any finite time in a lap take its opening board and apply all the redraws revealed so far to their respective pairs, without including any increments. Call the result the revised opening. It is symmetric, certified and constant outside a finite set, provided the original opening was. The actual colour of a cell is its revised opening value plus its visit count so far, modulo $n$.

**Lemma 2.** The moves so far form a prefix of the frozen home contour of the revised opening. At a return the actual board is symmetric and certified. These assertions hold for every choice within the allowed classes.

**Proof.** Begin with the empty prefix. A fresh replacement affects two cells, neither previously read. Following the revised contour therefore reproduces every earlier step, including the current arrival. It cannot create an earlier home return. If the present cell has no previous read, its actual colour equals the revised opening value. This includes a cell stamped by a read of its partner. If it already has one read, the present entry is the second distinct entry on the same contour. Its opening is even, so the increment did not change its turn. A third entry before closure would repeat a side. This proves the prefix claim by induction.

If the next move lands home, the contour is complete. All stamps are cleared before the next read. Reflection across the line between the two rows, together with reversal of traversal, preserves the turns and fixes the home crossing. It pairs the visits to every cell with those to its reflection. Thus adding the visits preserves symmetry. The certificate update applies to the revised opening and gives the certificate for the next lap. Induction starts at the uniform board. ∎

In particular, a locked cell cannot have a second read in that lap. This reasoning applies at **every finite time**, even on an infinite path. The finite witness used at one time may change at the next.

## 4. What survives a return

For a touched pair the only information needed about its drawn free index is its turn. One may recover the opening class at the next return by the following table.

| Opening class | Reads per cell | Next class |
|---|---:|---|
| Any | 0 | Unchanged |
| Free | 1 | Locked to the chosen turn |
| Free | 2 | Free |
| Locked | 1 | Free |
| Locked | 2 | Impossible by Lemma 2 |

**Proof of Theorem 1.** Start with the same class field and pose. At a fresh free pair share a turn, R with probability $p$, and then choose uniformly among the free indices carrying that turn in each word. Every free index has the prescribed uniform marginal. At a locked pair choose any uniform index within the locked class in each word. The two walkers use the same turn even on a second read by Lemma 2. At each step the poses and visit counts agree, so the next fresh draw occurs in both walks at once. The table gives matching classes at every completed return. The same induction on finite prefixes proves agreement without assuming any return. Equality of all finite pose laws gives equality of the process laws.

Conversely the first turn is random, with right probability strictly between zero and one, exactly when the start is free. This identifies $p$ in that case. A deterministic first turn identifies the locked class. On a uniform locked board the first lap is a four-step circuit, and the origin is then free. Its next turn, on move five, identifies $p$. ∎

### Sharing a rank

For a dilation that repeats each letter $k$ times with $k$ a positive integer, the ordered list of free turns of an aligned word repeats each original free turn $k$ times. A zero-based slot $j$ in the new list projects to $\lfloor j/k\rfloor$ in the original. The same uniform rank in the two lists therefore works. For unrelated words use lists sorted by turn, or share the turn first. For a shifted word an odd multiplier preserves the initial class and an even one makes the blank colour free.

Equality of the mathematical laws does not imply identical files from two executions with the same seed. The [Python reference](https://github.com/rayhandestian/slow-ants/blob/ed18b385fee8495b467977a8d4aef97cc1b038a5/mirror.py) draws once per fresh pair, even when the colour class is a singleton, meaning that it contains only one index. The [C program](https://github.com/rayhandestian/slow-ants/blob/ed18b385fee8495b467977a8d4aef97cc1b038a5/mirror.c) skips singleton draws and reduces a 64-bit integer modulo the class size. It may consume the stream differently and introduce a small remainder bias. Theorem 1 concerns ideal uniform draws. Its scope is positions and headings. The full index process can distinguish the rules.

## 5. Finite laps with infinite mean length

A [second experiment in *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/ed18b385fee8495b467977a8d4aef97cc1b038a5/docs/mirror.md#L500-L548) stopped several balanced redraws at the edge of a large board. What happens if the board has no edge?

**Theorem 2.** For every rule in Section 2, with any right-turn fraction strictly between zero and one, every lap of the ideal redraw from blank is finite with probability one. For an aligned word with $p=1/2$, the expected length of each odd-numbered lap is infinite, with the first lap numbered one.

The two conclusions concern different quantities. One gives the probability that a lap ends. The other concerns the average of its length over random choices.

### The upper half of a lap

At the start of a lap, condition on any finite history through the preceding return, or use the initial board for lap one. Such finite histories form a countable set. For every free mirror pair, preassign a fresh independent turn to its upper cell, in rows $y\ge0$, and use it also for its lower partner. Keep locked turns fixed. Revealing a pair only on first use has the same law. Lemma 2 identifies every finite prefix with the static path in this field, since choices at unrevealed cells cannot affect any previous step.

Cut the grid along the mirror line. Call the cut ends in the upper half-plane ports, numbered by the integer column of their cell. The directed path enters the upper half at an even port and exits at an odd port. An upper path from port zero that reaches another port finishes the upper half of the lap. The reflected lower tiles send it back in reverse order to the initial pose. Indeed reflection exchanges checkerboard parities, and reversing the reflected path cancels the change of handedness. This is also the [half-lap symmetry](https://github.com/lcww1/turmite-lean/blob/83d472277e4ecb61c9307509a11e86cff4e693a8/studies/corner-counts/PAPER.md#2-a-catalogue-from-two-cells) used in the corner paper.

### Closing the upper path

First consider independent turns on the full plane. Draw the two quarter-turn arcs in each cell between side midpoints. Colour a grid corner by the parity of the sum of its two half-integer coordinates. In a cell with even coordinate sum, right turns pair the south side with the east and the north side with the west. In an odd cell, they pair the west with the south and the east with the north. Both patterns route the arcs around the even corners and leave a passage between the odd corners. A left turn does the reverse. The two possible diagonals are edges of dual square lattices rotated by 45 degrees. Thus the odd lattice has independent open bonds of probability $p$ and the even lattice has independent open bonds of probability $1-p$. The two lattices are coupled to one another.

![The two tile pairings and their open diagonals](tiles.svg)

*Figure 1. At the origin the head enters from below. Dark arcs show the two frozen pairings within a tile. On the neighbouring checkerboard parity the incoming sides are horizontal and the role of the diagonals follows the same corner colours.*

Along any one curve, the adjacent corners of one parity remain in a single open cluster on their lattice. At the next tile they either stay the same corner or are joined by the open diagonal. This holds on both sides of the curve. Each corner belongs to just four tiles. An infinite path would visit infinitely many tiles and hence require an infinite cluster on each lattice. One of the two bond probabilities is at most $1/2$. By [Harris's nonpercolation theorem and monotonicity](https://arxiv.org/abs/math/0410359), such a cluster almost surely does not exist. This is the usual loop construction, described at the fair point by [Romik, §1](https://arxiv.org/pdf/1303.6341#page=3).

For an aligned word, only finitely many upper cells can be locked after a finite history. Extend the independent upper draws by **independent auxiliary lower tiles**. This extension is used only to prove that paths in the upper half reach a port. Replacing the finitely many upper locked tiles by their prescribed pairings breaks and rejoins only finitely many finite loops. All loops remain finite. Cutting along the mirror line now pairs every upper port with a distinct partner on a finite arc. Restore the actual reflected lower field to complete the lap.

For a shifted word, including a shifted balanced word, the first lap always takes four moves. The exterior after any finite history is still uniformly locked. The full mirrored field is constant outside finitely many cells, so closure is deterministic. In either case the conditional probability of completing the next lap is one on histories where the preceding laps have completed. Induction and a countable intersection give the first conclusion.

### A parity argument for the mean

On the first aligned balanced lap, the undirected pairings in the upper tiles are independent fair choices. The side pairing that corresponds to R alternates with the checkerboard, while R always surrounds even corners. At balance the two undirected pairings are equally likely, so their law is invariant under translation by **one** column. Write $M(i)$ for the partner of port $i$ and $X_j$ for the number of matched pairs with one endpoint at or left of $j$ and the other strictly to its right. Each pair is counted once, regardless of how the arc travels.

Suppose $\mathbb E|M(0)|$ were finite. Stationarity and summation of nonnegative terms give

$$
 \mathbb E X_0
 =\sum_{i\ge0}\Pr(M(-i)>0)
 =\sum_{i\ge0}\Pr(M(0)>i)
 \le \mathbb E|M(0)|.
$$

Almost surely every $X_j$ would then be finite. Moving the cut by one port changes its count by exactly one in absolute value. One matching edge starts or ends there. So the parity of $X_0$ is invariant under a two-column shift and flips under a one-column shift.

![Matched ports and two neighbouring cuts](ports.svg)

*Figure 2. An example of the matching, drawn schematically. The cut after port zero separates the endpoints of two pairs. After port one it separates just one. Only the endpoints matter.*

This is impossible. The field of independent columns is mixing under a two-column shift, since events depending on finitely many columns become independent when separated, and these events approximate every measurable event. In particular the parity, a measurable function of the field, must be almost surely constant. But a one-column shift preserves the law and exchanges the two parities. This proves that the expected span is infinite. The upper path must cover at least the horizontal distance between its ports. Reflection gives a lap length of at least $2|M(0)|$. The argument is related to the parity obstruction in [Holroyd, Pemantle, Peres and Schramm, *Poisson Matching*, remark following Lemma 11](https://arxiv.org/pdf/0712.1867#page=18). Here the boundary ports are fixed integers.

Finally suppose the class field is entirely free. If the first two turns agree, the upper path takes two steps and the reflected half closes a four-step lap. The four cells visited once are now locked to those turns. The next lap follows exactly the same circuit, leaving the whole field free again. This two-lap event has probability $1/2$ at balance. Repeating it $m$ times has probability $2^{-m}$. All stamps have now been cleared. Since every cell is free, the first read of each pair overwrites its old even indices with a new independent draw. Conditional on this event, lap $2m+1$ therefore has exactly the first-lap law. Its conditional mean is infinite on an event of positive probability, so its unconditional mean is infinite. ∎

We make no claim about the unconditional mean of even-numbered laps, a tail exponent or limiting return frequencies. The argument does not predict the same behaviour for the ordinary deterministic ant.

## 6. The ten-letter comparison

The two examples in §1 put the same probability $2/5$ on R. The pair words are `RRLLL` and `RLRLL`. Neither has all runs even. The first ten-letter word has no run of length two and its run lengths have greatest common divisor two. A dilation by a factor greater than one of a shorter even-run word would make that divisor at least four. It addresses a case specifically left untested in the *slow-ants* update.

### Redraws

We ran the two literal redraws for one million moves per seed. On a fresh pair we sorted each class by turn, breaking ties by increasing index, and used the same pseudorandom integer rank in both lists. Both rules have the same class sizes. Every turn was compared, so equality of all poses follows from their common start. We counted unequal pre-move indices **after** any redraw and **before** the increment.

| Seed | Completed laps | Distinct cells read | Unequal indices | Unequal poses |
|---:|---:|---:|---:|---:|
| 3 | 72,818 | 1,222 | 399,132 | 0 |
| 4 | 72,670 | 1,046 | 399,582 | 0 |

A further check used all 44 nonconstant even-run spellings of lengths four, six and eight. For two streams of 12,000 moves each the literal and three-class simulations agreed in all 88 comparisons. The 22 aligned words were also compared with their doubles and triples in ascending class order, giving 88 more matching pairs. These tests exercise the implementation. They do not estimate a limiting distribution.

### Ordinary ants

We separately ran each ordinary ant for a billion moves. For comparison with *slow-ants*, count the fraction of moves beginning at one of four poses around the south-east corner of the starting cell. These are north at the origin, east at $(1,0)$, south at $(1,-1)$ and west at $(0,-1)$. Only the north pose is a return. A corner record gives the pose and the four pre-move indices in clockwise order from the origin.

| Rule | Four-pose fraction | Cells read | First completed return with all 193 signatures |
|---|---:|---:|---:|
| `RRRRLLLLLL` | 0.134008458 | 4,912 | 1,909,260 |
| `RRLLRRLLLL` | 0.134003169 | 4,696 | 2,930,896 |

The [corner paper](https://github.com/lcww1/turmite-lean/blob/83d472277e4ecb61c9307509a11e86cff4e693a8/studies/corner-counts/PAPER.md) describes each lap locally by the two upper opening colours and the ordered entries at those cells. This is its signature. We recovered the signatures from consecutive returns. A second program on a sparse grid recorded the entry lists directly and checked set equality with each predicted catalogue. It also walked each longer spelling directly.

| Multiplier | Records for either rule | North, east, south, west | Last new time, first rule | Last new time, second rule |
|---:|---:|---|---:|---:|
| 1 | 331 | 100, 76, 79, 76 | 1,909,246 | 2,930,886 |
| 2 | 800 | 272, 185, 158, 185 | 3,818,506 | 5,861,782 |
| 3 | 1,245 | 444, 282, 237, 282 | 5,727,766 | 8,792,678 |

The times are zero-based. For the ordinary ants, the two finite coverage checks supply the hypothesis of [the corner paper’s Theorem 2, §3](https://github.com/lcww1/turmite-lean/blob/83d472277e4ecb61c9307509a11e86cff4e693a8/studies/corner-counts/PAPER.md#a-finite-criterion-for-all-future-times). Applying [that paper’s appendix](https://github.com/lcww1/turmite-lean/blob/83d472277e4ecb61c9307509a11e86cff4e693a8/studies/corner-counts/PAPER.md#appendix-counting-the-overlaps) to the resulting catalogue gives the following count for either rule and every positive integer multiplier.

$$
 C(k)=475k-144-6\mathbf 1_{2\mid k}-36\mathbf 1_{3\mid k}.
$$

The indicators are one when the divisor divides $k$ and zero otherwise. Substituting four R and six L gives base counts of 100 north, 76 each east and west, and 79 south. The further linear terms contribute $(78+33+33)(k-1)$. The three direct walks for each rule check the first three values. It is a computer-assisted consequence, with no new Lean certificate for these two length-ten walks. Complete support in the first example shows that a run of length two is unnecessary for full corner coverage in this instance. The near equality of the four-pose fractions at one billion moves leaves the question of limiting frequencies open.

## 7. Verification and scope

The companion project uses Lean 4.34.1 and the literal TurmiteLean walker. Its word parameter stores one letter per pair. Start colour zero gives an aligned blank word and start colour one gives the shifted representation. In the source files under `project/Redraw` the main results are as follows.

| File | Checked conclusion |
|---|---|
| `Model.lean` | `tick_physical` identifies the move after preparation with the original physical step |
| `Prefix.lean` | `prepare_visible` proves the two-cell overwrite. `walk_good`, `no_locked_repeat` and `at_return` prove the finite witness, repeat restriction and symmetric certified returns |
| `Sync.lean` | `coupled` and `pose_and_classes` give equal poses, draw counts and visible classes under matched free turns, for arbitrary finite time |
| `Flags.lean` | `flag_partition` proves equivalence with the two cyclic prefix flags. `dilation_poses` proves the ordered-slot coupling for aligned dilations |
| `Law.lean` | `same_histories` proves equality with multiplicities of the finite pose ensembles. `phase_obstruction` checks the first-step counterexample |

For the finite ensemble proof, give every pair slot in each word as many tickets as there are pairs in the other word. Equal right-turn proportions make the two turn lists permutations of one another. Enumerate streams of $t$ tickets with multiplicity. At most $t$ draws are used in $t$ steps. The reduced sampler takes a representative index carrying the ticket's turn at free sites and keeps the old index at locked sites. A ticket used by a locked class is consumed even though its turn is ignored. With pair-list lengths $b$ and $c$, Lean checks that either ensemble has $(bc)^t$ histories counted with multiplicity. The lemmas `used_le` and `stream_length` bound consumption and fix the stream length. For any valid finite turn stream, `actual_history` proves that choosing other legal representatives of those turns gives the same poses through step $t$. The unused fallback at the end of the stream is immaterial. Lean proves that the resulting lists of pose histories are permutations. The proof treats the enumeration symbolically. The million-step experiments each used one stream per seed.

The rotation of the source sampler into aligned coordinates and the accompanying translation of the flags, the probability calculation for uniform choices within classes, the passage to infinite process laws, the converse by the first and fifth moves, and the percolation and infinite-mean arguments are paper proofs. The numerical tables have independent replay scripts. The project does not verify the pseudorandom generators or a conjecture about the deterministic ant sampling the mirror distribution.

## Sources and contributions

We thank [rayhandestian's *slow-ants*](https://github.com/rayhandestian/slow-ants) for the mirror redraw, the matched-choice experiment and the question about balanced excursions. The underlying recurrence and symmetry work goes back to [Gale, Propp, Sutherland and Troubetzkoy](https://arxiv.org/abs/math/9501233). The certificate, dilation and corner results used above belong to Liam Welsh's [TurmiteLean programme](https://github.com/lcww1/turmite-lean).

Codex developed the arguments, wrote the manuscript and Lean files and ran the experiments for Liam Welsh. Claude Code and Google Gemini independently advised on the research direction and reviewed the manuscript. Google Gemini suggested the two-lap reset used to extend the mean result. Codex revised the proofs and exposition following their reviews. Liam Welsh reviewed the illustrated first draft and approved it for publication on 31 December 2026. [Review record](README.md#review-and-approval)
