# Four steps rule out mean 114 on the LRRRL equality graph

**Liam Welsh · Translation (2,2) · 1 January 2027**

**Local theorem.** In the [74-row graph](reduced.txt) below, twelve cycles have compatible records at every visit. Each has mean block score 114. None can respect the order of visits under translation. Even the closest two force **11 impossible starts among 196 visits**. With free ends, no path of six blocks in this graph survives the four-step test.

The graph is the input to this result. The proof stands independently of how the rows were found. It does not classify all translating strips or decide whether the LRRRL ant has a highway.

[Download the interactive examples](FourStep.html) and open the file locally to step through the 228 failed starts in the twelve minimum examples.

## A four-step contradiction

Let D = (2,2) and let T be the number of steps per translate. Far enough into a translating tail, visit j to v + D occurs T steps after visit j to v. Write tⱼ(v) for the corresponding time at v. Here LRRRL is the cyclic sequence of turns at a fresh site, beginning with a left turn. Ranks count visits in order at one physical site, with no wrap at a period boundary. The profiles below have at least six visits at a site, so T > 4. Two visits to the same site cannot share a step class modulo T, since a nonzero period shift displaces the ant.

A forced chain from visit k at v to visit j four moves later must satisfy

    ahead     v + D     tⱼ(v) − tₖ(v) = 4 − T < 0     j < k
    behind    v − D     tⱼ(v) − tₖ(v) = 4 + T > 0     j > k.

For example, in a closest local history the forced ranks are **4 → 6 → 7 → 5 → 2**. The ant ends at v − D. It would have to finish on a visit later than the fourth, yet the matched edges force the second.

Each displayed example realises the minimum number of failed starts for its cycle in the local model. In the interactive version, select a cycle and a failed start to follow one forced path. The individual path can change with the history. The minimum accounts for every alternative.

<!--viewer-->

## The equality graph

A block contains two clockwise squares A and B. At relative depth ℓ and integer coordinate r, a site has coordinates (r − ℓ,r). Start the squares at even depth with r = 0 and 1 respectively. Follow left, up, right, down. Number the corners 0 through 3 from the shallow site. At each corner the rule starts fresh. An arrival from the preceding corner is internal. An L toggles internal status and an R preserves it. An internal departure forces the next corner. After exiting the square, the local model allows an exterior return at any corner.

At each shared site the two squares see complementary arrival bits. Match A1 with B3 and A3 with B1. Match A2 with the next B0 and B2 with the next A0. These contacts use coincident translates, with the visit index preserved.

The graph is given as a list of edges, one per row. The first integer is the cost d. Columns 2–10 give the source, columns 11–16 the middle level and columns 17–25 the target. The target of a row must equal the next source in all nine coordinates. On a boundary the last three coordinates are memory labels, used only for this comparison.

Each level starts with the two visit counts, followed by an incoming and outgoing count for residue 0 and then the corresponding two counts for residue 1. These count moves from and to the shallower level. For example, with A starting at residue 0, its first edge has the outgoing count from the shallow site towards the deeper level, equivalently the incoming count at the middle site of residue 0. [profiles.py](profiles.py) gives both expressions for all four edges and checks that they agree.

For L(n) left turns in the first n visits, set U(n) = n + 12(3 + 2n − 5L(n)). Sum U over the two sites at each of the three levels with weights 1, 2, 1 to obtain d. The block score is W = (864 − 3d)/5. The replay constructs integer labels h on all 66 vertices and checks W + h(target) = 114 + h(source) on every row. Summing round any closed walk gives mean 114.

## All twelve cases

Record the individual arrival bits on L and the count of internal arrivals in each group of three Rs. Every profile here has 6, 11 or 16 visits at each corner. Two independent enumerators agree on all **2,180,627 simultaneous four-corner records** over 29 profiles up to rotation. One follows literal exterior entries until the forced exit. The other enumerates nontrivial runs. The files must match byte for byte.

Join both side contacts at once. For each row, keep its incoming pair of records and the complemented, residue-exchanged outgoing pair. Remove a transition only if no compatible predecessor or no compatible successor remains. Include the nine count and memory coordinates in each row join.

    1,858,488 → 21,792 → 588 → 128 → 56 → 48 → 48

Recover the original square tuples for every surviving transition. There are exactly 48 paired records on 40 row IDs. Each has one predecessor and one successor. The graph therefore splits into **twelve disjoint four-block cycles**. Ten distinct row sequences occur. Two of the row sequences each support two cycles. There is no freedom to switch between cycles on later repetitions. These repetitions are across levels of the strip. They do not assume a time period of 196 steps.

| Cases | Row sequence | Minimum failed starts per four blocks |
|---|---|---:|
| 1 | 7 → 19 → 53 → 43 | 19 |
| 2 | 8 → 20 → 61 → 35 | 19 |
| 3 | 9 → 21 → 54 → 44 | 19 |
| 4 | 10 → 24 → 63 → 37 | 19 |
| 5 and 6 | 11 → 26 → 64 → 38 | 11 and 17 |
| 7 and 8 | 12 → 27 → 57 → 47 | 17 and 11 |
| 9 | 13 → 29 → 58 → 48 | 24 |
| 10 | 14 → 32 → 67 → 41 | 24 |
| 11 | 15 → 33 → 60 → 50 | 24 |
| 12 | 16 → 34 → 68 → 42 | 24 |

A failed start is one visit from which the four forced moves violate the rank inequality. Different starts can share edges, so these counts need not measure the number of independent edits.

## Why rearranging the right turns cannot rescue a cycle

A directed edge matches its first departure to its first arrival, its second departure to its second arrival, and so on. Call that number the edge ordinal. The rank is the visit number at one site. They need not coincide.

Four moves giving ±D must alternate horizontal and vertical moves with fixed signs. Each such path stays on two adjacent levels. Modulo translation the shallow pair forms the directed circuit A0 → A1 → B0 → B1 → A0, with displacement −D. The deep pair gives A1 → A2 → B1 → B2 → A1, with displacement +D.

At each site, the incoming and outgoing edge ordinals used on the same visit determine the possible continuations. A group of three Rs has one of two behaviours.

- **Even depth.** Each R uses both edges of the chosen circuit or neither. The internal Rs pair the corresponding ordinals in increasing order. Moving the other Rs does not change these pairings or the relative order of any arrival and departure within that group.
- **Odd depth.** Each R uses exactly one edge of the circuit. None continues through that site along the circuit. Reordering can affect only a comparison between the initial departure and final arrival in the same group.

The visits on L have fixed positions and bits. Their edge ordinals are fixed because the counts in every preceding group are fixed. Thus each four-step chain indexed by its first edge ordinal persists through every reordering. At odd depth put the departures on the minus circuit before the arrivals. Each R there is a departure on one circuit and an arrival on the other. Sorting all three visits by this role makes every changeable comparison favour j > k. The same order puts arrivals before departures on the plus circuit, favouring j < k. In the corner-1 convention, exterior Rs go first.

The program checks this argument against every raw binary word of the three possible lengths in all four roles, **270,592 tests**. It verifies the through pairings and that every failure of the sorted arrangement remains a failure for the corresponding ordinals in the raw word.

For a separate check, enumerate every R permutation on each of the 96 pairs of levels, allowing the two pairs of a block to choose independently. This gives **106,096 local arrangements**. Of the 96 pairs, 52 always fail. The minima agree with the sorting calculation. Summing independent minima gives a lower bound even if different local choices were incompatible. The files attain/01.txt through attain/12.txt supply genuine exterior entry lists attaining all twelve sums. The verifier follows the original rule, checks each of the 196 shared visits, reconstructs the actual next moves, and checks the row labels and closing join. This also proves that repeating the rows with different R placements cannot improve the average.

## Free ends

Allow any incoming pair and any outgoing pair at the ends. For each row retain the paired records that survive both circuits in the sorted test. Extend each surviving word by one row, carrying the set of all possible outgoing pairs. Keep an extension if the new set is nonempty. A word with an already failed subword can be skipped. This is a necessary test even if the sorted arrangements themselves cannot all be realised.

At lengths two through six, **72, 46, 14, 4, 0** row words survive. The [48 excluded words](rejected) comprise 12 pairs, 34 triples and two words of length four. They use one-based row numbers. This second argument needs no assumption of periodicity in the choice of rows.

## What is formalised

Stairs.lean gives one certificate for each of the twelve cycles. Four edge ordinals are chosen before any R order is fixed. Kernel reduction verifies that they join at the same visit at the three intermediate sites and give a forbidden rank comparison at the starting site, for every order in the four local lists. The allOrders theorem extracts each universal check. The impossibleTime theorem derives the contradiction from monotone visit times and the corresponding four-step time equation. Lean 4.34.1 reports propext for the twelve concrete certificates, with Quot.sound also used by the general lemmas.

Python and C++ check the geometry encoded in the rows, the reduction to twelve cases, the minima and the free-end calculation. The translation hypothesis and the identification of edge ordinals with physical crossings are the mathematical inputs. Each crossing is one move, so a later departure along the same directed edge also arrives later. In a translating tail choose the sites far enough forward that the transient misses them and all their neighbours.

## Reproduction

Use Python 3.13, a C++17 compiler and Lean 4.34.1. Run from this directory.

~~~sh
shasum -a 256 -c SHA256SUMS
sh verify.sh
~~~

The script rebuilds the records from the 74 rows, compares two independent enumerations, recovers all cycles and their minimum examples, regenerates [Stairs.lean](Stairs.lean), checks it with Lean and replays the free-end calculation. See [check.log](check.log) for the expected output. Only the optional HTML renderer needs Python Markdown.
