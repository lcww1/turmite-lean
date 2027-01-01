# A local obstruction for LRRRL on four corners

**Liam Welsh (lcww1) · 1 January 2027 · Hand proof**

For the [four relatives of RRRLL](https://nasqret.github.io/langton/#open-related), one way to test a proposed highway is to ask whether its edge counts can occur in time order. Here is a test for LRRRL on a single square. It uses the [right-hand face convention in Josh Miller’s argument](https://github.com/josh150/rrrll-finite-starts/blob/281f753996d91165139c4d9750fe4defdf0fe660/PROOF.md#faces).

**If any corner reaches its fourth visit, some corner must have had at least two right turns using neither side of the square incident there.** This can reject counts even when the number of arrivals agrees with the number of departures at every site.

## Setting

On each visit the ant reads the next letter of the site's cyclic word, turns left or right by 90 degrees, then steps. Consider a unit square whose sides, whenever used, are traversed clockwise. The four corners start in the first phase of LRRRL, and the ant first reaches the square from outside. Count a visit at the turn, including both the arriving and departing edges.

Call the four sides internal and all other edges external. A right turn preserves the kind of edge. A left turn switches it. An **external R** uses two external edges.

## Proof

Stop at the first fourth visit to any corner, including the turn on that visit. Every corner has so far used a prefix of LRRR. Only a first visit can have been a left turn.

An uninterrupted run along the square begins when an external arrival turns left. The first such run goes from a fresh corner to the next fresh corner and immediately leaves.

A second run can start only at one of the two untouched corners. Before reaching the other untouched corner, it can pass through each of the first two at most once. It must leave when it reaches that last fresh corner. There cannot be a third run before the stopping time. The argument also covers a run cut short by the stopping time.

So far there has been at most one internal R at any given corner. The corner visited four times has made three right turns. At least two were external. This proves the claim, using only the prefix LRRR.

## Testing a record

Number the corners clockwise. Write $n_i$ for the number of visits to corner $i$ and $d_i$ for the number of departures along the side from $i$ to $i+1$, with indices taken modulo four. Use a complete history of the square, from first entry to final exit.

For LRRRL the number of left turns in $n$ visits is

$$
\ell(n)=2\lfloor n/5\rfloor+[5\nmid n].
$$

Each left turn uses one internal edge, an internal R uses two, and an external R uses none. Counting incident internal edges gives the number of external right turns

$$
x_i=n_i-\frac{d_{i-1}+d_i+\ell(n_i)}{2}.
$$

Thus if $\max_i n_i\ge4$ we need $\max_i x_i\ge2$. For instance, both records below fail.

| Visits in clockwise order | Internal departures | External right turns |
|---|---|---|
| 6, 6, 8, 6 | 3, 6, 5, 4 | 1, 0, 1, 0 |
| 6, 6, 6, 6 | 3, 4, 3, 4 | 1, 1, 1, 1 |

## An example for displacement (2,2)

In a translating tail with displacement $(2,2)$, each fixed physical site is visited only finitely many times. A sufficiently far forward translate of a whole square has no visits in the initial transient and misses any finitely many initial exceptions. Its complete local history starts blank. This use of the lemma does not require knowing the period.

Let depth increase as $x-y$ decreases. For this example use the parity convention in which departures are horizontal at odd depths and vertical at even depths. A level has two representatives, indexed by $y$ modulo two. Here are five consecutive proposed levels. Within each pair the even residue comes first.

| Depth parity | Visits | Departures towards smaller depth |
|---|---|---|
| Odd | 2, 6 | 1, 3 |
| Even | 6, 6 | 4, 0 |
| Odd | 8, 6 | 5, 3 |
| Even | 6, 6 | 4, 2 |
| Odd | 6, 6 | 3, 3 |

Take any three consecutive rows of parities odd, even, odd. Start at a site $(x,y)$ of the first row with $y$ odd. In clockwise order, with the positive vertical axis pointing north, the corners are

$$
(x,y),\quad (x-1,y),\quad (x-1,y+1),\quad (x,y+1).
$$

The first two departures around the square go towards greater depth, so subtract the entries of the last column from the visit counts. The last two go towards smaller depth, so use the last column directly. The first three rows give the first forbidden record above. The last three give the second. Each triple therefore fails on its own. Swapping the two residue names throughout gives the same calculation with $y$ even.

This excludes these local records. The existence of a highway for LRRRL from the blank grid and the logarithmic upper bound remain open. The proof here is informal and has not been formalised in Lean.

*Prepared with OpenAI Codex, Claude Code and Antigravity (agy).*
