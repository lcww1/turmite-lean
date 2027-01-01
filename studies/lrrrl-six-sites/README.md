# A six-site obstruction for LRRRL

**Liam Welsh (lcww1) · 1 January 2027 · Hand proof**

This extends the [four-corner test](https://github.com/lcww1/turmite-lean/blob/5a8ba4c8b406b4a74c752e4f0c0372c0047e47f7/studies/lrrrl-four-corners/README.md) using the [face convention in Josh Miller’s argument](https://github.com/josh150/rrrll-finite-starts/blob/281f753996d91165139c4d9750fe4defdf0fe660/PROOF.md#faces). The issue is whether two squares can agree on when the ant crosses their shared edge.

**For LRRRL, the following two adjacent squares cannot have the indicated traversal counts.** The proof uses the order of visits to six sites. The argument needs no periodicity assumption or search.

~~~
 C ──2──▶ D ◀──4── F
 ▲        │        ▲
 3        5        3
 │        ▼        │
 B ◀──4── A ──4──▶ E
~~~

Consider one ant on the square lattice turning a quarter turn at every step. Every traversal of a drawn edge follows its arrow. Each of the six sites starts fresh, so its successive turns follow the repeated word LRRRL. The total visits are eight at A and six at each other site. These are complete histories, with entry and departure steps included. The ant can move outside the rectangle.

Write $X_i$ for traversal number $i$ of $D\to A$. On the left square write $Y_i,Z_i,W_i$ for the corresponding traversals of $A\to B,B\to C,C\to D$.

## Reading the corners

**The incoming axis is fixed at each site.** Every step changes the checkerboard colour, and every turn exchanges the horizontal and vertical axes. Two visits to the same site are therefore an even number of steps apart, with the same incoming axis. The positive arrow counts fix those axes even on visits from outside the rectangle. At B, for example, the ant must arrive from the east or west and leave north or south. An arrival from the south cannot occur.

Call an edge of the square under consideration internal. A **pass** uses an internal arrival and an internal departure. A **start** uses only the departure, a **stop** only the arrival. Ignore visits using neither.

At B an arrival from the east turns north on R, and an arrival from the west turns south on R. L exchanges these outputs. Rotating this description gives the other three corners. Thus on the clockwise square an R preserves internal or external travel and an L switches. Each corner has three L visits, at positions 1, 5 and 6. If the corner has $u$ internal arrivals and $v$ internal departures, it therefore has $(u+v-3)/2$ passes. Subtracting these from $v$ and $u$ gives the starts and stops.

| Corner | Passes | Starts | Stops |
|:--|--:|--:|--:|
| A | 3 | 1 | 2 |
| B | 2 | 1 | 2 |
| C | 1 | 1 | 2 |
| D | 2 | 3 | 0 |

The three switches at D are all starts. Its two passes are among visits 2–4. A pass pairs consecutive physical steps, even if the ant takes long excursions between visits. Thus $X_1$ precedes $W_1$, and $W_1,X_2$ and $W_2,X_3$ are consecutive pairs of steps. At A at least one pass occurs among visits 2–4 because only two R visits come later. At B and C all passes are among visits 2–4.

## The clockwise square forces the last two arrivals to go west

First suppose B starts on its first visit, so $Z_1<Y_1$. Here $<$ means earlier in time.

* If C also starts on its first visit, then $X_1<W_1<Z_1<Y_1$. Since $X_1<Y_1$, A must stop on its first visit, so its first pass gives $X_2,Y_1$. But then $W_1,X_2,Y_1$ are consecutive, leaving no place for $Z_1$.
* If C stops on its first visit, its pass gives $Z_2,W_1$. The first pass at B gives $Y_1,Z_2$. Thus $Y_1,Z_2,W_1,X_2$ are consecutive. A cannot stop on its first visit since that would put $Y_1$ after $X_2$. If it starts, $Y_1<X_1<W_1$, again impossible.

Hence B stops on its first visit. Its two passes give $Y_2,Z_1$ and $Y_3,Z_2$. If C stopped on its first visit, we would have $Y_3<Z_2<W_1<X_2$. Yet A has only one start, so its third departure requires at least two arrivals. Thus C starts on its first visit.

Now $Y_2,Z_1,W_2,X_3$ are consecutive. The preceding shared crossing $X_2$ cannot be any of the three steps immediately before $X_3$, so $X_2<Y_2<X_3$. A cannot start on its first visit, since then its first pass would give $X_1,Y_2$ consecutively. It must stop first. Its first pass gives $X_2,Y_1$. A second pass among visits 2–4 would put $X_3$ before $Y_2$. So would a stop at visit 5. Thus $Y_2$ is the unique start, at visit 5, and visit 6 is a stop. Its other two passes occur at visits 7 and 8. **The arrivals $X_4$ and $X_5$ are visits 7 and 8 at A. The ant leaves west both times.**

## The counterclockwise square forces an eastward departure between them

On the right square L preserves internal travel and R switches. E and F each have three R visits, all at positions 2–4. Their internal arrival and departure counts are $(4,3)$ and $(3,4)$. Each has two passes, both on L, so at least one pass occurs after all three switches. Hence each corner pairs its last internal arrival with its last internal departure.

D has four internal arrivals and five internal departures on this square. Its three passes use all three L visits. It too pairs its last internal arrival with its last internal departure.

The last traversal of $A\to E$ must therefore be followed immediately by the last $E\to F$, the last $F\to D$, and $X_5$. Only two steps lie between that eastward departure and $X_5$, and neither is $X_4$. So the departure comes after $X_4$. Yet both of the last two visits at A depart west, putting its last eastward departure before $X_4$. This is a contradiction. ∎

This excludes a local pattern of counts. It leaves the [highway and growth questions](https://nasqret.github.io/langton/#open-related) for LRRRL open. This is an informal proof and has not been formalised in Lean.

*Prepared with OpenAI Codex, Claude Code and Antigravity (agy).*
