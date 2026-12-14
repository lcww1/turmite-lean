# Repeated returns to older openings

**The walk can earn several units of $V$ at one site without adding a single site to the gap.** Lean proves that each opportunity needs two outward departures and a missed line contact. This forces movement between sites. It does not force the number of distinct sites to grow at the rate needed for $5V^2\le11s_{32}$.

In the gap at opening area 368,482, site $(0,2)$ supplied the following three records on column zero. In each case it was the only eligible older supplier and there were no opposing matches. The [independent tape audit](llrr_lap_range_evidence/older_offers.csv) counts distinct departure sites since the gap opened, up to and including each closing departure.

| Opening piece | Intervening line contact | Closing piece | Physical step of closure | Sites touched |
| ---: | ---: | ---: | ---: | ---: |
| 5,413 | 5,417 | 5,418 | 914,070,020 | 189,508 |
| 5,458 | 5,468 | 5,469 | 914,071,156 | 189,508 |
| 5,475 | 5,479 | 5,480 | 914,071,428 | 189,508 |

The count is monotone, so there were no additions between the first and last closures. Frequent returns to $(0,2)$ are particularly relevant because this site had **6,819 departures** in the gap. It cannot itself contribute to $s_{32}$.

## What counts towards $V$?

Follow the [last-contact convention](llrr_pending_survival.md#a-new-split-of-the-aggregate-gain). Each gap excludes its two discovery departures. Split it at north-facing returns to the origin, retaining both partial pieces. A contact means a piece with any departure on the specified line. The opening and closing pieces of a reinforcing aligned LLRR pair have opposite parity. An older pair has at least one contact of that line strictly between those pieces. Its own site is absent from this contact.

On a piece entered at zero deficit, let $X_j$ be the set of older outward matches on the line, and $q_j$ the number of **all** inward matches on it. The earlier split assigns gain to the most recent openings first. The part still owed is

```math
v_j=(|X_j|-q_j)_+,\qquad V=\sum_j v_j .
```

Here $j$ indexes a line and a piece. Retain only records with $v_j>0$. Call a membership $c\in X_j$ an offer. Selecting $v_j$ different sites from $X_j$ accounts for the gain. There can be more than one way to make these selections. [OlderOffers.lean](../TurmiteLean/Parity/OlderOffers.lean) proves that the sum of the demands is precisely the existing `sumAge false`. It does not change the pairing alignment or restart the score between contacts.

## A physical bound on one site

Fix a site $c$. Let $N_c$ count its offers, $F_c$ its outward departures and $J_c$ its re-entries. A re-entry means that $c$ was touched earlier in this gap, missed the last contact with its line, and is touched in the current piece. Let $K_c$ count all contacts with its line.

[OlderReentry.lean](../TurmiteLean/Parity/OlderReentry.lean) and [OlderSpacing.lean](../TurmiteLean/Parity/OlderSpacing.lean) prove

```math
2N_c\le F_c,\qquad N_c\le J_c,\qquad F_c+J_c\le K_c.
```

Each aligned pair consumes two separate outward departures. The lap theorem allows at most one such departure at $c$ in a piece. To pay for a re-entry, reserve the preceding contact that missed $c$. That contact cannot also contain an outward departure there. Thus **$3N_c\le K_c$**, even before assigning the inward matches.

Over the actual lap partition, with a duplicate-free line list and $Q$ the sum of $q_j$ on the retained records, the aggregate consequence is

```math
V+Q=\sum_c N_c\le
\sum_c\min\!\left(J_c,\left\lfloor F_c/2\right\rfloor\right).
```

Sites on omitted lines can be dropped from the right side. The physical results use the block-aligned walk, including blank. A light site has one to 32 departures in the gap and therefore makes at most 16 offers. Re-entries can give a sharper limit.

## How much reuse is unavoidable?

For each record choose its $v_j$ witnesses. Let $M$ be the largest number of distinct sites across all choices, and $R=V-M$. This $R$ counts repeated selections beyond the first use of each site. It is local to this note. Simply counting all repeated offers overstates the need to reuse a witness.

For an upper bound choose any set $C$ of sites. All witnesses for records whose options lie entirely in $C$ use at most $|C|$ distinct sites between them. Hence

```math
M\le |C|+\sum_{j:\,X_j\not\subseteq C}v_j.
```

A full selection attaining this bound proves optimality. [OlderAssignment.lean](../TurmiteLean/Parity/OlderAssignment.lean) verifies both sides of this certificate and proves the minimum reuse formula. Different lines have disjoint sets of eligible sites, so the optimisation can be done separately on each line.

Write $\ell_j,h_j$ for the light and heavy offers at record $j$. A heavy site has more than 32 gap departures. Define

```math
L=\sum_j\min(v_j,\ell_j),\qquad
H=\sum_j(h_j-q_j)_+,\qquad V=L+H.
```

[OlderFrequency.lean](../TurmiteLean/Parity/OlderFrequency.lean) proves that every choice requires at least $H$ heavy selections. A choice achieving maximum distinct coverage among the $L$ light units can be completed with exactly $H$ heavy selections. This optimisation need not give the same assignment as maximising $M$ over all sites.

For any such light selection with distinct support $P$, `occupied` also bounds $L$ by the sum of the site limits over $P$ alone, using total departures in place of $F_c$. In particular $L\le16|P|$. This is a linear constraint. Proving quadratic growth of the light pool requires more.

| Opening area | $V$ | Distinct maximum $M$ | Forced repeats $R$ | Light units $L$ | Distinct light maximum | Heavy units $H$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 368,482 | 405 | 378 | 27 | 217 | 217 | 188 |
| 1,434,966 | 681 | 672 | 9 | 394 | 391 | 287 |
| 1,802,580 | 1,053 | 1,048 | 5 | 359 | 357 | 694 |
| 2,538,664 | 1,171 | 1,155 | 16 | 404 | 403 | 767 |

[OlderCertificates.lean](../TurmiteLean/Parity/OlderCertificates.lean) checks the full choices and covers in both modes for all [477 active lines](llrr_lap_range_evidence/older_lines.csv) in these four cases. Of the 16 unavoidable repeats in the late gap, 12 were on column zero. In the closest gap, 1,434,966, eight of the nine were on column zero. There were only three unavoidable repeats within the maximum light allocation there.

## Why local timing cannot prove the square bound

[OlderObstruction.lean](../TurmiteLean/Parity/OlderObstruction.lean) computes the same older-opening functional on an abstract projection onto one column. Choose two sites $x=(-2,0)$ and $y=(-2,4)$. Repeat six pieces, with each listed departure going west.

```math
x,\quad \varnothing,\quad y,\quad x,\quad \varnothing,\quad y .
```

The empty pieces miss this column. Each pair spans three lap indices, with a contact at the other site in between. The two-site tolerance is zero. Every period adds two units of $V$ and the projected footprint stays at two sites. The kernel proves failure of the square inequality for every repetition count of at least two.

**This is not a counterexample to blank LLRR.** The projection omits the rest of each lap and the requirement that the pieces form one connected physical walk. It isolates the information missing from a proof using local parity and support changes alone.

## Two sufficient square tests

[OlderSquare.lean](../TurmiteLean/Parity/OlderSquare.lean) proves that **either** of the following inequalities suffices for $5V^2\le11s_{32}$.

```math
325(M^2+64R^2)\le704s_{32},
\qquad
35(3L^2+4H^2)\le132s_{32}.
```

The two underlying inequalities have respective slacks $(M-64R)^2$ and $(3L-4H)^2$ before scaling. The first implication works for the distinct count in any complete assignment. The number 64 weights repeated selections. It is unrelated to the earlier target $64O\le s$.


### What happened beyond 60 billion steps?

The weights were chosen using the original range. They were fixed before examining results beyond 60 billion steps. The extended blank replay reached **120 billion steps**. Both sufficient inequalities and the target held for every recorded row. The ratios below divide $5V^2$ by $11s_{32}$.

| Physical steps at gap closure | Return gaps | Gaps forcing reuse | Total $V$ | Minimum repeats | Forced heavy units | Maximum ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First 60 billion | 56,598 | 6,820 | 686,458 | 30,938 | 252,115 | 0.994647 |
| Next 60 billion | 25,027 | 2,990 | 341,356 | 17,155 | 151,708 | 0.701770 |

The closest original case had opening area 1,434,966, $V=681$ and $s_{32}=211{,}935$. The closest case in the extension had opening area 5,529,350, $V=1{,}374$ and $s_{32}=1{,}222{,}802$. The [summary](llrr_lap_range_evidence/older_summary.txt) separates the two ranges. The 6,295,004 other completed gaps had no return and therefore no older gain. The incomplete gap at the cutoff is excluded.

**What remains open.** Neither the two-site example nor the observed repetitions decide whether the blank orbit satisfies $5V^2\le11s_{32}$ eventually. The larger cost in these measurements is frequent use of a region, even when many different sites in that region can supply the gain. The 81,625 return gaps required at least 403,823 heavy selections but just 48,093 repetitions when optimising over all sites. Those minima refer to different optimisations. A sharper target is to explain how many light sites a connected lap must traverse outside the frequently visited region while reaching the heavy suppliers. That would link the two terms of the frequency test to the same spatial resource.

The [follow-up on heavy suppliers](llrr_heavy_access.md) proves that trips outside the heavy component need two separate light clocks. It also measures how often a trip can stay wholly inside the component and tests how much area its boundary supplies.

## Verification and reproduction

The [phase replay](../scripts/older_openings.cpp) uses the existing guarded blank walker. It scores positive older events, then finds distinct suppliers by augmenting paths. [OlderWitness.lean](../TurmiteLean/Parity/OlderWitness.lean) checks the two tests and the target on the [compact census](llrr_lap_range_evidence/older.csv). These are finite arithmetic checks. The walk, event extraction and matching sizes outside the detailed cases remain external computations.

The [direction audit](../scripts/check_older_openings.cpp) uses the [four archived tapes](llrr_flexible_alignment.md#reproduce) and a separate board for areas 204 and 1,434,966. Areas 64 and 204 have $V=0$. On the four positive cases it reconstructs all 6,300 offers, including their opening pieces, skipped contacts, occurrence numbers and additions to the gap. The [certificate generator](../scripts/older_certificates.py) uses breadth-first augmenting paths and an alternating reachability search for the covers. The Lean reader groups records by line and checks the supplier data before the kernel checks the assignments and their upper bounds.

In [older_offers.csv](llrr_lap_range_evidence/older_offers.csv), `seen` is the number of distinct departure sites in the gap through the stated clock. `added` is its change since this site’s previous offer, with $-1$ for a first offer. `reentries` counts all re-entries at that site during this gap. `chosen` and `cover` give the full assignment and the site set $C$. The `light_` versions restrict the same test to light sites. In the [selected gaps](llrr_lap_range_evidence/older_cases.csv), `no_growth` counts repeated offers with `added` equal to zero. `forced_static` adds the excess of those offers over inward opposition at each record. It concerns earlier eligibility, regardless of whether an earlier selection actually used the site. Only `mandatory` measures unavoidable reuse after optimising all choices together.

From the repository root, with a fresh directory and the archived direction tapes, run the following commands.

```sh
out=out/older
ev=docs/llrr_lap_range_evidence
mkdir -p "$out/scan" "$out/audit"
c++ -O3 -std=c++17 scripts/older_openings.cpp -o "$out/run"
c++ -O3 -std=c++17 scripts/check_older_openings.cpp -o "$out/check"
"$out/run" 120000000000 "$out/scan/offers.csv" > "$out/scan/older.csv" 2> "$out/scan/summary.txt"
"$out/check" out/flex/tapes "$out/audit" > "$out/audit/examples.csv"
python3 -B scripts/older_certificates.py "$out/audit" "$out/cert"
python3 -B scripts/summarize_older.py "$out/scan" "$out/audit" "$out/cert" "$ev" "$out/report"
for f in "$out/cert"/older* "$out/report"/older*
do
  cmp "$f" "$ev/$(basename "$f")"
done
lake build
lake env leanchecker -v
```
