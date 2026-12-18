# How much radial expansion does outward overflow force?

**Every charged landing at radius $R$ forces $2s\ge 3R+2$.** This is a theorem for the actual walk, with no assumption about the number of other charges. The question is how many times the same trip can pay for different charges.

Lean now reduces the eventual $64O\le s$ problem to **bounding the total shortage in dense radial bands**. The shortage was zero in all 117,474 positive-overflow gaps above opening area 55,776 through 250 billion steps. An unconditional bound on future shortages remains open.

## What is counted

Start blank at the origin facing north. An opening discovery is the first departure from a site. Exclude both discovery departures. Let $m$ be the number of discovered sites through the opening, $n$ the intervening departures and $s$ the number of **distinct departure sites in that interval**. Thus the interval can use heavy and light sites anywhere in the footprint. A site may be used in many earlier gaps but counts at most once here.

Keep the [original outward counter](llrr_outward_excursions.md#what-one-overflow-forces). A complete aligned pair of equal exits contributes a sign on its departure line, a column for horizontal exits and a row for vertical exits. Omit vertical departures on the gate row. The score is clipped at both ends of the band of radius $\lfloor s_\ell/8\rfloor$, using the line's final touched population. Each unit clipped at the outward end gives one charge. Count these with multiplicity to obtain $O$.

The gate is $(0,-1)$. The radius is $\rho(x,y)=|x|+|y+1|$. West is outward from columns at or left of zero, east from positive columns. North is outward from rows above the gate and south from rows below it. A charge's radius is that of its **landing**, one greater than its source radius. The eligible sites need not be new to the walk or visited after the charge.

## A forced round trip

[RadialReturn.lean](../TurmiteLean/Parity/RadialReturn.lean) starts from the events of the original clipped ledger. Every charge repeats a directed departure from the very same cell. Two such exits cannot occur in a single lap. Between the two landings there is a visit to the gate. Even if the second landing is the terminal arrival, the first landing was already a departure site.

Follow the path down to the gate and back to the landing. For every $0\le j<R$ it crosses the cut between radii $j$ and $j+1$ in both directions. If the two crossings used just two sites, they would traverse the same edge in reverse. This is impossible. The checkerboard fixes the axis of every exit from each cell. The other end of that edge exits along the perpendicular axis.

For example, the first four moves from blank visit the following square. The two sites of radius one are different.

```text
             west
  (−1, 0)  ←──────  (0, 0)     radii  2   1
     │                 ↑
     ↓                 │
  (−1,−1)  ──────→  (0,−1)     radii  1   0
             east     gate
```

Write $s_j$ for the number of distinct departure sites at radius $j$. [RadialBands.lean](../TurmiteLean/Parity/RadialBands.lean) proves

```math
s_j\ge1,\qquad s_{j+1}\ge1,\qquad s_j+s_{j+1}\ge3.
```

Summing the last inequality counts each interior layer twice and each end layer once, so $2s\ge3R+2$. This proof applies to block-aligned fields, including blank LLRR, on any interval. It uses neither reflection nor an assumption of radial symmetry.

If $R$ is the farthest charged landing, **$128O\le3R+2$ suffices by itself**. This covered 50,262 of the 117,474 measured cases above the cutoff. The other cases require more information. Adding the bound over different landings would count the same sites repeatedly.

## The remaining local question

Assign each landing to band $k=\lfloor R/512\rfloor$. Assign each touched site to band $k=\lfloor(\rho+12)/512\rfloor$. For example, band zero compares landings at radii 0–511 with sites at 0–499. Band one compares landings at 512–1,023 with sites at 500–1,011. The supply bands are disjoint.

Let $D_k$ count charges and $A_k$ count distinct sites in the respective bands. Call a band dense if $D_k\ge12$. Define the total shortage

```math
L=\sum_{k:\,D_k\ge12}\max(0,65D_k-A_k-11).
```

**[RadialQuota.lean](../TurmiteLean/Parity/RadialQuota.lean) proves the following unconditional implication** for the actual counts.

```math
s<64O \quad\Longrightarrow\quad
s<768(715+L)\quad\text{and}\quad O<12(715+L).
```

In particular, any failure with $s\ge549{,}120$ must have a specific band containing at least twelve charges and satisfying $A_k+11<65D_k$. The test uses the full touched population. Any set of distinct, provably touched sites can also serve as a lower bound on $A_k$.

### Where the constants come from

Let $b$ be the number of bands containing a charge. The outermost such band has index at least $b-1$. The round trip therefore gives $768(b-1)+1\le s$. The same argument within each complete inner band forces at least 768 sites from its 512 radii. Band zero has only 500 radii, which still force 750 sites when the trip reaches the next band.

A band with at most eleven charges needs at most $65\cdot11=715$ sites. Every such inner band is already covered. Allow eleven sites per occupied band, and another 704 just once in case the outermost band is sparse and incomplete. Summing gives

```math
65O\le s+11b+704+L.
```

Combining the two estimates with $s<64O$ gives the stated bounds. The extra unit in the coefficient 65 absorbs the cost of having many bands.

For any fixed $C$, the theorem `eventual_allowance` proves $64O\le s$ for sufficiently late openings or sufficiently long intervals **if $L\le C$**. It uses [escape of fresh openings and the duration bound](llrr_outward_excursions.md#an-eventual-theorem-with-a-different-hypothesis). The opening-area threshold is existential. The explicit duration threshold is `durationLimit (768*(715+C))`, which is very large. The number 549,120 is a sufficient **touched-site** threshold when $L=0$. The separate number 55,776 is the last observed failing **opening area**. No theorem identifies that area as a permanent cutoff.

The theorem `budget_of_dense` connects the result to the [earlier total exploration budget](llrr_overflow_growth.md#a-sufficient-bound-on-all-lines-together). Its other three geometric hypotheses still have to be supplied.

## Recognising touched sites from two snapshots

Take the phase fields and head positions just after the opening departure and just before the closing departure. A phase change certifies a touched site, but four visits restore the phase. At area 85,144 only 35,106 phases changed, short of the 36,288 requests. The following calculation finds 44,133 touched sites using the same two snapshots.

Write $N(x)$ for the number of departures at $x$ in the gap. On either axis let $e_-$ and $e_+$ count crossings of the two incident edges. Let $p_u(x)$ be one if the head is at $x$ at the opening of the interval and this axis is its input axis, zero otherwise. Define $p_v$ similarly at the end. Each turn uses one horizontal and one vertical side, giving the exact identity

```math
e_-+e_+=N(x)+p_v(x)-p_u(x).
```

The two phases give $N(x)$ modulo four. The checkerboard determines the input axis from the head position. Starting from an unused edge beyond the walk, scan each row and column. Subtract the incoming count from the right-hand side modulo four to recover the next edge count modulo four. The calculation works across any number of returns, including partial laps.

Call a site **visible** if it is incident to an edge with nonzero residue, excluding the terminal head site. Every visible site was touched. A touched site hidden from the sweep must have at least eight departures, provided it is not the terminal site. To see why, four visits with all edge counts divisible by four would leave two adjacent sides unused. Those missing sides force the same turn on every visit, impossible in a full LLRR cycle. A closing discovery has zero departures, so the terminal exclusion costs nothing in these gaps.

[RadialFlux.lean](../TurmiteLean/Parity/RadialFlux.lean) proves the open-interval identity using the physical edge counters. [RadialSweep.lean](../TurmiteLean/Parity/RadialSweep.lean) proves that sufficiently long scans recover their residues from the snapshots alone. [RadialHidden.lean](../TurmiteLean/Parity/RadialHidden.lean) proves the eight-departure bound. The endpoint test recovers a lower bound on supply. Locating the charged events still uses their temporal order.

## How close must the sites be to their landings?

The fixed bands compare disjoint groups. They do not limit each individual assignment to twelve steps of retreat. To impose that restriction directly, allow a landing at radius $R$ to use distinct sites with radii from $R-d$ to $R+t$. A negative lower endpoint simply includes radius zero. No site may serve two requests in the same gap.

For a quota $q$, [RadialMatching.lean](../TurmiteLean/Parity/RadialMatching.lean) proves that an assignment exists **if and only if** every interval $[i,j]$ satisfies

```math
q\,\#\{e:i\le R_e\le j\}
\le \#\{x:i\le\rho(x)+d,\ \rho(x)\le j+t\}.
```

Sort landings and sites by increasing radius. Discard sites that are already too near the gate. Pay the first landing with the first eligible site. If a later interval also wanted that site, extend its lower endpoint to include the first landing. The remaining supply cannot increase because all remaining sites have at least the selected radius. This proves the greedy choice is safe. It also explains why testing only outer tails would miss some failures.

With $q=64$, the rectangle **12 steps inward and 215 steps outward** worked for all 117,474 positive cases above area 55,776 using only visible sites. Both limits are necessary for that sample, even with the full touched set.

| Opening area | Landing radii | Charges | Required | Restriction that fails | All sites available | Visible sites at the successful limits |
|---:|---:|---:|---:|---|---:|---:|
| 4,043,992 | 1,489–1,493 | 5 | 320 | 11 inward, unlimited outward | 317 | 346 |
| 4,116,658 | 2–40 | 180 | 11,520 | 214 outward, unlimited inward | 11,471 | 11,540 |

The first obstruction is near the outer edge. The second results from a concentration of charges near the gate. The gap has 171,121 touched sites in total. Only 11,471 lie at radius 254 or less. [RadialSharp.lean](../TurmiteLean/Parity/RadialSharp.lean) proves that testing occupied endpoints suffices. It checks all pairs of occupied radii at the successful limits in these two profiles and the arithmetic of both obstructions from the [prefix counts](llrr_lap_range_evidence/radial_endpoints.csv).

## Results through 250 billion steps

Both scans covered **9,780,367 completed gaps**. The unfinished gap at the cutoff was excluded. The 118,718 positive gaps contained 7,933,661 charges. The full linear inequality failed 137 times, last at opening area 55,776. Restricting the supply to visible sites adds early failures at 5,600, 5,758 and 40,058.

Above that last full-area failure, 122 gaps needed some inward retreat. The minimum retreat was the same for visible and full supply on every one of the 117,474 positive gaps. It reached twelve at areas 4,043,992 and 5,386,662. In particular, the two [light-square counterexamples](llrr_three_credit.md#the-two-failures) have ample radial supply.

| Opening area | $O$ | $64O$ | Visible sites | All touched sites | Least outward allowance with 12 inward, visible sites |
|---:|---:|---:|---:|---:|---:|
| 85,144 | 567 | 36,288 | 44,133 | 45,143 | 26 |
| 1,434,966 | 2,752 | 176,128 | 251,443 | 257,670 | 51 |
| 4,116,658 | 195 | 12,480 | 171,038 | 171,121 | 215 |
| 7,472,366 | 12,802 | 819,328 | 4,288,766 | 4,416,741 | 177 |
| 8,063,730 | 12,515 | 800,960 | 5,257,059 | 5,418,567 | 93 |

### How wide must a band be?

For this comparison replace 512 in both band definitions by the width shown, retaining the shift of twelve. Test the stronger condition of **64 visible sites per charge within each individual band**, including the sparse and outermost ones.

| Width | Gaps with a deficient band above 55,776 |
|---:|---:|
| 128 | 842 |
| 256 | 21 |
| 384 | 2 |
| 512 | 0 |
| 768 | 0 |
| 1,024 | 0 |

At width 384 the failures are 1,434,966 and 7,472,366. At width 512 the least ratio is $44{,}133/567$ at area 85,144. Thus **77 sites per charge fit in every occupied band** of this sample, while 78 fail. Counting phase changes alone, three gaps would fail even at 64 per charge.

The following are all the charged bands in the gap at area 7,472,366. The inward shift matters when reading the two columns of ranges.

| Landing radii | Supply radii | Charges | Required at 64 | Phase changes | Visible sites |
|---:|---:|---:|---:|---:|---:|
| 0–511 | 0–499 | 6,041 | 386,624 | 358,563 | 477,037 |
| 512–1,023 | 500–1,011 | 4,637 | 296,768 | 976,383 | 1,298,728 |
| 1,024–1,535 | 1,012–1,523 | 1,821 | 116,544 | 1,274,456 | 1,647,628 |
| 1,536–2,047 | 1,524–2,035 | 301 | 19,264 | 615,320 | 756,727 |
| 2,048–2,559 | 2,036–2,547 | 2 | 128 | 99,603 | 108,646 |

These widths and the outward limit were examined on the same trajectory. Width 512 is the first successful width in this list. No optimality among intervening widths is asserted.

## What remains open

The [central reuse follow-up](llrr_central_reuse.md) gives a raw score bound on repeated charges, extends the census to 300 billion steps and allows the central demand to grow in an alternative sufficient condition.

The data make **central reuse** a specific next question. The total number of lattice sites at radii 0–499 is only $1+2\cdot499\cdot500=499{,}001$. Even filling this whole diamond would let the zero-shortage test accommodate at most 7,677 charges in band zero. A sustained rise in central charges could break a fixed-width test even if $64O\le s$ remains true. Understanding how often a line near the gate can re-enter outward overflow as its tolerance grows would tell us whether a fixed band can suffice or must expand with the footprint.

The measured inequality $O^2\le40s$ also survived the whole census. The two failures of $O^2\le40s_{32}$ are unchanged. These observations establish neither square estimate eventually. For the separate duration question, see the [directional-load and cumulative clock proofs](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/gaps).

## Evidence and reproduction

The [summary](llrr_lap_range_evidence/radial_summary.txt) separates the counts. [RadialCensus.lean](../TurmiteLean/Parity/RadialCensus.lean) checks the [early rows](llrr_lap_range_evidence/radial_early.csv) and the [minimum supplies](llrr_lap_range_evidence/radial_minima.csv) at every observed demand above 55,776. Kind zero groups whole gaps by $O$. Kind one groups bands by $D_k$. The two minimum supplies in a row are computed separately. The area and band identify the minimum visible supply. The kernel checks the group arithmetic and multiplicities, including all 80,801 dense bands. Identification of the groups, the minima, the walk and the crossing data is external. No Lean theorem replays 250 billion moves. This work concerns the discovery-gap budget and leaves the re-gluing reconstruction theorem unchanged.

* The [phase scan](../scripts/radial_scan.cpp) tracks crossings modulo four, matches aligned pairs from the old rotor phase and computes minimum retreats and outward limits. The [second scan](../scripts/radial_bands.cpp) flips the board indexing, detects reinforced pairs from consecutive turns and computes clipping using a moving centre. They share split states. They agree on all positive gap keys, clocks, total charges and counts of touched, changed and visible sites.
* A [separate reconstruction](../scripts/radial_audit.cpp) uses only two phase snapshots and the head positions for visibility in twelve gaps. It recomputes the landing radii from turns. The [profile table](llrr_lap_range_evidence/radial_profiles.csv.gz) includes these examples and the retreat cases. The [critical windows](llrr_lap_range_evidence/radial_windows.csv) give the least slack at each tested limit and its predecessor. A limit equal to the number of radii means the outer constraint is inactive.
* The [positive gap table](llrr_lap_range_evidence/radial_gaps.csv.gz) reports the largest charged radius $R$, largest touched radius, and minimum retreat `d_*` and outward allowance `t_*` at retreat twelve. A value of −1 means impossible. The `w*` fields are minimum visible slacks over charged bands at each width. The [512-band table](llrr_lap_range_evidence/radial_bands.csv.gz) contains all bands with positive demand, including early cases.
* The [reconciliation script](../scripts/summarize_radial.py) joins the two scans and checks against 56,273 earlier positive rows through 60 billion steps and all 34,133 positive rows in the Atlas windows crossing 130 billion through 250 billion. The initial scope was extended from 200 to 250 billion after locating the published 250-billion study. These are repeated measurements on one deterministic path.

For the theorem and finite arithmetic checks, run from the repository root with the pinned Lean toolchain.

```sh
lake build
lake env leanchecker -v
```

The [complete replay script](../scripts/radial_replay.sh) uses C++17 and Python 3. Supply the local directories for the [joint audit](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/advance/joint) and [250-billion gap study](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions/gaps) at the linked revisions. The third argument is a new directory. The two [earlier](../scripts/radial_splits.cpp) and [later](../scripts/radial_later.cpp) split generators check the field at the supplied joint anchor and the final state, respectively. Each interior split is a discovery boundary. A gap crossing an earlier time cutoff is counted exactly once.

```sh
bash scripts/radial_replay.sh "$joint" "$gaps" "$out"
```
