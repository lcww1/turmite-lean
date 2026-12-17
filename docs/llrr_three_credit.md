# When do heavy suppliers and the boundary get double visits together?

**Single visits determine every double on a complete LLRR lap.** This gives a way to infer joint visits, and sometimes to guarantee them from separate counts. The proposed inequality

```math
3H^2 \le I_3,\qquad I_3=\sum_z \min(3,k_z)
```

passed **841 of 843** measured discovery gaps where the previous whole-piece area $U$ falls short of $H^2$. It fails at opening areas **7,472,366** and **8,063,730**. In both gaps $H^2$ exceeds even the entire light population. No change in timing or assignment can make three credits per light site sufficient. A statement restricted to gaps beyond some later threshold remains open.

## The two failures

We use the [same heavy records and two boundary rings](llrr_supplier_laps.md#what-an-assignment-means) as before. The walk starts north on a blank board. A gap includes the departures strictly between two successive discovery departures. Each site with 1 to 32 departures in the gap is light. Their number is $s_{32}$. The origin component $K$ consists of sites connected to the origin through sites with more than 32 departures. Light neighbours of $K$ form ring one. Other light neighbours of ring one form ring two. Their combined size is $B_2$.

For a line and lap piece entered at zero deficit, take the number $h$ of older heavy outward matches and subtract the inward count $q$. Retain the records with $h>q$. The sum of their differences is $H$. All $h$ candidate sites of each retained record are suppliers. Count the union of light sites on the pieces from each candidate opening through its closure, inclusive, to obtain $U$. This differs from the broader $W$ in the [joint audit](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/advance/joint), which also includes light candidates.

A **free lap** is a complete north-facing origin-to-origin lap strictly inside the gap, outside all those candidate spans. For each destination $z$ count the free laps on which both events occur.

1. At least one supplier is visited twice.
2. A centre adjacent to $z$ is visited twice. The centre is in $K$ for a ring-one destination and in ring one for a ring-two destination.

Each lap counts at most once per destination. These are the counts $k_z$. Two visits to a centre use all four sides, so the destination is visited. It need not be new or itself visited twice.

| Opening area | First interior clock | Closing clock, excluded | $H$ | $U$ | $s_{32}$ | $B_2$ |
|---:|---:|---:|---:|---:|---:|---:|
| 7,472,366 | 157,152,880,612 | 157,373,261,512 | 2,260 | 2,838,789 | 2,881,837 | 114,672 |
| 8,063,730 | 179,162,615,625 | 179,423,882,782 | 2,014 | 3,596,770 | 3,620,777 | 167,532 |

| Opening area | Free laps | Supplier doubles¹ | Centre doubles¹ | Joint laps | $I_3$ | With blocked laps restored | Ceiling $3B_2$ | Required $3H^2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 7,472,366 | 22,051 | 2,915 | 78 | 77 | 54,400 | 343,642 | 344,016 | **15,322,800** |
| 8,063,730 | 1,669 | 205 | 2 | 2 | 276 | 501,939 | 502,596 | **12,168,588** |

¹ Counts of free laps with at least one qualifying double of that kind. The centre must have a qualifying destination. Restoring the blocked laps keeps the two partial end pieces excluded.

The coincidence rate among free laps with a qualifying centre is **77/78** and **2/2**. Dropping the supplier condition altogether increases the free credit totals to 54,424 and 276. Restoring all complete laps gives almost the full two-ring capacity. The main obstruction is the number of available sites relative to $H^2$. The squares are 5,107,600 and 4,056,196. Both exceed $s_{32}$.

The [earlier joint study](https://github.com/lcww1/turmite-lean/tree/c4ed13bae311e7c92715c306a3c8eda235ba4492/studies/short-sweep/advance/joint) already identified the two exceptional gaps and the failure of the parent overflow-square estimate. The new scan computes $U$, the simultaneous visits and their clipped contributions. Both examples still satisfy the earlier linear target $64O\le s$. Neither decides the polynomial footprint question.

## How four single visits force a coincidence

On a complete lap each cell is read zero, one or two times. Compare the low bit of each symbol at the two returns. It changes exactly at the single visits. On each row, list those sites from left to right and pair the first with the second, the third with the fourth, and so on. **Every cell strictly inside a pair is double. Every cell strictly between pairs is empty.** The same test works on columns.

Here is piece 194 of the gap at area 3,830,724. It starts at clock 50,136,821,904 and runs for 260 moves. In row $y=-2$ the only single visits are at $x=-11,-6,-2,1$.

```text
x             -11 -10  -9  -8  -7  -6  -5  -4  -3  -2  -1   0   1
single sites    •                   •               •           •
visits          1   2   2   2   2   1   0   0   0   1   2   2   1
                        ↑                                   ↑
                      centre                             supplier
```

The supplier $(0,-2)$ and the core centre $(-9,-2)$ belong to different pairs. The centre forces a visit to $(-9,-1)$, just to its north. That destination has 23 gap departures. [CreditSlice.lean](../TurmiteLean/Parity/CreditSlice.lean) proves the two double visits, the empty cell at $(-5,-2)$, and the exposure from the four singles and the stated supplier, geometry and clock-window inputs.

Why does this work? A frozen tile joins adjacent sides, so the two horizontal sides count the two possible arcs exactly once each. Their occupancy sum is the visit count. Crossing a single site toggles the edge occupancy. Across a double or an empty site it stays fixed. The far edge is unused because a lap is finite. Equivalently, a site is double precisely when **both open rays** along either axis contain an odd number of singles. This omits the tested cell itself. A double also propagates along any side-connected path that avoids the singles. The two endpoints need not belong to the same such component to be double together.

[CreditRays.lean](../TurmiteLean/Parity/CreditRays.lean) proves the edge identity, finite cutoff and reconstruction from the change mask. [CreditIntervals.lean](../TurmiteLean/Parity/CreditIntervals.lean) proves the two interval rules. [CreditLaps.lean](../TurmiteLean/Parity/CreditLaps.lean) connects them to physical departure clocks and proves the equivalence with the existing exposure predicate, for complete interior laps of block-aligned walks. These results use the existing frozen-lap correspondence. Reflection symmetry is unnecessary.

## What separate counts can force

Partition the free laps into disjoint classes $g$. In each class count $m_g$ laps with **no** double at a supplier, and $b_{gz}$ laps with a qualifying double at a centre for $z$. No joint counts are needed. At most $m_g$ of the latter laps can miss a supplier. Therefore

```math
F_3=\sum_z\min\left(3,\sum_g\max(0,b_{gz}-m_g)\right)
\le I_3\le 3B_2\le 3s_{32}.
```

[CreditBudget.lean](../TurmiteLean/Parity/CreditBudget.lean) proves this inequality. In particular, $3H^2\le F_3$ suffices for the original heavy cost. This is an implication. It supplies no lower bound on the number of suitable centre laps in future gaps.

[CreditOptimal.lean](../TurmiteLean/Parity/CreditOptimal.lean) proves sharpness given these counts, even with the actual list of supplier laps fixed. For each destination, put its centre occurrences on supplier-free laps first. The resulting Boolean schedule attains the lower bound simultaneously for every destination. Physical laps impose further constraints on which destinations can occur together. Sharpness concerns the information in the counts alone.

### The tightest earlier gap

At area 3,830,724 the 1,671 free laps include 163 with a supplier double, 129 with a centre double and 61 with both. The 1,048 incidences reach all 209 destinations. If $n_j$ counts destinations exposed by exactly $j$ laps, Lean proves the accounting identity

```math
I_3 + 3n_0+2n_1+n_2 = 3B_2.
```

Here $n_0=0$, $n_1=11$ and $n_2=12$, giving $I_3=593$ against $3\cdot14^2=588$.

Grouping by exact lap length forces only 567 credits. Refining each class by its number of single sites forces **592**. There are 214 classes, 158 of which contain just one lap. Singleton classes alone yield 584. Across the whole census they suffice in 840 of the 841 successful cases. Two more classes suffice to cross the target.

| Moves | Singles | Gap-relative pieces | Laps missing a supplier | Extra credits after clipping |
|---:|---:|---|---:|---:|
| 260 | 160 | 194, 310 | 0 | 6 |
| 164 | 92 | 661, 1082 | 0 | 2 |

Each of eight destinations already had two credits from singleton classes. The two classes contribute eight extra credits in total. The first pair completes the third credit for $(-10,-2),(-9,-1),(-7,-1),(-9,0),(-7,0),(-10,1)$. The second does the same for $(8,-1),(8,0)$. [CreditExamples.lean](../TurmiteLean/Parity/CreditExamples.lean) recomputes the capped totals and the eight coordinates from the [site-by-class table](llrr_lap_range_evidence/credit_examples.csv). The table also covers area 1,098,584, the only other historical failure of grouping by length alone. A class with only one lap reveals the coincidence directly. The refined counts have limited predictive power for a new walk.

## What the census establishes

We apply the proposed fallback only when $U<H^2$, as in the [supplier-lap test](llrr_supplier_laps.md#how-much-overlap-is-tolerable). There are already 1,533 gaps with $H^2>B_2$ among the original 26,118 positive-heavy rows. In the extension, 450 of the 6,479 positive-heavy rows miss the three-credit test if it is imposed unconditionally. In 384 of them $H^2>B_2$. Dropping the condition on $U$ therefore changes the question substantially.

| Sample | $H>0$ | $U<H^2$ | $3H^2\le I_3$ among these | Forced by length alone | Forced by length and singles |
|---|---:|---:|---:|---:|---:|
| Through 120 billion | 26,118 | 719 | 719 | 717 | 719 |
| Next 60 billion | 6,479 | 124 | 122 | 122 | 122 |
| Combined | 32,597 | 843 | 841 | 839 | 841 |

The gap spanning the 120-billion cut has $H=0$. The gap spanning 130 billion is included in the joint audit. The gap still open at 180 billion is excluded. The finite tables inherit the earlier screening for positive older gains. The extra grouping and radius tests were developed using these data.

**How local is the pairing?** Measure the greater of the distances to the two enclosing singles. Allow the better axis separately for a supplier and a centre, but require them on the same lap. For each destination and lap take the cheapest such pair of witnesses. Count at most three distinct laps per destination. In the tight historical case radii 1 through 5 give 284, 517, 576, 590 and 593 credits. Radius four covers all 719 historical demands. It also covers all 122 successful cases in the extension. Both axes reproduced the double sites on all 3,249,673 free laps, totalling 287,755,086 site-lap pairs with two visits. Endpoint rank still uses the entire row or column. A short interval need not be identifiable from a local patch alone.

**Why the coincidence looks so strong.** In every one of the 843 gaps, the joint count is more than twice the mean obtained by randomly permuting the supplier flag among the free laps. For $n$ laps with $p$ supplier and $q$ centre flags this reference mean is $pq/n$. The observed total is 34,938 compared with about 7,265 under this mixing. Recompute the reference separately within each gap and each power-of-two range of lap lengths, then add. The reference rises to about 39,808 and the observed count is below this reference in 796 gaps. In the tight historical gap the two means are 12.58 and 64.68, against 61 observed. Lap length accounts for much of the association. The comparison is descriptive and gives no independence assumption or dynamical lower bound.

[CreditCensus.lean](../TurmiteLean/Parity/CreditCensus.lean) checks the residual keys, the clipped accounting, the joint-count comparison against twice the unstratified reference, and the lists of missed demands. The length-conditioned comparison uses the separate [summary calculation](../scripts/summarize_credit.py).

## Where to go next

For this approach to prove an eventual square bound, one must first rule out further gaps with $H^2>s_{32}$. In both failures the candidate pieces already cover most of the light sites, and even complete coincidence on every available lap would be inadequate. A more direct approach to the area problem asks whether large outward demand forces **linearly** many distinct departure sites. The [radial assignment study](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/advance/joint) tests a quota of 64 per outward unit. A proof there could avoid the failed intermediate square and use the full footprint, including the heavy sites.

**Follow-up through 250 billion steps.** The [radial expansion theorem](llrr_radial_expansion.md) now gives an unconditional round-trip bound and reduces the eventual linear target to bounding the aggregate shortage in dense radial bands.

## Scope of verification

The geometric theorems concern complete laps in the existing block-aligned LLRR formalism. The blank field satisfies the hypotheses. The two-ring upper bound for arbitrary [supported incidences](../TurmiteLean/Parity/SupplierOverlap.lean) also applies if witnesses from partial laps are allowed. [CreditExtension.lean](../TurmiteLean/Parity/CreditExtension.lean) proves that the measured heavy costs and light population bounds alone preclude any such assignment in the two examples. The obstruction holds for every positive cap $r$ if the target is scaled to $rH^2$.

The kernel checks the numerical statements on the extracted tables. It does not execute 180 billion transitions. Identification of the positive gaps, the clocks, actual return states, classifications, and the histograms used in the numerical tests are replay inputs. The local piece 194 proof states explicitly which of these inputs it uses. The results extend the discovery-gap estimates. They make no changes to the reconstruction theorem or its hypotheses.

The [extension scan](llrr_lap_range_evidence/credit_extension.csv) gives both ring sizes, free and unrestricted counts and alternative credits. `raw` allows any complete lap with a qualifying centre, `open` restricts to free laps, `touch` also asks for at least one supplier read, and `I3` asks for two. `odd` and `even` clip separately by the parity of the canonical return index. `inclusive` allows all complete laps with both doubles. Each variant still counts a destination once per lap before clipping.

The [residual table](llrr_lap_range_evidence/credit_radii.csv) includes the number of single and double sites summed over free laps, the radius tests `r1` to `r8`, and the lower bounds from different partitions. `w256`, for example, uses the integer quotient of the lap length by 256. `exact` uses length, `shape` uses length and the number of singles. `alone` and `shared` restrict the latter to classes of size one and size at least two, respectively. They are clipped separately. The [length counts](llrr_lap_range_evidence/credit_lengths.csv) use intervals $[\mathrm{lo},2\,\mathrm{lo})$ with power-of-two lower endpoints. The [example table](llrr_lap_range_evidence/credit_examples.csv) omits zero centre counts.

## Reproduction

For a short check, run from the repository root. The [summary script](../scripts/summarize_credit.py) independently rebuilds the 695,503 departures at area 3,830,724 from the existing [compact turn tape](llrr_rotor_sync.md#short-reproduction). It checks the four singles on piece 194 and every nonzero site-by-class entry there. The same script checks the [census arithmetic](llrr_lap_range_evidence/credit_summary.txt).

```sh
ev=docs/llrr_lap_range_evidence
python3 -B scripts/summarize_credit.py "$ev" "$ev"
lake build
lake env leanchecker -v
```

The longer check uses a new output directory and the [pinned joint audit](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/advance/joint). Set `joint` to the local directory containing its `plans`, `output` and `later` subdirectories. The [input reader](../scripts/credit_inputs.py) verifies the five source hashes. The [phase scan](../scripts/credit_scan.cpp) restarts all matching and light-site counts at each opening. The first anchor precedes the gap across 130 billion. For the preceding windows the scan reverses phase and pose and checks its round trip. Reversal cannot recover discovery history at phase-zero sites. Those early windows use the supplied discovery clocks.

```sh
set -eu
ev=docs/llrr_lap_range_evidence
out=out/credit
mkdir -p "$out"
mkdir "$out/old" "$out/new"
python3 -B scripts/credit_inputs.py "$joint" "$out/inputs"
for name in scan tape singles
do
  c++ -std=c++17 -O3 "scripts/credit_$name.cpp" -o "$out/$name"
done
cd "$out"
cp inputs/earlier.txt p1
awk '$1 < 7472366' inputs/later.txt > p2
awk '$1 >= 7472366 && $1 < 8063730' inputs/later.txt > p3
awk '$1 >= 8063730' inputs/later.txt > p4
./scan inputs/start.bin p1 > first.csv
./scan inputs/start.bin p2 > second.csv
./scan inputs/first.bin p3 > third.csv
./scan inputs/second.bin p4 > fourth.csv
cat first.csv > credit_extension.csv
for f in second third fourth
do
  tail -n +2 "$f.csv" >> credit_extension.csv
done
cd ../..
cmp "$out/credit_extension.csv" "$ev/credit_extension.csv"
```

The [independent walk](../scripts/credit_tape.cpp) starts from blank with north pointing towards decreasing array indices. It checks discovery clocks for the selected gaps and records only the initial and final poses and the turns. The [direction audit](../scripts/credit_singles.cpp) reconstructs older matches from equal turns and lap parity. It rebuilds $H,U$ and both rings. It reconstructs all doubles from single sites independently in both axes, checking them against the physical path. The archived earlier tape and the new blank replay agree byte for byte on the 719 original gaps. The independent replay uses the same selection of gaps as the phase scan.

```sh
"$out/tape" blank "$ev/sync_scan.csv" "$out/old/turns.bin" "$out/state.bin" > "$out/old/poses.csv"
"$out/tape" "$out/state.bin" "$out/credit_extension.csv" "$out/new/turns.bin" unused > "$out/new/poses.csv"
"$out/singles" "$out/old" "$ev/spread_scan.csv" "$out/old/lengths.csv" "$out/credit_examples.csv" "$ev/spread_repeats.csv" > "$out/old/radii.csv"
"$out/singles" "$out/new" "$out/credit_extension.csv" "$out/new/lengths.csv" "$out/new/examples.csv" > "$out/new/radii.csv"
for part in radii lengths
do
  cat "$out/old/$part.csv" > "$out/credit_$part.csv"
  tail -n +2 "$out/new/$part.csv" >> "$out/credit_$part.csv"
done
python3 -B scripts/summarize_credit.py "$ev" "$out" > "$out/credit_summary.txt"
for f in credit_examples.csv credit_radii.csv credit_lengths.csv credit_summary.txt
do
  cmp "$out/$f" "$ev/$f"
done
```
