# Signed-pair cancellation in the blank LLRR walk

Column $x=0$ ends the 194,005-lap plateau with **38 more westward failed pairs than eastward ones**. Many laps retrace a left-right reflected path seen elsewhere in the plateau. A second calculation, using crossings of the two cuts beside the column, recovers the exact signed surplus. Applied to all rows and columns, it gives $P=527{,}345$ on 2,538,664 opening cells.

Lean also proves a bound for **every subinterval of a discovery gap** from a single measurement of raw traffic in the enclosing gap. A replay from blank through clock 24,857,712,405 covers all 2,538,664 completed gaps in that prefix, including intervals that start or end mid-lap. The all-scale conjecture $P\le 2m$ remains open. [Lean theorems](../TurmiteLean/Parity/SignedCutSurplus.lean) · [Earlier alignment obstruction and replay provenance](llrr_flexible_alignment.md)

## Why column zero ends at −38

The plateau runs from clock 24,802,392,524 to 24,857,629,432, north-facing at the origin at both ends. Each of 96,964 laps has a positive east-minus-west departure count on column zero, totalling +119,778. The other 97,041 laps contribute −119,831. The raw column imbalance rises as high as +447 and falls as low as −501 at lap boundaries before finishing at −53.

A left-right reflection of a full lap fixes column zero and reverses each horizontal exit. Lean proves that the raw signed column count changes sign. Matching each recorded direction word with its exact reflection, at most once per occurrence, pairs off **160,706 laps**. Those matches remove 84,785 units of net eastward traffic and the same amount of westward traffic. The other 33,299 laps contribute +34,993 and −35,046. This matching uses observed paths across the entire plateau. It concerns raw departures, so a local pair can straddle a lap boundary. [Reflected column theorem](../TurmiteLean/Parity/SignedCutSurplus.lean) · [Lap-word matching](../scripts/match_reflected_laps.py)

There is a way to read the same residual directly from the lattice. An eastward departure from column zero crosses its right cut. A westward departure crosses its left cut. Since the walk is closed, westward crossings of the left cut equal eastward crossings of that same cut.

| Column-zero measurement | Signed contribution |
| --- | ---: |
| Eastward crossings of the right cut, between 0 and 1 | 275,506 |
| Eastward crossings of the left cut, between −1 and 0 | 275,559 |
| Net of all horizontal departures on column zero | −53 |
| Net of the unmatched local exits on column zero | +23 |
| Net carried by failed pairs, in exits | −76 |
| Net carried by failed pairs, in pairs | **−38** |

Successful local pairs contribute zero. Each failed pair contributes two identical exits. Subtracting the signed unmatched exits therefore gives $(-53-23)/2=-38$. This agrees with the independent completion count of 50,314 eastward and 50,352 westward failed pairs. Local pair slots restart at the plateau opening and run continuously across all its laps. [Cut records](llrr_cut_surplus_evidence/plateau-cuts.csv) · [Completion records](llrr_flexible_alignment_evidence/plateau-lines.csv)

## Summing the surplus over all lines

For a column or row of coordinate $z$, let $C_z$ count positive crossings between $z$ and $z+1$ on its axis (east for columns, north for rows). Write $g_z=C_z-C_{z-1}$ and let $u_z$ be the signed net of the unmatched exits on that line. Within each site's chronological quartet we pair reads 1 and 3, and 2 and 4. A final three-read block leaves only the middle read unmatched.

On a closed trace Lean proves $2p_z=g_z-u_z$, where $p_z$ is the signed difference of positive and negative failed **pairs**. On an open trace one adds $\mathbf{1}_{\mathrm{finish}\ge z}-\mathbf{1}_{\mathrm{start}\ge z}$ on that axis. Taking absolute values **before** summing gives the exact total $2P$. Column +1 retains 53,080 westward pairs while column −1 retains 52,507 eastward pairs. Their contributions add to $P$ even though their signs oppose. [Line and total identities](../TurmiteLean/Parity/SignedCutSurplus.lean)

Write $G=\sum |g_z|$ and $T=\sum |u_z|$ across both axes. Let $O$ sum $\min(|g_z|,|u_z|)$ on the lines where the two signs agree. Lean proves the closed-walk identity

$$2P+2O=G+T.$$

| Closed plateau opening | Area $m$ | Cut variation $G$ | Tail variation $T$ | Overlap $O$ | Signed pairs $P$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 332 | 64 | 240 | 44 | 35 | 107 |
| 912,684,372 | 368,482 | 163,682 | 14,858 | 8,429 | 80,841 |
| 13,812,255,476 | 1,802,580 | 642,586 | 41,434 | 24,116 | 317,894 |
| 24,802,392,524 | 2,538,664 | 1,064,450 | 58,682 | 34,221 | 527,345 |

Each site supplies at most two unmatched exits, so $T\le 2m$. Thus $G\le 2m$ suffices on a closed interval. The 64-cell example shows why that sufficient condition cannot hold uniformly. There $G=240>128$ and subtracting the overlap brings $2P$ down to 214. Lean checks the 64-cell cut counts on the actual blank walk and the late arithmetic on the exported per-line cut table. Replay identifies the late table with the physical walk. [64-cell witness](../TurmiteLean/Parity/PairedDepartureExample.lean) · [Late table witness](../TurmiteLean/Parity/SignedCutWitness.lean)

## A bound for every subinterval

Fix one enclosing gap. For each line $k$, track the signed count $A_k(j)$ of **all** departures on that line from the gap opening up to physical time $j$, including the empty prefix. Define

$$R=\sum_k\big(\max_j A_k(j)-\min_j A_k(j)\big).$$

For any subinterval $I=[i,j)$ its raw net on line $k$ is $A_k(j)-A_k(i)$. Its magnitude is at most that line's prefix range. Let $s$ be the number of distinct departure sites touched anywhere in the enclosing gap. At most $2s$ exits can be unmatched in $I$, even when local pair slots start afresh at $i$. The theorem `signed_pairs_le_sites_add_half_range` gives

$$P(I)\le s+\lfloor R/2\rfloor.$$

The range is measured once per enclosing gap. The extrema on different lines can occur at different times. The theorem allows arbitrary endpoints, with no lap-count, origin-return or corner assumption. [Physical subinterval theorem](../TurmiteLean/Parity/SignedCutSurplus.lean)

On the entire physical gap $[24{,}802{,}372{,}946,24{,}857{,}712{,}405)$, replay gives $s=1{,}576{,}974$ and $R=1{,}249{,}996$. Therefore **every subinterval has $P\le 2{,}201{,}972$**, below even the opening area $m=2{,}538{,}664$. This includes the highlighted plateau, its corner-free suffix and all partial-lap intervals in the gap. [Gap measurements](llrr_cut_surplus_evidence/long-gaps.csv)

| How the blank replay settles the $2m$ bound for every subinterval | Completed gaps through clock 24,857,712,405 |
| --- | ---: |
| Gap length at most $4m$. Each pair consumes two departures. | 2,537,980 |
| Longer gaps with $s+\lfloor R/2\rfloor\le 2m$ | 683 |
| Direct enumeration of every subinterval, resetting the local slots at its opening | 1 |
| **Total** | **2,538,664** |

The exceptional gap is $[312,1111)$ on 64 cells. Its range bound is 202 pairs against a budget of 128. Enumerating all 319,600 nonempty slices gives a maximum of **112**. The entire gap has $P=111$ and its complete-lap plateau has $P=107$. The final clock of the scan is the next discovery. Each gap begins immediately after a first-ever departure and ends just before the next first-ever departure. [Gap scan and exhaustive fallback](../scripts/scan_cut_ranges.cpp) · [All 684 long gaps](llrr_cut_surplus_evidence/long-gaps.csv)

An all-scale proof still needs a restriction from the evolving LLRR field on how far the line counts can move before the next discovery. One concrete target is to bound $s+\lfloor R/2\rfloor$ on sufficiently large, long gaps. The 64-cell gap requires its own argument, and the exact overlap identity is available when the range estimate overspends. The established conditional duration bounds remain $6m^2$ for closed intervals and $8m^2$ for arbitrary endpoints. [Duration reduction](llrr_paired_departures.md)

A follow-up bounds the extra range between lap returns, isolates the contribution of singly visited sites and tests the range criterion itself through 50 billion moves. [Lap geometry and the remaining drift estimate](llrr_lap_prefix_ranges.md)

## Reproduce

Run from the repository root with the pinned Lean toolchain and a fresh output directory. The earlier replay produces the direction tapes from blank. The gap scan separately walks from blank and checks each gap as it closes.

```sh
lake build
mkdir -p out/cuts/tapes
c++ -O3 -std=c++17 scripts/replay_alignment_windows.cpp -o out/cuts/replay-windows
c++ -O3 -std=c++17 scripts/count_cut_surplus.cpp -o out/cuts/count-cuts
c++ -O3 -std=c++17 scripts/scan_cut_ranges.cpp -o out/cuts/scan-ranges
out/cuts/replay-windows out/cuts/tapes > out/cuts/tapes/windows.txt
out/cuts/count-cuts out/cuts/tapes/24802392524.bin 19578 55236908 0 0 0 out/cuts/plateau-cuts.csv
cmp out/cuts/plateau-cuts.csv docs/llrr_cut_surplus_evidence/plateau-cuts.csv
out/cuts/count-cuts out/cuts/tapes/24802392524.bin 0 55339459 553 -393 0
python3 -B scripts/match_reflected_laps.py out/cuts/tapes/24802392524.bin 19578 55236908
out/cuts/scan-ranges 24857712405 > out/cuts/long-gaps.csv
cmp out/cuts/long-gaps.csv docs/llrr_cut_surplus_evidence/long-gaps.csv
```

The late physical-gap direction tape has SHA-256 `3b5924a56ef79ffed5fec8e2e8da80f89b9413067bd8baf02ad2c3c799b18a2e`. Each byte is one exit with N=0, E=1, S=2, W=3. [Earlier independent direction replay](../scripts/verify_alignment_replay.cpp)
