# A counterexample to the flexible alignment bound

On the blank LLRR plateau from move **24,802,392,524 to 24,857,629,432**, pairing consecutive failures with the cheaper of two alignments on each coordinate line leaves **6,132,395** failed pairs. The opening footprint has **2,538,664** cells, so the proposed $2m$ budget is **5,077,328**. Full signed cancellation leaves $P=527,345$. The counterexample rules out this particular sufficient condition for the quadratic duration bound. The original conjecture $P\le 2m$ remains open. [Previous definition of the alignment test](llrr_paired_visit_order.md)

The follow-up accounts for the 38-pair residual on column zero using reflected laps and cut crossings, and gives a bound for every subinterval of the surrounding gap. [Signed surplus and prefix ranges](llrr_signed_cut_surplus.md)

## What survives on one line

Use the physical clock at which each failed local pair completes. On a column, write $+$ for an eastward failure and $-$ for a westward failure. On a row use north and south. Let $n$ be the number of signs. Of the sign changes between consecutive entries, let $u$ count those on edges $(1,2),(3,4),\ldots$ and $v$ those on edges $(2,3),(4,5),\ldots$. The two alignments cost $n-2u$ and $n-2v$ pairs, including their possible singleton endpoints. Hence the exact flexible cost is

$$F_\ell=n-2\max(u,v).$$

For a nonempty line with $E$ equal-sign neighbors this is also $1+E-|u-v|$. The two parities partition the $n-1$ edges of the word. Every sign change saves two pairs if its parity is chosen; equal-sign neighbors never give such a saving. In particular, aligning separately on every line only helps to the extent that the two change counts differ. Lean proves both identities for each physical line word, and sums the first identity to give an exact test for the total budget. Its traffic functions count individual exits, two per failed pair. [Exact line and total identities](../TurmiteLean/Parity/FlexibleAlignment.lean)

There is an exact comparison with full signed cancellation. If $p$ and $q$ count the positive and negative failures on the line, its full signed cost is $|p-q|$. Flexible pairing misses $\min(p,q)-\max(u,v)$ cancellations, at two pairs each. On column $x=0$ of the counterexample, $p=50,314$, $q=50,352$, $u=27,094$ and $v=26,857$. That nearly balanced column costs **46,478** under flexible alignment and **38** under full cancellation. Across all lines the two costs differ by **5,605,050** pairs. Even after the best alignment has done its work, opposite signs remain available for another 2,802,525 cancellations. A proof of the signed bound could count these longer-range cancellations or estimate the positive-minus-negative surplus directly. [Lean excess identity](../TurmiteLean/Parity/FlexibleAlignment.lean) · [All 3,127 line records](llrr_flexible_alignment_evidence/plateau-lines.csv)

## What lap geometry controls

A canonical lap is a walk between successive north-facing returns to the origin. At distinct times in one canonical lap the same cell cannot have the same exit direction twice. Lean connects a failed pair's completion clock to its actual departure, then proves that any set of distinct completion clocks in one lap, on one line and in one specified direction, has at most as many elements as there are footprint cells on that line. With both signs allowed, Lean proves the distinct completions in **one** lap total at most $2m$. The proof injects each completion into its departure cell and exit sign. The local pairs may have begun before the lap. [Completion clocks](../TurmiteLean/Parity/PairedVisitOrder.lean) · [Per-lap capacity theorem](../TurmiteLean/Parity/FlexibleAlignment.lean)

The plateau spans 194,005 laps on the same footprint. Its words contain 4,985,580 equal-sign adjacencies whose endpoints completed in one lap, and 1,209,299 that straddle a lap boundary. These counts include overlapping neighbor edges. There are 3,127 active lines and the sum of the parity imbalances $|u-v|$ is 65,611. The nonempty-line identity gives $3,127+4,985,580+1,209,299-65,611=6,132,395$. Within one lap the equal signs use different cells. Later laps can use the same cells again. Any proof for $P$ must accommodate the opposite signs that the adjacency test leaves unmatched.

## Replay and scope

The 64-cell case is the earlier kernel-checked control. The next three windows were selected by duration and area from the November plateau ledger: the earliest maximal complete-lap plateaus longer than $14m$, $16m$ and $18m$, respectively. Their enclosing maximal discovery gaps were checked independently, with pair slots reset at each gap opening. This selection supplies a witness; it does not locate a first violation.

| Plateau opening | Area $m$ | Budget $2m$ | Flexible, plateau | Flexible, discovery gap | Full $P$, plateau |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 332 | 64 | 128 | 111 | 121 | 107 |
| 912,684,372 | 368,482 | 736,964 | 620,217 | 623,110 | 80,841 |
| 13,812,255,476 | 1,802,580 | 3,605,160 | 3,499,882 | 3,513,012 | 317,894 |
| 24,802,392,524 | 2,538,664 | 5,077,328 | 6,132,395 | 6,145,632 | 527,345 |

The six departures from footprint corners on the last plateau all occur in its first lap. Removing that lap leaves **194,004 consecutive corner-free laps** from 24,802,581,512 to 24,857,629,432. Restarting both the local pair slots and the line alignments there leaves **6,107,696** pairs against the same budget of 5,077,328. Its full signed cost is 527,552. Corners are measured against the ever-departed footprint. A cell is a corner when at least one horizontal neighbor and at least one vertical neighbor are absent.

The last physical gap is $[24,802,372,946,24,857,712,405)$. Its closing departure discovers a new cell. It has $P=527,574$. The earlier observations through 200 million moves concerned a shorter prefix of the same orbit. [Replay with footprint, lap and discovery checks](../scripts/replay_alignment_windows.cpp)

Lean verifies the general algebra, the per-lap injection, and the arithmetic obstruction on the exported line table. The identification of this late table with the blank walk is computational. A second blank replay used alternating horizontal and vertical moves and matched every one of the **55,339,459** direction bytes in the physical gap. A separate Python implementation formed the actual sign words, grouped them with both offsets and reproduced all eight totals in the comparison. Golly 5.0 additionally matched the head and nonzero substrate at offsets 2, 8 and 32 from the late plateau opening, using the exact opening colours within a radius-32 square. This short seeded check covers only those local endpoints. [Lean table witness](../TurmiteLean/Parity/FlexibleAlignmentWitness.lean) · [Second blank replay](../scripts/verify_alignment_replay.cpp) · [Independent grouping and trace hashes](../scripts/audit_flexible_alignment.py)

## Reproduce

From the repository root, use a fresh output directory. The full replay runs from blank through the 24.86-billion-move witness. A trailing argument of `1` to `replay-windows` selects just the small control.

```sh
lake build
mkdir -p out/flex/tapes
c++ -O3 -std=c++17 scripts/replay_alignment_windows.cpp -o out/flex/replay-windows
c++ -O3 -std=c++17 scripts/count_alignment.cpp -o out/flex/count-alignment
out/flex/replay-windows out/flex/tapes > out/flex/tapes/windows.txt
python3 -B scripts/audit_flexible_alignment.py out/flex/tapes
out/flex/count-alignment out/flex/tapes/24802392524.bin 19578 55236908 0 0 0 0 0 out/flex/late-lines.csv
cmp out/flex/late-lines.csv docs/llrr_flexible_alignment_evidence/plateau-lines.csv
```

The final command checks every published line row. To repeat the second blank replay, compile `scripts/verify_alignment_replay.cpp` with the same flags and pass it the late gap tape followed by a fresh snapshot directory. It checks every exit and the corner-free suffix independently, and emits the four cropped states used for the Golly comparison. Each tape contains one byte per departure in the physical gap, encoded N=0, E=1, S=2, W=3. Both alignment counts and all local pair slots restart when the tested interval begins.
