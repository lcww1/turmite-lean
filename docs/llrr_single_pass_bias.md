# Which single passes reinforce each other?

Pair consecutive departures at a cell starting when its LLRR symbol is 0 or 2. If the lap indices differ by an **even** number, the exits are opposite. If they differ by an **odd** number, the exits are identical. This holds even when the ant skips the cell for many laps. A return is a north-facing arrival at the origin and the initial lap has index 0. [Lean proof of the pair law](../TurmiteLean/Parity/LapBias.lean#L469)

This gives a smaller object to bound. Count only the reinforcing pairs at the moment they complete, with a sign for their direction. Write $C$ for the sum of the ranges of those running counts over the rows and columns. If a discovery gap opens on $m$ cells and uses $s$ of them, Lean proves

$$R\le 2C+2s,\qquad C\le 2(m-s)\ \Longrightarrow\ s+\lfloor R/2\rfloor\le 2m.$$

The second premise held for all 2,838 measured long gaps above area 94 in the 50-billion-move census. Proving that it holds eventually on the blank orbit remains open. [Physical range theorem and transfer to the original signed surplus](../TurmiteLean/Parity/SinglePassPairs.lean) · [Measurements](llrr_lap_range_evidence/bias.csv)

[The spatial follow-up](llrr_spatial_cancellation.md) proves when two receivers of the same predecessor cancel, measures the effect of their timing and tests groups of up to 16 or 32 eligible sites.

## How the lap clock reaches a single cell

Each physical edge has a counter. At a return, the crossing parities agree along the entire frozen origin curve. The axis edge has been crossed exactly once per completed lap. In lap $i$, each edge on the curve is crossed once, so its counter **just before the step** is still its opening count, of parity $i\bmod 2$. Every reuse of that edge therefore has the opposite lap parity from its previous use. A first departure can only occur on an even lap, since all incident counters of a cell unvisited at the opening are zero. Thus the odd laps in a discovery gap are complete. The proof uses the existing half-edge model, its return-history certificate and the one-lap realisation. It works for block-aligned starts, which include blank. [Crossing and discovery theorems](../TurmiteLean/Parity/LapBias.lean) · [Return history](../TurmiteLean/Parity/History.lean)

At a fixed site there are two possible outgoing edges. Their counts sum modulo two to the current symbol parity. At phase 0 or 2, the two counts have the same parity. Taking the first exit flips just that edge's parity. Neither outgoing count can change again until the next departure from this site, since checkerboard orientation prevents arrival through either edge.

- If the next lap index has the **same parity**, only the unused exit has the required counter parity. The pair cancels. A double visit within one lap is the zero-delay case.
- If the next lap index has **opposite parity**, only the first exit has the required counter parity. The pair contributes two identical departures.

The rotor stays fixed within this pair, so reinforcement also requires arrivals from the **same neighbouring cell**. After two reads the rotor flips. If the very next pair at that site reinforces in the same direction, its two arrivals must come from the opposite neighbour. For example, four consecutive westward exits from phase 0 require arrivals heading north, north, south, south. This connects the persistence of a bias to the order of arrivals from two other cells. [Predecessor and reversal proofs](../TurmiteLean/Parity/SinglePassPairs.lean#L207)

## Bounding the ordinary signed range

On a column count east as $+1$ and west as $-1$. On a row count north as $+1$ and south as $-1$. The raw range $R$ sums each line's maximum minus minimum running count over **all** physical prefixes, including the empty prefix. A gap starts immediately after a discovery departure and ends just before the next one.

For $C$, use the true phase at each site when the gap opens. If it is 1 or 3, leave the first departure at that site unpaired. Then group consecutive reads two at a time, recording $+1$ or $-1$ on the second departure of each reinforcing pair. Opposite exits contribute zero. The older surplus $P$ pairs reads two slots apart within quartets and may restart its slots on any subinterval. The new quantity $C$ is evaluated once on the enclosing gap. [Definitions and prefix proof](../TurmiteLean/Parity/SinglePassPairs.lean) · [Original surplus](llrr_paired_departures.md)

Subtract twice the completed-pair score from each site's raw count. The residual always stays within one unit of a fixed centre. The centre is the signed leading unpaired departure if present, and zero otherwise. Before that departure, even the empty prefix lies within one unit of the centre. Afterwards only a pending first read can move the residual away from the centre. Each site belongs to one line, so summing the residual widths costs at most $2s$. This proves the range inequality for arbitrary LLRR starting fields. The identification of reinforcing pairs by lap parity uses block alignment.

For every subinterval $I$ of the gap, the earlier prefix theorem and the new estimate give

$$P(I)\le s+\lfloor R/2\rfloor\le 2s+C.$$

The Lean theorem allows the endpoints of $I$ to cut through laps and through local blocks. [Subinterval theorem](../TurmiteLean/Parity/SinglePassPairs.lean#L241)

## The late gap

The interval $[24{,}802{,}372{,}946,24{,}857{,}712{,}405)$ encloses 194,005 full laps and two partial laps. Its 55,339,459 moves split as follows. [Independent direction-tape counts](llrr_lap_range_evidence/paired_tapes.csv)

| Difference between the lap indices | Pairs | Contribution |
| --- | ---: | --- |
| Zero | 13,454,355 | Opposite exits |
| Positive even | 4,297,409 | Opposite exits |
| One | 2,458,235 | Identical exits |
| Odd, at least three | 6,931,274 | Identical exits |

The remaining 1,056,913 departures are unpaired. Of 9,389,509 reinforcing pairs, almost three quarters span at least three lap indices. On column zero the next-lap pairs contribute a net $-125$ and the more widely separated pairs contribute $+92$. The resulting $-33$ pairs and $+15$ unpaired exits give $2(-33)+15=-51$ raw exits. The earlier 38-pair result used different local slots over just the closed plateau. [Earlier column-zero accounting](llrr_signed_cut_surplus.md)

Across all lines, taking absolute values of the final signed pair counts gives 528,523. Allowing different extremizing times on each line gives **$C=619{,}093$**. The touched-site count is 1,576,974 out of 2,538,664, so the available allowance $2(m-s)$ is 1,923,380. The resulting bound $2s+C=3{,}773{,}041$ covers every subinterval against $2m=5{,}077{,}328$.

## A second bound from just one parity of laps

Let $E$ and $O$ denote one line's running signed counts on even and odd laps respectively. The difference $E-O$ telescopes. Give each positive exit one unit when its edge counter is odd, and each negative exit one unit when its counter is even. Every use on lap $i$ changes this sum by $(-1)^i$ times the departure sign. The total range of $E-O$ across lines therefore costs at most one unit per distinct directed exit in the gap, independently of the number of laps. The proof works both at physical steps and at the gap endpoints and returns. [Alternating range bound](../TurmiteLean/Parity/LapBias.lean#L339)

The ordinary count is $2O+(E-O)$ or $2E-(E-O)$. For the late gap on column zero, the return-sampled ranges of $E$ and $O$ are 475 and 474, respectively. The difference has range 126 and the ordinary count has range 948. The two parities can sustain a large common bias even when their difference stays small.

Let $A$ sum the return-sampled ranges of $E-O$. For each line add up the positive odd-lap drifts, do the same for the magnitudes of negative odd-lap drifts, and take the larger total. Sum those maxima over lines to obtain $Q_{\rm odd}$. Double visits cancel in every drift. For $H$, take each line's largest minority-direction count in any one lap piece, then sum. The earlier within-lap estimate gives

$$R\le 2Q_{\rm odd}+A+2H.$$

This holds for either choice of parity. On the late gap $A=161{,}133$, $Q_{\rm odd}=1{,}856{,}155$ and $H=241{,}643$. [One-parity proof](../TurmiteLean/Parity/LapBias.lean#L402) · [Within-lap estimate](llrr_lap_prefix_ranges.md)

## What remains open

Both $C\le 2(m-s)$ and $s+Q_{\rm odd}+\lfloor A/2\rfloor+H\le 2m$ failed only at areas 16, 34, 64 and 94 among the 2,842 completed gaps longer than $2m+1$ in the census. The closest pass for the first test was at area 400, with $C=128$ against 134. The raw range criterion itself failed only at 64. The short gaps satisfy it by duration alone. The unfinished final gap is excluded. Lean checks the two finite exception lists from the joined CSV rows. The measured values and their correspondence to the blank trajectory come from replay. [Finite arithmetic](../TurmiteLean/Parity/SinglePassWitness.lean) · [Original gap clocks and ranges](llrr_lap_range_evidence/measured.csv)

A local rotor can keep reinforcing in one direction if the two neighbours keep supplying arrivals in alternating pairs. The open question is how many such sequences can coexist on a line before another discovery. The observed cutoff of 94 supplies a finite test case for that question.

## Reproduce

Run from the repository root. The scan uses the opening and closing clocks of the published long gaps. It checks the discoveries, opening areas, lap partitions, touched sites and previous range statistics while reading the true symbol phases. The second program recovers alignment from the turn sequence alone for the four independent gap tapes. Two successive turns at the same site agree exactly when the first read was in an even phase. A single isolated departure is always unpaired. [Direction tape generation](llrr_flexible_alignment.md#reproduce)

```sh
lake build
mkdir -p out/bias
c++ -O3 -std=c++17 scripts/measure_lap_bias.cpp -o out/bias/measure
out/bias/measure docs/llrr_lap_range_evidence/measured.csv > out/bias/bias.csv
cmp out/bias/bias.csv docs/llrr_lap_range_evidence/bias.csv
c++ -O3 -std=c++17 scripts/check_single_pass_pairs.cpp -o out/bias/check
out/bias/check out/flex/tapes > out/bias/paired_tapes.csv
cmp out/bias/paired_tapes.csv docs/llrr_lap_range_evidence/paired_tapes.csv
```
