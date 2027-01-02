# Blank RRRLL through a trillion moves and beyond

Liam Welsh · 2 January 2027 · Extension of the [204 proof](https://github.com/lcww1/turmite-lean/tree/926034c98c4b9128d6c8160ad44409978d027e13/studies/rrrll-204)

With all cells at phase zero, choose any initial site and heading. During the first trillion moves, the right-hand room stays within **194** of its initial label in each coordinate. The head stays within **195** of its starting site in each coordinate. Both bounds include both endpoints. Reaching room displacement 195 requires at least **1,028,095,487,193 moves**. The actual maximum is unknown.

[Result194.lean](Result194.lean) proves the trillion-move results and a bound for every time horizon. [Examples.lean](Examples.lean) checks the following instances in Lean. Each distance is the larger absolute coordinate displacement from the respective starting position.

| Moves | Room | Head |
| ---: | ---: | ---: |
| 10⁶ | 68 | 69 |
| 10⁹ | 131 | 132 |
| 10¹² | 194 | 195 |
| 10¹⁵ | 258 | 259 |
| 10¹⁸ | 321 | 322 |
| 10²¹ | 384 | 385 |
| 10³⁰ | 574 | 575 |

## Credit

Josh Miller’s [Homing Ants](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) supplies the right-hand rooms, odd-corner invariant, crossing prices, local certificate method and underlying Lean development. This study includes his [licence](LICENSE) and [notice](NOTICE). Liam Welsh’s face-parity argument supplies the signed line count. The [204 note](README-204.md) links the history of the earlier proofs.

Codex developed and formalized the paired-read and completed-excursion arguments here. Claude Code examined the sensitivity of the previous recurrence to local savings. agy independently reviewed the paired-read count and proposed exploiting the extra cost of odd entry counts. The proof below allows odd entry counts throughout.

## What saves ten rooms

The proof uses exactly the same 775,448 local rows as the 204 package. Two parity arguments extract more information from them. The first gave 201 as an intermediate result. The second gives 194. A refinement using the parity of the entry count extends the time guarantee at 194.

Fix a signed coordinate and stop at its first room height d ≥ 2 above the initial room. The cut j separates rooms at heights j and j+1. Write Sⱼ for the active-colour rooms above this cut. Let Cⱼ count left turns touching Sⱼ, Eⱼ count entries, and Vⱼ count reads at sites whose two incident active-colour rooms both have height at least j. The reads internal to Sⱼ are exactly Vⱼ₊₁. There is one more entry than exit, so

    Cⱼ + 1 = Cⱼ₊₁ + 2Eⱼ.

### Equal reads on a complete line

Consider an interior line separating room heights j and j+1 with 1 ≤ j ≤ d−2. The head starts and finishes off that line. A perpendicular arrival there is followed by an arrival along the line. The converse holds for the predecessor of any arrival along the line. The colour of the right-hand room is fixed, so the two arrival types correspond to opposite checkerboard colours of the sites. Each class receives exactly m reads.

There are 2Eⱼ−1 left turns on this line. At least one class contributes at least Eⱼ of them. At each site, every complete period has five reads and two left turns. The unfinished period has either no left turn or one left turn in four reads. Thus five times the left-turn count is at most twice the read count. Summing over the class with more left turns gives 5Eⱼ ≤ 2m. Since 2m is even,

    Vⱼ − Vⱼ₊₁ = 2m ≥ 5Eⱼ + (Eⱼ mod 2).

This gives at least five units of twice the reads minus five times the turns per complete interior line. The first-record line contributes at least nine by the earlier first-arrival argument. See [Stripes.lean](Stripes.lean), [EvenLine.lean](EvenLine.lean), [HorizonEdge.lean](HorizonEdge.lean) and [HorizonClock.lean](HorizonClock.lean).

### One more unit on every completed excursion

To raise the entry saving from 35 to 36, track

    Q = 13Vⱼ₊₁ + 36Eⱼ − 31Cⱼ

at every prefix. Outside Sⱼ, maintain Q ≤ 0. Inside, with current row budget c, maintain Q + c ≤ 92. An entry raises Q by five and has c ≤ 87. The existing table verifies the internal transitions. At exit c ≥ 60 and Q drops by 31, giving Q ≤ 1.

Now the right-hand room is back outside. All the counted reads pair up, so Vⱼ₊₁ is even. Each counted left turn changes the room height clipped at the cut by one. That height starts and ends at the cut after clipping, so Cⱼ is even too. Therefore Q is even and Q ≤ 0. This restores the outside invariant. The last excursion is still open. The verified terminal budget c ≥ 100 gives Q ≤ −8 for j ≤ d−2.

    13Vⱼ₊₁ + 36Eⱼ + 8 ≤ 31Cⱼ.

[ExcursionParity.lean](ExcursionParity.lean) proves both parity statements. [RoundTrack.lean](RoundTrack.lean) applies them. The argument uses the 35-unit entry rows directly and needs no stronger search result.

## Integer recurrence for every distance

Put Pⱼ = 26Vⱼ − 62Cⱼ. The cut inequality gives 52Eⱼ ≥ Pⱼ₊₁ + 78. On complete interior lines the read inequality gives

    Pⱼ ≥ Pⱼ₊₁ + 6Eⱼ + 62 + 26(Eⱼ mod 2).

Set N(1) = 1. At depth i = d − j − 1 ≥ 1, the induction has Cⱼ₊₁ ≥ N(i) and Pⱼ₊₁ ≥ 3N(i) + 71i + 46. At depth one the latter bound is 120, from the first-record line. Define

    k = ceil((3N(i) + 71i + 124) / 104)
    N(i+1) = N(i) + 4k − 3.

The price forces Eⱼ ≥ 2k−1. If Eⱼ equals 2k−1, the odd-entry bonus covers the gap in the weighted bound. In either case Cⱼ ≥ N(i+1). The weighted bound is needed only on interior lines, so no pairing assumption is made at the start.

The original blank-board clock at the starting cut gives 2T ≥ 5C₀ + 3d + 6. Thus [Horizon.lean](Horizon.lean) gives the following lower bound on the first arrival time.

    deadline(d) = ceil((5N(d) + 3d + 6) / 2).

| Height | N(d) | Earliest allowed move |
| ---: | ---: | ---: |
| 194 | 368,696,312,066 | 921,740,780,459 |
| 195 | 411,238,194,759 | 1,028,095,487,193 |

This recurrence alone cannot exclude height 194 through a trillion moves. [Rate.lean](Rate.lean) proves exponential growth of the time bound by clearing denominators in the estimate with base 29/26. For d ≥ 1 it gives

    11030 (29/26)^(d−1) ≤ 18 deadline(d) + 1038d + 9866.

## Reproduction

[Kernel report](verification194.txt) · [Theorem statements](Confirm194.lean) · [Full replay](replay.sh)

Run `bash replay.sh` to build the complete chain in a fresh directory. The dependency is Josh Miller’s pinned commit above with Lean 4.37.0. Set `JOSH` to a clean checkout of that commit to reuse its build. Allow substantial memory, disk and time for the tables. The research build reused compiled 204 dependencies and recompiled the eleven new modules in order.

Run `python3 horizons.py 1000000000000` to evaluate the recurrence. The four values after the requested move count are the room bound, head bound, N at the excluded height, and the first allowed move at that height. The optional `python3 check204.py` audits all the inherited rows. Neither Python program is used in the Lean proofs. Run `shasum -a 256 -c SHA256SUMS` to check the source files.
