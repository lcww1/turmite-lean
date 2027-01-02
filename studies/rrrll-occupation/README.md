# How much time does blank RRRLL spend far from home?

Liam Welsh · 2 January 2027 · [Lean proof](Occupation.lean) · [Axiom report](verification.txt) · [Replay](replay.sh)

**More than 99% of the first trillion moves start within 49 rooms of home.** The bound holds for every initial site and heading when all cells start at phase zero.

Home is the unit square on the right of the initial incoming edge. Each room is labelled by its northwest corner. Distance is the larger absolute coordinate difference between room labels. Write F(T,k) for the number of moves starting at distance at least k among times 0 through T−1. For every T ≥ 0 and k ≥ 1, `WordAnt.Occupation.farTime` proves

    F(T,k) ≤ 2 (26/29)^(k−1) T + 740/3.

**The additive term vanishes if the ant is in its initial room at time T.** This is `farTimeAtHome`. The site, heading and board can differ from their initial values. In both theorems Lean uses k = j+1.

| Room distance at least | Miller’s formula, rounded down | New upper bound |
| ---: | ---: | ---: |
| 50 | 325,093,387,345 | 9,489,037,446 |
| 100 | 105,685,710,536 | 40,363,824 |
| 134 | 49,224,555,629 | 985,508 |

The table uses T = 10¹². Lean checks the last column in `trillion`. [Josh Miller’s RRRLL theorem](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/Solution.lean#L158-L164) gives (44/45)^k T + 115, which can still be better close to home or for short prefixes. The [maximum displacement theorem](../rrrll-193/) independently rules out any room beyond 193 through move 10¹². Whether the fraction of moves at home converges remains open.

## Credit

Josh Miller’s [*Homing Ants*](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) supplies the right-hand room model, odd-corner invariant, crossing prices, local certificate method and underlying Lean development. His [licence](LICENSE) and [notice](NOTICE) accompany this extension. The argument builds on Liam Welsh’s signed cuts and the [straight-cut bounds](../rrrll-193/README-194.md). Codex developed and formalised the extension to occupation times. The 775,448 inherited certificate rows are unchanged.

## From a first arrival to an arbitrary prefix

Choose a signed coordinate relative to the first room. For each j ≥ 0 consider rooms strictly above j. Write Vⱼ for the number of reads with **both** incident rooms at height at least j, including reads that turn right. Let Cⱼ count left turns touching the region strictly above j, E the number of entries and δ the indicator that the walk ends inside.

The [excursion proof](../rrrll-193/RoundTrack.lean) controls the cost even while a trip is in progress. The new lemma `prefix36` keeps that intermediate inequality before specialisation to a record. An unfinished trip costs at most 92 units. [Entry and exit balance](../rrrll-193/Balance.lean) gives the second line. For the third, the left turns at each site account for at most two fifths of its reads, including unfinished periods.

    13 Vⱼ₊₁ + 36 E ≤ 31 Cⱼ + 92 δ
    Cⱼ + δ = Cⱼ₊₁ + 2 E
    5 Cⱼ ≤ 2 Vⱼ

Substitute for 36 E and apply the third inequality at both depths. This gives

    29 Vⱼ₊₁ ≤ 26 Vⱼ + 370 δ.

For either coordinate the two signs together count exactly T reads at depth zero. At most one sign ends inside, so the accumulated error is at most 370/3 per coordinate. When the final room is home, every δ vanishes.

If the current room is at distance at least k, one signed coordinate has height at least k. The opposite room at the site differs by one in that coordinate. Both therefore have height at least k−1. Adding the bounds for the two axes proves the result.

## Reproduction

Run `bash replay.sh` from this directory with Git, elan and the [193 study prerequisites](../rrrll-193/README-194.md). The script replays the 193 study against Miller’s pinned checkout, checks this extension and compares its axiom reports. To reuse an existing build, set JOSH to the absolute path of the pinned Homing Ants checkout and BASE_BUILD to the absolute directory containing Result193.olean. Additional dependency directories can be supplied on LEAN_PATH.

The publication check used Lean 4.37.0. It rebuilt the 21 modules of the 194 and 193 extensions from source against the compiled 204 dependencies, then checked Occupation.lean. The repository’s default Lake build and GitHub workflows cover separate targets.
