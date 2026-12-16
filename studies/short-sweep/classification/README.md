# Which lengths still need a blank-start proof?

**[The current list has 31 lengths below 65](../advance/nine/data/remaining-low.csv).** The [combined reduction](../advance/) now includes lengths 41, 45 and 9.

## Earlier two-branch comparison

At this stage 34 lengths remained below 65. For the word with n−2 copies of L followed by RL, all 58 measurements from n = 7 through 64 give least period 56n − 52. The result at 65 is 5,132. To establish 65 as the first exception by this method, the [34 outstanding rows](below65.csv) still needed proofs at that stage. A simulation of a transient and a kernel proof from blank have different evidential status.

## Two proof branches with a common starting point

The [earlier reduction](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_finite.md) leaves 608 lengths between 7 and 689. Both developments below use exactly that starting list. The coordinate system, starting state and least-period claim agree.

| Development | Cases proved from that list | Left in its own theorem | Left below 65 |
|---|---:|---:|---:|
| [Fast replay and reuse](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/docs/single_right_reuse.md) | 24 | 584 | 44 |
| [Low lengths and exact onset](https://github.com/lcww1/turmite-lean/blob/b52e73a11718d31acadf0cab404f02cb7e20aae1/docs/single_right_low_16.md) | 16 | 592 | 35 |
| [Union of the verified cases](pending.csv) | 34 distinct | 574 | 34 |

The [six duplicates](overlap.csv) are 14, 30, 33, 49, 50 and 53. In particular, 12 belongs to the first batch and can be removed from the second batch's queue. Across the two branches, 24 of 58 lengths below 65 and 109 of 683 through 689 are covered. The earlier cases 65, 143 and 283 and the proof for n ≥ 690 are unchanged.

The last line is a **ledger reconciliation**. [ReuseProgress](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/TurmiteLean/Highways/SingleRight/ReuseProgress.lean) and [LowComplete](https://github.com/lcww1/turmite-lean/blob/b52e73a11718d31acadf0cab404f02cb7e20aae1/TurmiteLean/Highways/SingleRight/LowComplete30_63_35_44_36_47_64_60_56_15_29.lean) are separate kernel-checked results. A single combined Lean theorem for the intersection is still to be built. Several generated modules for the same lengths have the same names. A joint development should keep one implementation of each duplicate and import the ten additional low lengths into the reuse development.

Run `python3 reconcile.py` here to verify the five tables, full rows at the intersection, both complements and all three derived lists. Add `--sources` from a clone with both histories to check the inputs byte for byte against the cited commits. The 34-case queue contains 8,871,568,768 completed rights at the recorded entrances. Start with 41 and 45 to compare cost, and test imports on the longest chain, 23, before scaling up.

[Physical onsets for 59 lengths](https://github.com/lcww1/turmite-highway-atlas/tree/main/data/sweep/single-right) · [Exact onset theorem](https://github.com/lcww1/turmite-lean/blob/b52e73a11718d31acadf0cab404f02cb7e20aae1/TurmiteLean/Highways/SingleRight/Onset.lean) · [Proof guide](../)
