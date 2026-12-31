# What the doubled ant remembers

[Read the illustrated paper](PAPER.md) · [Lean sources](Companion/) · [Reproduce both studies](../mirror-half-plane/#reproduce-both-studies) · [Reuse and attribution](../../REUSE.md)

For an ordinary ant with a known even-run rule, the north and south records of its doubled walk recover the original set of lap signatures. Finite multiplicities recover the histogram. Counts at multipliers 1, 2, 3 and 5 determine the number of distinct records at every positive multiplier.

## Proofs and experiments

| File | Result |
|---|---|
| [Decoder](Companion/Decoder.lean) | Recovery of signatures from unordered doubled rows, with a separate theorem for sets |
| [Sampling](Companion/Sampling.lean) | Denominators for nonparallel intersections and the four-value inversion |
| [Counts](Companion/Counts.lean) | Shared diagonal samples and the passage from intersection counts to distinct counts and positive multiplicities |
| [North-only example](verification/North.lean) | Two legal catalogue subsets with equal north support and different observation counts for RRLL |
| [Short comparisons](checks/coverage.py) and [results](checks/coverage.json) | 240 spellings, 3,360 direct comparisons including 2,400 holdouts, plus 378 catalogue histograms |
| [Longer replays](checks/large.py) and [results](checks/large.json) | Five finite coverage checks using the return times in the paper |

The [verification boundary](PAPER.md#7-verification-boundary) identifies the arguments proved on paper, including the general geometric reduction. The companion uses the [even dilation](../even-dilation/) and [corner counting](../corner-counts/) results. It shares a pinned Lean project with [Why every mirror lap closes](../mirror-half-plane/PAPER.md). The [Nanoda evidence](../mirror-half-plane/verification/) includes the additional RRLL example.

## Review and approval

Liam Welsh reviewed Draft 1.2 and approved it for publication on 31 December 2026. Claude Code and Google Gemini independently reviewed Draft 1. The [contributions section](PAPER.md#sources-and-contributions) records the role of *slow-ants* and the subsequent revisions.
