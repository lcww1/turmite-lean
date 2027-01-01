# From a possible loss on one trip to logarithmic growth

## A test using earlier trips only

Fix a peak cutoff k. At the start of the current trip, write N for the number of strictly earlier trips that reached k, F for the number that reached k+1, and E = N−F for the number peaking exactly at k. At this height the adjacent comparison is

    2(N + 1) ≥ 3(F + 1), or equivalently 2E ≥ F + 1.

Its margin is 2E−F−1. The value is constant during the trip. Upon the next home departure, a trip peaking below k has no effect, one peaking exactly at k adds two, and one reaching k+1 subtracts one. A nonreturning current trip is never added to the earlier counts.

**Where to look for a failure.** On the first rise to k+1 in a trip, flag the cutoff if N = 0 or the margin is exactly zero. At first this may seem to miss a negative margin. But when the first eligible trip peaks at k it makes the margin positive. If it goes higher, the empty case has already been flagged. Once the margin is nonnegative it can pass below zero only on spending the last unit. [RiseRisk](proof/src/RiseRisk.lean) proves that on reaching k+1 the comparison holds if no such flag has occurred up to that instant. The argument uses actual home departures, so a trip touching a height many times still counts once. A flag by itself is not a counterexample to logarithmic growth.

## Why the flags may be sparse

For n ≥ 0, consider the first contact with shell 25 + 3n. Use k from 23 through 22 + 3n. Lean uses the zero-based index d = k−1. At that time the face height is at least the shell number minus one, so every relevant cutoff has been crossed. Count each flagged cutoff just once, even if flagged repeatedly.

**Open hypothesis.** At each such first contact at most n distinct cutoffs in this range have ever been flagged by that time.

[Theorem sparse_result](proof/src/RiseBudget.lean) proves that this implies infinitely many home departures and radius Θ(log t). Indeed at least 2n adjacent ratios of the quantities N+1 are at least 3/2. The others are at least one by nesting. Two successes anywhere contribute a product of at least 9/4. Hence at least 2ⁿ is required for one plus the count of home departures. The previously proved geometry and lower growth bound give the conclusion. There is no supposition that consecutive successes must be evenly spaced.

This is a sufficient history test. It can flag a transient loss even if the ratio recovers by first contact. [EarlyDensity](proof/src/EarlyDensity.lean) and [FirstContact](proof/src/FirstContact.lean) also allow testing the ratios directly at first contact or first reservation, independently per shell. The contact, reservation and opening may involve different owners.

**Finite evidence.** Through 48 trillion moves we tested 5,348,947 distinct trip and cutoff pairs for k ≥ 23, from 2,493,481 trips reaching 24 or higher. No flag occurred. The smallest margin was 15, at k = 41 on trip 2,084,900,074,515, with eight exact peaks and no higher one among previous trips. The [table](analysis/risks48/rises.csv) uses trip numbers. The date of a trip’s final peak need not be the date of a lower crossing. At the six nontrivial sampled first contacts, 63 of 63 comparisons passed. At the five sampled first reservations 45 of 45 passed. The early tests and flag search are exploratory on these data.

## Other reductions and tests

- [Reserve](proof/src/Reserve.lean) proves that reservation strictly precedes activation. [SealedSmall](proof/src/SealedSmall.lean) closes the second-read comparison for shells 3–11 for all time. The full trace has 2,903 matching reservation decisions from shell 3. The unproved part starts at shell 12. [FirstRead](proof/src/FirstRead.lean) already gives a first-read counterexample at move 108.
- [Staircase](proof/src/Staircase.lean) uses a different test at the opening of shell 25+2n, with a factor of two across two heights. It gave 36 passes at the earlier sampled openings. All 17 additional diagnostic comparisons at shell 42 passed. The next sampled opening is 43.
- The [two-shell, dyadic and high-cut checks](analysis/choices.txt) specified before the extension had 618, 8 and 1,959 new comparisons. All passed. [OnlyEvents](proof/src/OnlyEvents.lean) gives the implications of the all-time conditions. The original A and B tests had [214 and 216 new comparisons](analysis/change.txt) with smallest margins 4 and 17. Forcing these same local budgets at reservation instead failed 22 and four times respectively.
- [Restricted matching](analysis/matches.txt) still needs capacity five in the full finite graph. Capacity four leaves six unmatched. The largest activation burst in the new segment was six and the overall maximum stays eleven.

The finite records do not prove the open hypothesis or either all-time A/B inequality. The earlier [Lean prefix through 38,724,000 moves](../before-read/) and [these 24 kernel-checked modules](proof/verification.txt) are separate from the long CPU and GPU evidence.
