# Which return pays for a face?

Liam Welsh (lcww1) · LLRRL · 28 December 2026 · Prepared with OpenAI Codex

The new statement is [partial_growth](src/TripStrict.lean). At every first site-radius record, it is enough that a fixed positive fraction of the boundary rings admit the assignments described below, up to a fixed additive constant. This would imply logarithmic site radius on the physical clock. **The existence of those assignments at arbitrarily large records remains open.** The data check a stronger finite statement.

## The clock

Start the blank literal LLRRL walk at (0,0) facing north. The x-axis points east, the y-axis north. Move i is the read at completed time i−1. A read advances colour modulo five, turns according to the old colour and moves once. The pre-turn face is (x + [S or W], y + [E or S]). Physical L keeps the face, R switches it. The two faces incident to a site have even coordinate sum. Their radii in the maximum norm differ by one. The larger is the site’s ring, max(−x,x+1,−y,y+1). The farther face owns that site. The site-radius records use max(|x|,|y|), a different quantity.

Our [reflection](https://github.com/lcww1/turmite-lean/tree/396e1322c87e13c38cc2fb4b1e0bc19c77a313e3/studies/llrrl) uses Josh Miller’s RRRLL, with physical site (x,y) represented by (−x,−y) and phase c shifted to (1+c) mod 5. The Lean variable `pixel` starts at 1. The shifted infinite background is outside Miller’s finite-start theorem.

For boundary k = d+1, let Y count the switches on ring k. Write C_d for the total on rings strictly larger than d. Thus C_d = Y + C_(d+1). Trip h begins at switch 2h−1 on ring k, leaving face radius d for d+1. It ends at switch 2h, back at d. The number of trips started is E = ⌈Y/2⌉. The last may be unfinished. An exterior site has ring strictly greater than k. Every read there occurs on a trip and leaves Y unchanged. [Trip clock and exact dates](src/TripClock.lean)

## The distinct completed trips test

1. For every exterior face with an owned site read at least three times, take the first owned site to reach three reads. Ties are impossible. The third read is its first switch.
2. Let a and c be the numbers of the trips carrying this site’s first and third reads. Assign the face one trip h with **a < h < c**. Both the departure and return of h must have occurred strictly between those reads.
3. Use each trip only once on a given ring. The assigned trip need not touch the site. The claim is an accounting argument about actual moves. It gives no physical influence from the assigned trip to the site.

A site’s net cost after n reads is 5 times its number of switches minus 2n. By residue modulo five the costs are (0,−2,−4,−1,+2). A positive contribution requires at least four reads. S_k is their signed sum over all exterior sites. If F faces have representatives then there are at most 2F sites with at least four reads. This follows from the two inward ports of the owner, including the corner case. Hence S_k ≤ 4F.

Every assigned trip has both crossings, so 2F ≤ Y. Consequently **S_k ≤ 2Y**, with no additive allowance. The earlier budget theorem gives

    70 C_(d+1) ≤ 69 C_d + 140.

The representative of an existing face never changes. Restricting an assignment to earlier representatives therefore certifies every earlier prefix on that ring. This is why a terminal matching is useful even if the history is long. A retrospective matching need not be a prediction. The later test additionally freezes all earlier choices.

* [Owners, monotonicity and multiplicity](src/TripFaces.lean) · [Actual switch times, prefix restriction and contraction](src/TripReturn.lean)
* [General Hall criterion](src/TripHall.lean) · [Shortest violation](src/TripTests.lean) · [Strict version and growth implication](src/TripStrict.lean)

## What is left to prove

Each representative offers the integer interval [a+1,c−1]. First exclude empty intervals. The necessary and sufficient condition on one ring is that every consecutive block of trips contains at most its length in intervals **wholly contained** in it. Counting those that merely intersect the block would give a different test.

A shortest violation must have at least two confined intervals starting at its left endpoint, at least two ending at its right endpoint, and a confined interval spanning every internal split. Otherwise shortening the block or cutting it in two yields a shorter violation. Lean proves these reductions. A possible route is to control pairs of simultaneous first reads and pairs of simultaneous first switches in **trip time**, then bound the intervening overlaps. A failure on a single ring would disprove the strongest version. The positive-fraction theorem would remain available.

## Why the first read matters

At move 114 the home ring has eight represented faces and eleven started trips. The eligible trips lie between 2 and 10 inclusive. All eight fit. No second read of the relevant sites occurred before trip 5, so postponing the start until after the second read leaves only trips 6 through 10. [TripSmall.lean](src/TripSmall.lean) checks the blank walk directly and proves feasibility and failure. Its explicit assignment may differ from the greedy certificate. [Physical moves](evidence/small.csv)

At move 332 a different idea already fails. There are 27 exterior sites with four reads and only 26 trips. Thirteen of these sites were read on just four trips, numbered 11, 24, 25 and 26. Lean rules out even three places per trip if the charge must go to a trip that touched the site. [TripExample.lean](src/TripExample.lean)

## Where counting sites overcharges

At moves 48,866,595,910 and 48,866,595,912, sites (29,12) and (28,13) receive their fourth reads. On each of rings 1 through 23 the eight reads belong to a single trip. Across ring 23 this is trip 9,029, from move 48,866,595,832 to 48,866,595,925 inclusive. Ring 24 splits the reads between trips 4,862 and 4,864. The last two reads of each site have opposite headings, so these are not the earlier double-parallel passages.

Their owners (30,12) and (29,13) already have representatives (29,11) and (28,12), first switching at 48,866,595,851 and 48,866,595,861. Each representative had been prepared over a much longer interval. The signed exterior total on ring 23 at the later fourth read is −1,387. The collision refutes a particular assignment rule. It creates no positive net excess there. [94 moves](evidence/common.csv) · [Read dates](evidence/shared.csv)

Eleven other sites received all their first four reads during two home trips, 5,400,082,255 and 10,767,125,499. That forces at least six places per incident trip. The two short segments are [here](evidence/first.csv) and [here](evidence/second.csv). The largest obstruction using only third or fourth reads is even larger. These restrictions differ from assigning a completed intervening trip.

## Secondary bounds and provenance

For separate first-to-fourth site intervals, q places per trip with b additional places shared over the ring give S_k ≤ qY + q + 2b. In particular, q=1 and b=2 give 60 C_(d+1) ≤ 59 C_d + 190. The [spare-place result](src/TripSpare.lean) and [general deficiency test](src/TripDefect.lean) cover arbitrary finite eligibility sets. [Site budget](src/TripBudget.lean) · [Contact-only variant](src/TripDirect.lean)

The earlier [return study](https://github.com/lcww1/turmite-lean/tree/396e1322c87e13c38cc2fb4b1e0bc19c77a313e3/studies/return-costs) treats flagged faces, clear gaps and controlled starts. Here the bound covers every possible positive site cost, including opened and interrupted cases, by its actual owner. The old visible count V may include false positives at spare ports. We check the old inequality separately. We do not equate V to F.

The finite schedules, event logs and large runs are computational evidence outside Lean. The kernel checks the general implications and the two small blank-walk examples. [Rebuild and data checks](REPRODUCE.md)
