# Returning home in LLRRL and the layer-25 forecast in LRRLL

**Liam Welsh (lcww1) · December 2026 · Prepared with OpenAI Codex**

[Interactive report](VIEW.html) · [Proof and open problem](PROOF.md) · [Reproduction](REPRODUCE.md) · [Kernel summary](kernel.txt) · [Data audit](audit.txt)

## LLRRL · How much remains to prove?

Both proposed home-trip bounds survived **6 trillion moves**. We proved all-time statements for six groups of heights. Whether either bound holds at every height indefinitely is open.

At each site two possible faces meet. Charge the farther face the first time one of its inward sites switches on read three. Let F(k) count these distinct faces beyond height k. Let M(k) count earlier trips from home that reached at least k. Count a trip only after the next departure, regardless of how many times it climbed to k. The two proposed inequalities are F(k) ≤ M(k)+2 and 2F(k+1) ≤ M(k).

| Evidence | First test A | Second test B |
|---|---:|---:|
| Largest overall shortfall or ratio | 10 faces versus 8 trips at move 328 | 37 faces versus 81 trips at move 51,809 |
| Starting heights proved in Lean for every time, local three-height test | 1–3 | 1–3 |
| Starting heights where the replay has reached the permanent threshold | 1–34 | 1–33 |
| Checks before threshold, cumulative | 3,902 | 4,114 |
| Of these, new between 3 and 6 trillion | 203 | 214 |
| Minimum new surplus of trips | 10 | 44 |

A local test counts only trips whose maxima lie in a band of three heights. The corresponding three shells have a fixed number of possible faces. Once there are enough earlier trips even for that many faces, the band is safe forever. The Lean proofs for heights 1–3 use no run files. The larger ranges depend on the replay and the general stopping theorem. Each individual band can be closed, but the whole exterior has no last band.

The tightest fresh margins in both tests occurred at **3,862,555,296,442**. The switch at (−3,−38) activated the ninth face in the relevant range. At k=37, A had at least 19 trips for nine faces. At k=36, B had at least 62 for 18 required. The most recent newly secured bands were A at 34 by move 4,901,321,623,838 and B at 33 by move 5,457,004,176,834. [Band evidence](evidence/six/bands.csv) · [Global counts](evidence/six/density-home.csv)

**New reduction in Lean.** At each check we can choose a width of one, two or three heights. It is enough to show that one of the three works. For k ≥ 4 the six-trillion replay had 7,824 such checks. Only 16 needed all three heights, two for A at 5 and fourteen for B at 7. A separate 60,000-move replay reproduced every one. All 16 came on just six home trips while the third shell was still empty. All 417 fresh checks worked at width one. [Formal reduction](src/Flexible.lean) · [Why three are needed](src/Fifth.lean) · [All comparisons](evidence/six/flexible.csv)

**Next proof target.** For k ≥ 4, when one height and two heights both fall short at a new activation, prove that three heights always suffice. Either uniform statement would give both logarithmic growth and repeated home departures. If departures cease, both whole-exterior bounds must fail eventually at every fixed height. [Reduction](src/Outer.lean) · [End-of-trip equivalence](src/EndTest.lean) · [Replaying the formal proof](REPRODUCE.md)

## Why the first assignment failed

Of 2,396 representatives through six trillion moves, 13 must remain unmatched if each must take a distinct home trip reaching one level below its shell strictly between first and third reads. There are 218 faces sharing 205 eligible trips. A matching attains that deficit. Allowing the trip to fall one further level short made all 2,396 fit, using the earliest unused eligible trip with no reassignment. Giving each exact-depth trip two places worked too. These are finite observations.

* By move 288 six faces share five trips. By 740,060 the union has grown to 216 faces with 204 places. [Small replay](evidence/small.txt)
* The early prefix led to an expectation of 12 misses. Completion of the original 1.5-trillion replay revealed a thirteenth at move **712,660,710,175**. The representatives at (−35,1) and (−35,−1) shared one eligible trip reaching 34. Its three climbs all belonged to trip 40,482,374,666. Two trips reached 33. A 32,038,522,880-move continuous replay matched every byte of the end state. [Trace](evidence/pair/replay.txt) · [Obstructions](evidence/six/obstructions.csv)
* The separate, previously published assignment at each individual boundary was extended from 1.5 to **3 trillion**. All 45,211 earlier choices were preserved. All 3,902 new choices fitted, with 98,226 distinct physical switch times checked in total. Peak interval load stayed 8/9. The independent 17V ≤ 2Y test passed on 5,526,373 exterior events with 28,524 direct evaluations. [Per-boundary results](evidence/test/limits.csv) · [Colour test](evidence/test/flags.csv)

## LRRLL · Which forecast was closest?

Layer 25 first qualified at **move 10,764,037,500,988**. The face (−5,25) brought the visit count to 1,960,351, strictly above 1,960,350. The site was (−6,25), heading west on old colour 3. The ant turned left and landed at (−6,24), facing south. The preceding visit was four moves earlier and the next one was one move later.

| Rate source | Predicted move | Observed minus predicted | Error |
|---|---:|---:|---:|
| Same rule, LRRLL | 10,740,207,478,995.970 | +23,830,021,992.030 | +0.2218767% |
| LLRRL | 10,758,745,403,655.123 | +5,292,097,332.877 | +0.0491888% |
| Four phases pooled | 10,696,438,963,134.696 | +67,598,537,853.304 | +0.6319724% |

All three passed the [declared ±1% test](evidence/lrrll/forecast.txt). The other walk, LLRRL, supplied the closest forecast this time. CPU, Radeon Vulkan and Apple Metal checked 5,722,046 blocks from 6 to 12 trillion. A continuous one-step CPU replay covered 12,884,901,888 moves around the threshold. Golly 5.0 matched both states immediately around qualification and the endpoint of the crossing block. The counts entering the replay are inherited from the cumulative chain. [Short block](evidence/crossing.txt) · [Continuous check](evidence/continuous.txt) · [Golly](evidence/gollyfinal.txt) · [Terminal counters](evidence/lrrll/terminal.csv) · [Next forecast](forecast26.txt)

At twelve trillion, layer 25 had 2,185,591 visits. Layer 26 had 1,166,651 of the 2,038,751 needed. The next same-rule forecast is move **20,970,291,886,777** to the nearest move. The walk ended at (6,−2) facing south.

## Westward progress

Radius 53 first appeared at move **6,719,958,685,197**, landing at (−53,32) facing west. The previous strip survived 4,176,190,142,414 untouched moves. Against the translated radius-52 path the first different turn was at offset 106, the first changed position at 107 and the predicted break at 110. All matched. Radius is measured on sites and is distinct from pre-turn face height.

The 50-cell ascending pass began at move 8,016,328,927,034 and ended at 8,016,328,927,131 on x=−53. The five earlier such passes began only 145 to 761 moves before the next landing. Radius 54 had still not appeared by twelve trillion moves, 3,983,671,072,966 moves after this pass began. This rules out a short fixed delay from the extra pass. The [radius-54 forecast](evidence/after53.txt) specifies the geometry without a deadline. [Full comparison](evidence/survival.csv) · [Rare reads](evidence/lrrll/edge.csv)

The results were prepared independently by Liam Welsh (lcww1) with OpenAI Codex, building on Josh Miller’s RRRLL proof and Tim McNamara’s work on shifted phases and crossings. See [sources, credits and limits](REPRODUCE.md).
