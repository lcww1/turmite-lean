# LLRRL at 48 trillion moves and the layer 28 forecast for LRRLL

**Liam Welsh (lcww1) · 1 January 2027**
[Earlier study and forecasts](../before-read/) · [Conditional Lean argument](PROOF.md) · [Reproduction](REPLAY.md)

The two walks start on a blank square grid at (0, 0) facing north. Each move reads the current colour, turns, advances the colour cyclically and moves forward one site. Move numbers start at one. The head and colour recorded for a move are those just before its turn.

| Rule | Last move | Main result | Still open |
|---|---:|---|---|
| LLRRL | 48,000,000,000,000 | Shell 42 opened. A first-read test failed again, while all 170 new second-read tests passed. | Whether the two home-trip bounds always hold, and whether the radius has logarithmic order. |
| LRRLL | 81,019,708,571,648 | Layer 28 qualified 0.0404366% later than the same-rule forecast. | The eventual growth rate and the date of the next expansion. |

These are finite computations. [Lean](proof/src/RiseBudget.lean) proves a sufficient condition for logarithmic growth and continued home departures in LLRRL. Its hypothesis for future time remains open. No simulation output is a Lean axiom.

## LRRLL · A forecast tested without refitting

The first qualifying visit is number 2,195,551, strictly above 78,400 × 28 + 350. It occurred on **move 79,279,151,638,129**, at (−4, 28), heading north, reading 3. The preceding visit at (−4, 27) and the following visit at (−5, 28) occurred one move either side. All three correspond to the same face (−4, 28).

| Predictor [fixed in advance](https://github.com/lcww1/turmite-lean/blob/031e0adfe74ab3852f39f6e265264e25cd15580e/studies/before-read/forecast28.txt) | Forecast, rounded | Observed minus forecast | Relative error |
|---|---:|---:|---:|
| LRRLL | 79,247,106,807,856 | +32,044,830,273 | +0.0404366% |
| LLRRL | 80,217,427,840,701 | −938,276,202,572 | −1.1696663% |
| Four other phases combined | 76,606,811,813,761 | +2,672,339,824,368 | +3.4883841% |

Only the same-rule predictor landed within 1%. One successful prediction does not establish an asymptotic law. We stopped at the first full stage beyond all three 1% windows. The radius stayed at 53. There was no pre-turn visit at x ≤ −47 during this extension. Layer 28 reached 2,243,228 visits, layer 29 reached 1,197,504 and needs 2,273,951. [Score](evidence/score.txt) · [Continuous scalar replay](evidence/continuous.txt) · [Golly](evidence/golly.txt) · [All layers](evidence/lrrll/terminal.csv)

## LLRRL · When to count an owner

An outer face on shell s is the owner of two possible reading sites. Count it once at the first read of either site, once when either site gets a second read (reservation), and once when either site gets a third read (activation). The first activation opens the shell. A trip is numbered by the outward departure from the home face. Only strictly earlier home trips pay for a decision. A trip with exact peak k is counted once, however many times it reaches that height.

One proposed test asks whether the number of owners on shell s reaching a given read threshold is at most the number of earlier home trips peaking exactly at s−2.

| Threshold | New decisions after 24 trillion | Failures | Least surplus |
|---|---:|---:|---:|
| First read | 159 | 1 | −1 |
| Second read | 170 | 0 | 17 |
| Activation | 154 | 0 | 31 |

At **47,672,892,179,274**, (−7, −42), heading east, colour 0, the 44th distinct owner on shell 42 was touched. Only 43 previous trips peaked at 40. The current trip peaked at 41. Only 17 owners were reserved and two were active. This late example of a known failure separates two possible proof strategies. The first-read deficit is still present at the endpoint. It does not violate either original home-trip inequality. [Trace with Golly checks](evidence/shortfall/shortfall.txt) · [All new decisions](analysis/observed350/reserve.csv)

The first reservation on shell 42 was at (41, −4), move 25,722,163,429,750. Shell 42 opened at (1, 41) on move **36,443,304,270,411**, trip 2,084,900,074,515. The delay was 10,721,140,840,661 moves. Earlier exact peaks at heights 41 through 37 numbered 8, 33, 77, 144 and 269. Thus the four-level version of the full-capacity test again fell short of 168, while the five-level version passed. [Openings](evidence/fortyeight/arrivals.csv)

The first contact with shell 43 came two moves later, at (2, 42). At 48 trillion moves it had four sites read once, no reservation and no opening. The [contact test](analysis/contact/signal.csv) passed all 18 comparisons on that shell, with 12 required. The separate nine comparisons due at the opening remain untested.

## Why this phase is still interesting

The reflection of LLRRL is **RRLLR**. Shifting the starting colour everywhere changes infinitely many sites. Josh Miller’s [finite-start RRRLL theorem](https://github.com/josh150/rrrll-finite-starts) therefore gives no direct upper bound here. In his [Homing Ants](https://github.com/josh150/homing-ants) count the first pair of Ls in RRLLR has two outside Rs, below even the relaxed threshold of three. His room model and earlier formalisation underpin this project.

Tim McNamara’s [driven squares](https://github.com/timClicks/turmite-autoresearch/blob/579df36e48ff787f7daa49b020192503c4d84a7e/experiments/active/2026-12-rrrll-shifts/DRIVEN_LAYER.md) show why local crossing accounts alone need care. Here the counts retain the order of completed excursions in a single continuous walk. We have no proof yet that this order forces the required margin. See also the [public discussion of the shifted rules](https://github.com/nasqret/langton/issues/1#issuecomment-8258380296).

Research and verification assisted by OpenAI Codex. Claude Code and Gemini via Antigravity contributed independent strategy reviews. See the [project reuse terms](../../REUSE.md), [Miller notice](MILLER-NOTICE) and [licence](MILLER-LICENSE).
