# LLRRL at 24 trillion moves and LRRLL at 48 trillion

**Liam Welsh (lcww1) · 30 December 2026 · Prepared with OpenAI Codex**

[Home-trip proofs](LLRRL.md) · [Layer 27](LAYER27.md) · [West column](WEST.md) · [Reproduction](REPRODUCE.md)

| Question | Result | Evidence |
|---|---|---|
| When did LRRLL layer 27 qualify? | **40,793,387,052,172**. Our prior estimate was late by 39,628,049,373 moves, an absolute relative error of 0.0970490%. | [Signed scores](evidence/crossing.txt) · [Continuous check](evidence/continuous.txt) |
| Are both LLRRL home-trip bounds proved? | For all heights and times through move **38,724,000**. Indefinitely at every height remains open. | [Lean](proof/src/ReachMore3.lean) |
| Would we know where to look for a first failure? | A necessary warning is visible before a read. All 1,960 relevant post-prefix activations through 24 trillion passed. | [Lean](proof/src/BeforeRead.lean) · [Data](evidence/twentyfour/precheck.csv) |
| Was the late debt repaid? | The second replacement trip became eligible **2,401,050,841 moves** before the next shell opened. | [Replay](evidence/recovery.txt) |
| Is there a simpler route to logarithmic growth? | A sufficient comparison once per shell. It is proved at shells 6–20 and passes all measured openings through 41. | [Implication](proof/src/FirstShell.lean) · [Prefix](proof/src/Cleared20.lean) |
| Did the west frontier advance? | No. The radius remained 53. The predicted long exit requires at least **94 returning pairs**, followed by the two exit reads. | [Conditional theorem](proof/src/Landing.lean) · [Endpoint](evidence/validation.txt) |

The LRRLL endpoint is (0,−2) facing north. Layer 27 has 2,490,394 visits. Layer 28 has 1,329,846 of the 2,195,551 needed. Applying the same forecast rule gives **79,247,106,807,856** moves as the next prospective crossing. [All three forecasts](forecast28.txt). No physical moves beyond the requested endpoints are included.

LLRRL and LRRLL are different starting phases of the same cyclic rule. Shell activations in LLRRL measure distinct owners. Visit counts in LRRLL measure all pre-turn face visits with multiplicity. They are separate experiments.

## Credits and provenance

Liam Welsh (lcww1), with OpenAI Codex. This extends the [published shared-height study](https://github.com/lcww1/turmite-lean/tree/f04080c2d499fcbd7c41d5228011400d263193bc/studies/shared-height). The LLRRL work builds on Josh Miller’s RRRLL formal model at `281f753996d91165139c4d9750fe4defdf0fe660`, our [phase-one reflection](https://github.com/lcww1/turmite-lean/tree/f04080c2d499fcbd7c41d5228011400d263193bc/studies/llrrl), and questions from Tim McNamara’s [shifted-phase crossing research](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/CONTINUITY.md). The new finite runs, conditional results and predictions are this study’s. Golly provided independent RuleLoader endpoint checks. [Project licence](TURMITELEAN-LICENSE) · [Miller licence](MILLER-LICENSE) · [Notice](MILLER-NOTICE).
