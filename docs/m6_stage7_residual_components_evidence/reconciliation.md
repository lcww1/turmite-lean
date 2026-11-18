# Reconciliation of the blind Phase-0 derivation with the fixed statements and the sealed note (step 3b)

Working note of the Claude Opus 5.5 subagent (m6-stage7-residual-components), Phase A. Not the report.

Inputs (verified by sha256 inside the script):
- A/own_classification.md 16630042f183eae344ec744877ba7cdcedde856809fda42b6a315c7616194b85 (hashed and made read-only
  2026-11-18 13:27:20 GMT, before the sealed directory was first listed at 13:31:18 GMT);
- A/own_eval.lean 52fefd776ed15b968a600acfbb2328dd370f53c9f1dc7290849ca561fd0aa439 and A/own_eval.out
  5a4070210e79e0516cf29c03f1536fc1a163be964e6f1592ddd886dbee49421a (round R1, 13:23:56-13:24:01 GMT);
- SEALED/statements_s9.md 777b44b5fe4a78d14881585a88f5cc9ab7ddbce2d11bd0dfe93c685802772926;
- SEALED/sealed_note.md 252c52723be3936cb4de5d599183c4ea47f835bc97d3209480d0f0b7418041a0.

Method: A/reconcile.py (python3 -I; reads files only, writes nothing), run at 13:33:39 GMT, exit 0, output
A/reconcile.out. Its only cell computations are Python transliterations of [D1], [D2], of my scratch fields own6 and
own7 and of the right-hand sides of [S5] and [S10], on the box [-8, 7]^2 and on [-30, 29]^2 minus that box; all other
items compare text and the recorded Phase-0 outputs E1-E17. Nothing about a stage beyond 7 is formed.

Result: 41 items, 41 AGREE, 0 DIFFER.
- The fields: [D1] blankStage6 and [D2] blankStage7 are character for character the bodies of my own6 and own7 (hence
  equal at every cell); also checked on the box and outside it.
- The data: [S1]-[S12] (laps 5 and 6, the stage-6 and stage-7 traces of period 4, the visit counts 1 on the core, the
  visited sets V6 = V7 = the block) agree with my (b)-(e) and with E3-E13.
- The stage-7 checks: [S13] (odd cells = the core), [S14] (cells of Gamma_7 = the core), [S15] (every odd cell is a
  cell of Gamma_7) agree with my (e)-(g) and E13, E14, E17.
- The verdict: [S16], [S17] and [S18] (9 <= r) agree with my (g)-(i); the sealed note's expected verdict is B, mine is B.
- N0 and N4 of the sealed note: every listed claim agrees (stage 6 = 2 on the ring; lap 6 = the core loop, period 4,
  count 1 on the core; stage 7 = 1 core / 2 ring / 0; frozen period 4; V6 = V7 = the block through visitedIter_succ';
  the population empty; the clauses not needed; 9 <= r symbolic only; the reviewed stage-5 period 20).

Points that are not disagreements, recorded so that the report keeps them apart:
- My note adds a remark that V7 (the block) is not the set of Gamma_7 cells (the core), so that the visited and
  off-Gamma_7 conjuncts alone do not clash at every p's own cell. No fixed statement states it; it follows from [S12]
  and [S14]. Per the continuation message it may enter the report only as one labelled remark in section C.
- My note says that the other arc of each core cell "lies on some other component" of the stage-7 tiling. No fixed
  statement proves that; it stays out of the report (wording discipline of step 16).
- My note lists consistency checks of the frozen stage-7 geometry (E15: the other Q-orbit of the origin component; E16:
  the arcs of the core cells). No fixed statement uses them; they are scratch guidance only.
- Which statement is whose (sealed note N0): the commission states the negative target, [S17]; the orchestrating
  session fixed [S1]-[S12] (the authentic data of the commission's section 4), [S13]-[S16] (its section 5) and [S18]
  (the lower bound its section 7 allows).

Decision: the derivations AGREE on every compared item; no scratch example is needed to settle a point; proceed with
step 4 (no stage-8 work, per the continuation message).
