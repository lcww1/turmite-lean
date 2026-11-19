# Reconciliation of the blind Phase-0 derivation with the fixed statements and the sealed note (m6-stage11-residual-components)

Working note of the Claude Opus 5.5 subagent (Phase A, step 3b), not the report. Order of events (GMT, 2026-11-18, from
A/clock.txt): own_classification.md hashed (sha256 cf9e81ff2273070c72259b37224a37c72c5200e669db6bf9d6a46b0eb23f3beb) and
made read-only at 23:23:35; hand-back 0 issued after the end-of-phase check at 23:23:48; the continuation message
received; SEALED first listed at 23:29:22 (sha256 of statements_s11.md 732a6243...d3d1 and of sealed_note.md
e4fd57c0...c9a2 verified against the message in that command); both files read in full; reconcile.py run at 23:36:25.

Method: A/reconcile.py (python3 -I; reads the five inputs, each checked by sha256, and the reviewed lists blankCore,
blankRing (BlankEarlyStages.lean) and blankEast (BlankStage89.lean); writes nothing) compares item by item and prints
AGREE, FORM (same content, different form, the form difference named) or DIFFER. Output: A/reconcile_output.txt.
Its only cell computations are Python transliterations of the fixed fields [D1], [D6], of my scratch fields own10,
own11, and of the frozen stage-11 tile rule at the 64 candidate half-edges (to list the three entries of [D9]).

Result: 45 items, 45 agree, 10 of them FORM, 0 differ (exit 0).
- Definitions: [D2] = my ownTrace10 and [D7] = my ownTrace11, entry by entry and in order; [D1] = my own10 and [D6] = my
  own11 as functions on the box [-30, 30]^2 (both vanish outside their lists by their definitions); [D3], [D4], [D5], [D8]
  = my ownThree, ownTwo, ownOne, ownCandidates as sets (FORM: other orders; [D1] splits core and ring into two `if`s
  where own10 has one disjunction).
- Statements [S1]-[S15] against my recorded outputs E1-E20 and my classification text: the two stage fields, the periods
  44 and 20 (closure and first return), the visit counts of lap 10 and of the frozen stage-11 traversal at every cell of
  the box (the counts of the period cell lists), V10 (16 cells) and V11 (34 cells), the 24 odd cells, the 18 cells of
  Gamma_11, the 16 odd cells off Gamma_11: all agree (FORM for [S5] and [S12]: the fixed statements name the cell lists of
  the periods where my note also gave case tables or my list outer18).
- [S16]-[S18] and [D9]: FORM. I reached the even cell as the cell of Q^n p (n in {1, 2, 3}) along the directed orbit,
  connected by connected_power; the fixed [D9] lists three half-edges at one to three constructor steps of the curve
  graph (cross p, cross (I p), cross (I (cross p))). The script checks that my even cell of each of the 64 half-edges is
  the cell of one of its three stage11Nearby entries, and that each of the 64 has an even entry. My scratch also
  certified the complete components (18 four-arc loops; E16, E17), which the fixed statements do not need (the
  orchestrating session's point (ii)): those loops stay in own_classification.md, scratch-evaluated, not kernel-checked.
- The note's split by the position of the first even entry of stage11Nearby (34 at position 0, 22 at position 1, 8 at
  position 2, the eight being (-3,-3) north/east, (-3,2) east/south, (2,-3) north/west, (2,2) south/west with the even
  cells (-2,-2), (-2,1), (1,-2), (1,1)) is reproduced by the transliteration; a bounded Lean evaluation with the fixed
  definitions is to follow after the build (it is a description of the witnesses; the kernel-checked content is [S17]).
- Verdict B in both; the own-cell shortcut fails in both; the 64 half-edges are the complete candidate presentation in
  both, each treated by itself; no candidate satisfies every stage-11 condition in either; the gate is not reached.
- The clauses not used for the exclusion are the same: (a)1, (a)2 beyond p's own cell, (a)3, (a)4, (b), (c), (e) (FORM:
  my scratch also evaluated (a)1 and (a)2 on the 18 loops as an alternative, E17 and E19; not used, and not kernel-checked).

No point needed settling by a kernel-checked scratch example: nothing disagrees. No fixed definition or statement is
found false by this comparison; whether each closes as stated is decided by the kernel in step 4.

What the brief had already told me (and so was not blind): the commission (verdict options, the boundary and the gate, the
order of section 4); the reviewed results through stage 9 and their citations; the suggested module names; the record's
header (the orchestrating session's begun stage-10 symbol on blankEast, 3 + 1 in Fin 4). It gave no stage-10 or stage-11
fact, no fixed statement and no expected verdict.
