# Brief — Phase D, pass 2: reconciliation and the audit text for the report

Your blind pass is frozen (`A/paper_audit_blind.md`, sha256 `d031870b…`) and stays frozen: it goes into the
evidence as the record of pass 1. I have read it in full, audited your Phase D conduct by script (clean: no Lean,
no repository write, nothing of my folder read) and compared it with my own sealed view, which I now open to you.
All earlier rules stand (paper only: no `lean`, no `lake`, no evaluation; read-only outside `A`; one tool call per
message; the `cd` prefix; no network; `python3 -I`; never the protected trees or the six closed Replay modules).

## My sealed files (read all four now; they are expectations I wrote before your pass, not results)
`SP/review_gci/sealed_note_gci_v1_frozen.md` (22:28 GMT), `sealed_note_gci_v2_addendum.md`,
`sealed_note_gci_v3_correction.md` (corrects a wrong rotor statement of v2), `sealed_note_gci_v4_addendum.md`
(23:26 GMT). Read nothing else under `SP/review_gci`.

## Where we agree (no change needed)
The classification; route A as narrowed by credit carry (U9, the private `tour_cap`, the package's own next
target); route B stopping at cofinal common cuts with the room (ceiling) premise missing from `strong`; the tier
count and the longest tested length; the missing link as a power-law bound of the return index by the area ((ML) =
my W); "no next theorem with dynamical content weaker than the conclusion"; the M5 collision as a collision in a
smaller observation type that says nothing about `BlankReturnDataEq`. Your reason why the collision pair is not
even a candidate for the M2 statement (different rotor fields, from the M5 report's sentence and the frozen-rotor
lemma) is better supported than mine (I had assumed different visited sets without a source): keep yours, drop
mine. My note's "about 76 returns per cell" is an unverified estimate: do not use it.

## What I ask you to add, change or test (check each critically; disagree with reasons where I am wrong)

**1. The exponential baseline is already kernel-checked.** You derived "at most 4^m tours per gap" on paper from
`blank_stage_field_injective` and noted in P7 that you had not looked for an existing bound. Two exist:
- integrated in this milestone: `GrowthClock.confined_prefix` [`TurmiteLean/Highways/GrowthClock.lean`, the
  statement around line 199]: `carrier.Nodup → (∀ u, u ≤ s → (slow u).cell ∈ carrier) → s < 4 * carrier.length * 4 ^ carrier.length`
  (the eight-colour walker);
- in the M2 library at the baseline (module `TurmiteLean/Parity/EqualVisitedDuration.lean`, statement table
  `docs/m6_stage13_reachability_exclusion_evidence/theorem_statements.txt` lines 19672–19707):
  `equal_visited_returns_duration_lt` — for `i < j` with `visitedIter i blank emptyVisited = visitedIter j blank
  emptyVisited` and a duplicate-free list `L` of exactly the visited cells,
  `returnTime blank ⋯ j - returnTime blank ⋯ i < 2 * L.length * 4 ^ L.length` — and
  `equal_visited_returns_duration_bound`; with corner exclusion and equal rotor fields,
  `corner_excluded_duration_lt` / `_bound` (lines 18696–18728), and for a collision pair
  `corner_excluded_duration_of_blankReturnDataEq` (line 18729). You may open
  `TurmiteLean/Parity/EqualVisitedDuration.lean` and `CornerExcludedDuration.lean` (named, not Replay).
Rewrite the baseline around these: say exactly what is kernel-checked, and what remains a paper step connecting it
to `zeroGap` and `Z` (I think: `VisitedBridge.seen_at_return` [V3] turns "equal stored visited sets" into "equal
inclusive footprints at the two returns"; `zero_gap_flat`, `mem_sites`, `distinct` give that all returns in the
closed interval of the m-th gap have one footprint of m cells; hence `zeroGap m < 2*m*4^m`, `Z n < (8/3)*n*4^n`,
and with `sharp_zero_area` the logarithmic area bound). Check the hypotheses (`0 < i`; the endpoints; small m).

**2. The bridge between the growth gap and determination on R (new for P6).** By the same paper step: the returns
of the m-th zero gap are exactly a run of returns with ONE stored visited set, and conversely (my inference; test
it) any two returns `0 < i < j` with equal stored visited sets lie in one closed zero-gap interval
`[finish (H4 m), start (H4 (m+1))]`. Since `BlankReturnDataEq i j` has equal visited sets as its first conjunct,
every collision pair of the M2 target lies inside one zero gap of the M5 clock. So the two open problems concern
the same runs: determination asks whether the permitted data are injective along a run (on odd returns); growth
asks whether the run is polynomially short. State what follows in each direction and what does not — I believe:
injectivity bounds a run only by the number of admissible data on the footprint (exponential), so it gives no
polynomial growth; a polynomial run length gives no injectivity; the M2 already bounds the duration of a collision
pair exponentially (`corner_excluded_duration_of_blankReturnDataEq`). This is the "concrete bridge" the commission
asks about; keep your "precise mismatch" (targets, observations, equal-rotor hypothesis) beside it.

**3. The narrowed gap in the M2's own terms, and the one recommended next theorem.** I propose:
- the open statement, native form: (EV) there are C and q such that any two returns `i < j` of the blank history
  with equal stored visited sets of m cells satisfy `T j − T i ≤ C·m^q` — a polynomial strengthening of the existing
  `equal_visited_returns_duration_lt`. Check that (EV), your (PE), (G) and (ML) are all equivalent by short
  unconditional arguments, and give the exponents;
- THE recommended next theorem — formal, unconditional, provable from named existing results, with NO new
  dynamical content (to be said in those words): the **plateau reduction**: (a) the identification of zero gaps
  with equal-visited runs; (b) the unconditional `zeroGap m < 2*m*4^m` and the resulting explicit bounds on `Z`,
  on `H4` and on the area; (c) the equivalence of (EV) with polynomial `Z` and with a power-law area lower bound.
  Its use: it turns the growth question into one inequality about a theorem the M2 library already owns, gives
  the first kernel-checkable unconditional growth bound for the four-colour walker on the M2, and shows exactly
  what determination on R does and does not contribute. (EV)/(PE) then remains as the single open dynamical
  inequality, with your obstructions and refutation test.
If you think the recommended next theorem should instead stay (PE) itself, or something else, say so and why;
I decide after reading you. Do not start proving anything in Lean.

**4. Smaller points.** (i) Where only positivity of a lap length is needed (for (G) ⇒ (PE)), use the strict
monotonicity of `T` (the library's `returnTime_lt`, as `TourStarts.clock_mono` uses it) rather than the M5-only
residue `L i % 8 = 4`; keep the residue only where 4 is really needed, and mark it M5-only. (ii) The M5-only
`tour_cap` follows from the INTEGRATED `ZeroTours.tour_piece` with `mem_sites`; say that the ceiling is one short
lemma from integrated results (not proved here). (iii) Optional, only if you can establish it from statements: the
growth-strategies report's four-cell pair (steps 26,464 and 26,480: equal visited sets, "the same 320 edges have odd
crossing history", symbols differing at four cells) against the M2's `returns_label_separation` (equal rotor fields
⇒ some half-edge with different `historyParity`); it needs the identity of the M5's crossing parity with the M2's
`historyParity`, and the witness files were not fetched. If that identity is not a statement you can cite, leave
the remark out. (iv) One sentence for the hand-back's item 3, the weakest missing dynamical statement, in the
native form.

## Output
1. `A/paper_audit_final.md`: the text of the report's sections 3 and 4 —
   `## 3. Paper audit: the next growth proof obligation` with 3.1 classification (CONDENSED: at most 30 rows; merge
   kindred rows; the full table stays in the frozen pass-1 file, to which this section points), 3.2 route A,
   3.3 route B (the four statements, the chain, where it stops, the four cautions, tiers and tested lengths),
   3.4 the missing link, 3.5 the recommended next theorem and the weakest missing dynamical statement;
   `## 4. Determination on R` (the access-model table, the collision theorem, the chronology results, the bridge
   and the mismatch); and a closing list "not checked". CONCISE: at most 2,300 words of prose outside tags,
   quotations and tables. Keep your tag format; every tagged quotation must pass `cite_check.py` (0 failures; rerun
   the negative control). Mark every paper inference as such, and say whose it is where it is mine.
2. `A/reconciliation_note.md` (at most 400 words): by party — what each view had that the other lacked, what was
   changed and why, what remains a disagreement.
Hand back: first line `PHASE D PASS 2 COMPLETE: audit text ready` (or `… STOPPED: …`); SHA-256, lines and words
of both files; the citation check's figures; your verdict on each of my points 1–4 in a line each; every failure,
rerun, breach and harness display. Do not touch the repository; do not start Phase B.
