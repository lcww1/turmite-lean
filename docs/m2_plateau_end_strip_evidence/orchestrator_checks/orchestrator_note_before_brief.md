# Orchestrating session's note, written before the brief (plateau end-strip commission)

Written by the orchestrating session (Claude Fable 5.2) after it had read the commission, the Codex review's
`RESULT.json` (sha256 3831ce2fe423d37d634949b8ae200c29252d821859bcdfcc8340ab33a848db9f, 2,924 bytes; nothing else
in that folder), the committed report `docs/m2_plateau_separation_audit_report.md` in full, the module
`TurmiteLean/Highways/Plateau/Geometry.lean` in full, and displayed ranges of `ReflectionReturns.lean`,
`AdmissibleChange.lean`, `ComponentToggle.lean`, `Companions.lean`, `Lap.lean`, `Transport.lean`, `Returns.lean`,
`ReturnDataBridge.lean`, `ReturnDataInjectivity.lean`, `ZeroTours.lean`, `TourStarts.lean`, `AreaClock.lean` and
`GrowthClock.lean`, and the verifier with the plateau stage's three scripts. It is the session's own expectation of
what the two appended corrections must say and of how the Lean targets go. The subagent sees it only after its draft
of the appended section is handed back.

## 1. Correction (a): what the report's line 69 says, and what holds

The sentence (section 3, the last of line 69): "For k ≥ i + 3 no field at i observes c, and by the shadow none at j
does." As written it reads as a consequence of the inequality k ≥ i + 3. It is not one.

What the report proves about the witness c (one departure in [T_i, T_j), even at T_i, raised by one at T_j, singly
passed in exactly one lap k of [i, j)):
1. SUFFICIENT conditions for the records to differ (rows 11 and the π row of the table; A.5 O1–O3): k = i (F0 differs
   at c); k = i + 1 (F0 differs, or else F1 differs at c); k = i + 2 (c lies on a companion of lap i + 1, hence in the
   Π domain, and under agreement of F0 and F1 and V_i = V_j the π fields differ at c). More generally: c ∈ Π_i with
   the preceding fields agreeing makes π differ. These LOCATE an observable witness.
2. NECESSARY restrictions under the assumption that the records are equal (row 12, row 13, A.5 (d), the
   classification): parity agrees on S_i ∪ S_{i+1} ∪ Π_i, so c (whose parity differs between σ_i and σ_j) lies outside
   that set; δ is admissible, so the mask, which contains c, avoids the cells of Γ_i, Γ_{i+1} and the companions of
   lap i + 1, whose union is K2_i (`K2_iff`), the effective parity domain; hence k ≥ i + 3.
3. A claim that a witness CANNOT be observed: none is proved. The inequality k ≥ i + 3 by itself does not exclude
   c ∈ Π_i: the unique lap that passes c in [i, j) being late says nothing, in any reviewed declaration, about whether
   c lies on a companion attached by lap i + 1 off Γ_i and Γ_{i+1}. (`gammaCell_lap_confined` gives
   Γ_{i+2} ⊆ Γ_{i+1} ∪ companions of lap i + 1, not the converse inclusion.) So "no field observes c" is true only
   as part of 2: it is a consequence of the ASSUMED record equality, with k ≥ i + 3 as another consequence of the same
   assumption, not as its cause.

So the appended (a) must: quote the sentence; say it does not follow from k ≥ i + 3 alone and that membership in Π_i
is not thereby excluded; restate the conclusion as: under the assumed record equality (with V_i = V_j and equal rotor
fields) the witness lies outside S_i ∪ S_{i+1} ∪ Π_i and, by the classification, outside K2_i; then no field of the
record at i stores or determines its parity, and since under that equality the domains at j coincide with those at i
(or by the shadow), none at j does. It must separate the three kinds of statement above, and must not replace the
overstatement by another (for instance by "c ∈ Π_i is possible for k ≥ i + 3": not known either way).

The observation table is sequential, and (a) must say so: row F0 is read under equal rotor fields (then vc_j = vc_i
and S_j = S_i); rows arcsAtt, arcs1, c1 and F1 under agreement of F0 (then the next tilings agree and S_{j+1} =
S_{i+1}); rows arcsFos, N and π under agreement of F0 and F1 (then the Π and N domains coincide), N and π also with
V_i = V_j. The entries "iff k = i + 1" (F1) and "if c ∈ Π_i" (π) presuppose the agreement of the preceding fields; if
a preceding field already differs the records differ and the later rows are not consulted. The report's own text
says this for the DOMAINS ("Domains are identified before dependent values are compared: …") and in A.5 (d); the
table's last column does not, and the last sentence of the paragraph drops the hypothesis.

Other places to check for the same slip (I have not searched yet): Summary item 3 is already qualified ("Under an
assumed equality of the records"); section 4 item 4 ("not the witness or its observation") is about Theorem E; the
appendix's last paragraph has its own list. The frozen pass in the evidence is not edited.

## 2. Correction (b): the sentence in section 5, line 89

"Its conclusion is the negation of record equality, so no argument from the data can supply it." The first half is
right as a statement about a pair with equal rotor fields and V (the mask meets the record's parity domain iff the
records differ). The inference is wrong: that a conclusion is equivalent to the statement one wants does not show
that no argument can reach it; every theorem is equivalent to its own conclusion. What the audit actually has: (i) no
reviewed argument derives the conclusion from the available dynamical hypotheses; (ii) for every admissible δ the
toggle is a certified alternative with the same record (`stageRecord_changedField`), which shows that the STATIC
data (one record, one visited set, one rotor field) do not force the conclusion — but a certified alternative is not
an actual return, so this does not settle whether the ACTUAL history can reach one: reachability is exactly the open
question. So the replacement is the commission's sentence, "No reviewed argument derives this conclusion from the
available dynamical hypotheses.", with the two clarifications: equivalence to the desired record inequality does not
establish impossibility of a future proof; static certified alternatives do not settle actual-history reachability.

Places with the same sense to check: Summary item 3 ("which record equality excludes by construction" — an
equivalence statement, true; it does not say that no proof can exist; quote it and say how it is to be read);
section 4's "Older results met again" (reachability; fine). The same sentence may stand in the evidence's draft and
frozen pass; they are not edited.

## 3. Neither correction touches Theorem E

A.6 uses the classification's four conjunct-level facts (admissibility, the field identity, the three zero sets) with
`gammaCell_lap_confined`, `lapSymbols_toggleOn`, `visitCount_toggleOn`; A.7 uses A.1, A.6 and the plateau
correspondence in both directions; A.3 uses `discovery_tour_even`. None uses the witness, the observation table,
line 69's sentence or line 89's sentence.

## 4. The Codex review record

To record: its `RESULT.json` (the hash above) says `review_kind` "Read-only paper review against committed theorem
statements and proofs; no compiler, verifier, nanoda or trajectory execution.", `quotations_checked` 112,
`proof_checkers_or_stage_evaluations_run` false, eight `paper_arguments_checked` (among them the infinitude item),
`verdict` "Accept verdict B as a paper result, with two scope corrections; not kernel-checked in this milestone.",
two findings (lines 69 and 89), each with effect "Does not affect the shadow or Theorem E.", and preservation
figures (6,034 baseline files, 6,032 unchanged, two authorised appends 57,755 → 68,728 and 22,822 → 31,658, 65 new
files, 63 evidence files of 566,387 bytes, 62 inventory hashes verified). The commission's own words: it "re-derived
the paper argument, including the infinitude sketch, against the repository; checked preservation and 112 tagged
quotations; and ran no compiler, verifier, nanoda or trajectory execution." Reading the record is not reproducing
its checks; neither Claude party took part; the folder's two other files (`citation-checks.json`,
`preservation.json`) were listed by name and size and not opened by the session.

## 5. The Lean targets (fixed in `targets_fixed.lean`; 32 propositions elaborate, exit 0, nothing proved)

Proof routes I expect (each from declarations at the baseline; no stage evaluated):
- S1, S2: `blank_returns_classification i j hi hj h.1 h.2.1 h.2.2`, conjuncts 1 and 2; `changedField σ δ` is
  `toggleOn σ (changeMask δ)` by definition.
- S3: `changeMask_visitCount_zero`; S4: `changeMask_visitCount_lap_zero` with `lapIter_succ'`; S5:
  `changeMask_not_companion` with `lapIter_succ'`; S6: `gammaCell_lap_confined (lapIter (i+1) blank)` after
  `lapIter_succ'`, with `gammaCell_iff`, S4 and S5; S7: S3, S4, S6, S5 through `gammaCell_iff`.
- S8: k = 0 is S2; each further step is `lapIter_succ'` twice and `lapSymbols_toggleOn` with S3, S4, S6 in turn
  (case analysis on the bounded offset k ≤ 3 at variable i, j).
- S9: S8 and `visitCount_toggleOn`. S10: k = 0 is `h.1.symm`; the step is `visitedIter_succ'`, the definition of
  `lapVisited`, S9 at k and the equality at k.
- E0: `plateau_correspondence` third conjunct at i and at j (both ≥ firstReturn m ≥ 1), `funext`,
  `Bool.eq_iff_iff`. E1, E2: `discovery_tour_even` at m (positive) and at m + 1. E3, E4: parity.
- E5: as the commission's route, q = lastReturn m + 1 − j. E6: contrapositive of E5 with the record conjunct. E7:
  E6 with E2 and oddness of j. E8: `odd_collision_same_plateau`, then E7.
- I0: `plateau_correspondence` forwards at k, backwards at l. I1: l ≠ k; l is odd hence positive; I0 puts l in the
  run; l < k: E6 on (l, k) by symmetry gives k + 4 ≤ lastReturn m, against the strip; k < l: E6 on (k, l) gives
  l + 4 ≤ lastReturn m, against the strip and k < l. I2–I5: parity arithmetic and I1.
- N1: induction with `rank_rises`. N2: N1 at N + 2. N3: induction with `rank_rises` and `tour_mono`. N4: N2 at
  T (N + 1) and `le_tour_iff`. N5: N4 for a late start m₀, then by contradiction: no strict increase from m₀ on makes
  the sequence constant from m₀ on (N3), against N4 (and N3 below m₀). N6: N5 and the definitions. N7: N6, E4, I3.

`lastReturn_even` (E2) is stated for every m: the hypothesis 0 < m of the commission's list is not needed for it
(`discovery_tour_even` is applied at m + 1) and an unused hypothesis would be a linter warning; the stronger
statement is given and the report says so. `late_nonempty_plateau` (N6) is stated with the strict
firstReturn m < lastReturn m, which is the nonempty plateau by E4.
