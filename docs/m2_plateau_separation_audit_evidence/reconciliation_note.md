# Reconciliation of the frozen blind pass with the orchestrator's sealed note (Phase 2, step 1)

Written by the subagent (Claude Opus 5.5) after clock reading 35 (Thu Nov 26 00:26:18 UTC 2026). Inputs:
`psa_inputs_phase2/sealed_note_psa.md` (6,034 bytes, sha256 9fdcca7f…3574, read in full) and the frozen pass
`psa/paper_pass_blind_v2.md` (sha256 fe2fa326…39ea, not edited). Line numbers below are of the sealed note (SN:n)
or of the pass (§ numbers). Paper only.

## 1. Agreements (no change needed)

- Target and reduction (SN:13–18 / pass 1.2–1.5): identical. Inside a run V_i = V_j (positive returns,
  `plateau_correspondence`); every distinct odd equal-data pair lies in one run (`odd_collision_same_plateau`);
  so (all m) PT_m ⇔ `OddBlankReturnDataInjective` ⇔ `DeterminedByData`. A reduction, not progress. Both treat
  the zero return (excluded by positivity) and the order (symmetry) explicitly.
- What equal data force (SN:21–26 / pass 3.1): the same kernel-checked classification (`blank_returns_classification`),
  the same six admissibility fields, σ_j = changedField σ_i δ, mask cells visited and off Γ_i, Γ_{i+1} and the
  companions of lap i+1; reflection invariance; δ = 0 on line-meeting components.
- `corner_avoidance` (SN:38–39 / pass 2.2): the witness is not a corner of V; no iteration of corner deletion.
- The obstruction (SN:44–51 / pass 3.1, §4, §5): an admissible change on anchor-free components keeps the record
  (`stageRecord_toggle` in the note, `stageRecord_toggleOn` / `stageRecord_changedField` in the pass); the
  residual-component and stage-13 analyses classify no general collision.
- What the clock adds (SN:54–58 / pass §4 items 1–2): identification of the run, every intermediate return with
  V = D_m, all laps inside D_m, no discovery, the exponential duration bound; neither localises the witness. The
  note's point that equal V at intermediate returns does not give equal rotors there, so `corner_avoidance` and the
  classification do not apply to intermediate pairs, is correct (rotor equality is a hypothesis of both) and is not
  stated in the pass in those words; the report should state it.

## 2. Differences, and which is right

(a) The witness's lap. SN:31–33 derives k ≥ i + 2 (the cells departed in laps i and i+1 are those of Γ_i and
    Γ_{i+1}, which the mask avoids). The pass derives k ≥ i + 3 (2.6, A.5): the mask also avoids Γ_{i+2}, because
    `gammaCell_lap_confined` puts every cell of Γ_{i+2} on Γ_{i+1} or on a companion of lap i+1 (A.6), and the
    pass's O3 gives it from the record alone (the witness then lies in the Π domain). The pass is right; the
    note's bound is correct but weaker. Both give j ≥ i + 4 for odd i < j.
(b) "Consecutive odd returns never have equal data" (SN:34–36), offered as possibly new. It is the earlier K10
    (`docs/m6_actual_return_collisions_report.md:157`, PAPER DEDUCTION there), re-derived in the pass (K10′). The
    note's second argument for j = i + 2 (every changed cell on lap i or i+1, where δ = 0, so σ_j = σ_i against
    `returns_changed_even_cell`) is also correct; it uses the lap realisation (cells departed in lap l are the
    cells of Γ_l), which neither party re-read.
(c) The shadow (SN:40–41). The note has equal tilings at (i + 2, j + 2), so laps j, j+1, j+2 copy i, i+1, i+2;
    the pass has them at (i + m, j + m) for m ≤ 3 (A.6: the mask avoids Γ_{i+2}), so laps j, …, j+3 run on the
    curves of i, …, i+3 and V_{j+m} = V_{i+m} for m ≤ 4. The pass is right; with the note's version the end margin
    would be j + 3 ≤ b_m, with the pass's it is j + 4 ≤ b_m (j ≤ b_m − 5).
(d) The end margin (Theorem E) and the parity of a run's ends (a_m odd, b_m even; no singleton run) are in the pass
    only; the go-ahead confirms that the note has neither.
(e) The observed set in the first unsupported implication. SN:45–48 states it with GammaCell σ_i ∪ GammaCell
    (lapSymbols σ_i) ∪ CompanionCell (lapSymbols σ_i), "or whatever larger set the record really observes". The
    pass states it with S_i ∪ S_{i+1} ∪ Π_i, the cells where the record STORES a parity (F0, F1, π). Both are
    right and they are equivalent for an odd pair of one run with equal rotor fields: records differ iff the mask
    meets S_i ∪ S_{i+1} ∪ Π_i (pass A.5 (d)) ⟹ the mask meets the note's set; and if the mask meets the note's set,
    the records differ (contrapositive of the classification). The note's set is K2_i, the record's EFFECTIVE parity
    domain for an actual return: `parity_recovered` (DecisionDomains.lean:157, KC) recovers the parity at T_i on all
    of K2_i, because `parity_on_gamma` (DecisionDomains.lean:139, KC) uses H1 to give parity 0 on doubly passed
    origin-curve cells. The report should state both domains and the equivalence.

## 3. Does the note change the pass? One gap in the pass, located exactly

- Pass §2.7 (i) says the parity on the current and next origin curves is "recoverable exactly on S_i (F0) and
  S_{i+1} (F1); doubly passed cells keep their parity unrecorded". As a statement about the stored fields it is
  true (no field stores a parity at a doubly passed cell). As a statement about what the data determine for an
  ACTUAL return it is wrong: H1 holds at every stage (`stageH1`) and fixes those parities, and `parity_recovered`
  recovers the parity on all of K2_i. The same holds for the 2.4 table's column "records" (it lists stored
  parities only). Nothing else changes: the witness is singly passed in its lap, so its observability (O1–O3) is
  as stated; A.5 (d) is a statement about arbitrary fields with equal rotor fields and visited sets and stays
  true; the verdict, Theorem E, E1–E4 and the first unsupported implication (in either equivalent form) stand.
  The frozen file is not edited; the report draft carries the correction.
- Nothing else in the note shows an error in the pass.

## 4. The note's last section ("what would be genuinely different")

- A backward analogue of the zero sets for the last laps before T_j (SN:61–62). It does not survive as a route
  from the data: the permitted data at j (record, rotor field, visitedness) describe laps j and j+1 and the
  companions of lap j+1, and the classification applied with i and j exchanged gives zero sets at j, j+1 and the
  companions of lap j+1 — forward again. Nothing stored at either return constrains laps j−1, j−2: their curves
  are curves of σ_{j−1}, σ_{j−2}, whose rotor fields are not determined by σ_j's (the exchanges of lap j−1 are
  not stored). A backward statement would itself be a new dynamical theorem about the actual laps; no reviewed
  declaration gives a handle on it. It is "different" only in that sense.
- The counting constraints (SN:62–67). Each is already known: σ_j x = σ_i x + increment N_x with N_x the number
  of departures over the interval, and equal rotors force N_x ≡ 0 off the mask and ≡ 1 or 3 on it — the earlier
  K6/K7 (`docs/m6_actual_return_collisions_report.md`, PAPER DEDUCTION there; here from `W_symbols_interval`);
  the cells of laps i, i+1 (and of lap i+2 and the companions of lap i+1) are off the mask (classification and
  confinement), so they have N ≡ 0 mod 4, hence "3 more departures if once in lap i, 2 more if twice". Two
  precisions: the changed set is not a union of whole tiling components — the SUPPORT of δ is (δ is constant on
  components); the mask is the set of cells with exactly one arc in that support; and its reflection invariance is
  the earlier paper statement. Whether such counting constraints can be contradicted inside a fixed footprint is
  the run-system question of `docs/m6_simultaneous_run_constraints_report.md` (a finite quadratic system over F₂,
  with its own first unsupported implication); nothing in the plateau results bears on it. So it is not new, and
  it is not a reduction of the gap either.

## 5. For the report

State: k ≥ i + 3 (not i + 2); the shadow to m ≤ 3 (V to m ≤ 4); both parity domains (stored: S_i ∪ S_{i+1} ∪ Π_i;
effective for actual returns: K2_i, by `parity_recovered`) and the equivalence of the two forms of the first
unsupported implication; the note's remark on intermediate pairs; K10 as earlier work; the counting constraints as
earlier K6/K7; the backward analogue as having no handle in the data.
