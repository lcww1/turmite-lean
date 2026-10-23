import TurmiteLean.Parity.CompanionLookup

/-!
# The instrumented T_{i+2} visitedness lookup

Node (10) of the frozen `M6_DEPENDENCY_GRAPH.md` recovers N′, the visitedness at T_{i+2}, on dom(N_{i+2}).
The values describe T_{i+2}; the registered identity

  V_{i+2} = V_i ∪ cells(Γ_i) ∪ cells(Γ_{i+1})

(`visitedIter_two_lap`, derived from the lap iteration `visitedIter_succ'` and `lapVisited`) reduces each value
to the T_i visitedness, which the EXISTING `visitedLookup R.erase ov` supplies — the stored N inside the
original dom(N), the restricted T_i visitedness oracle outside it. The lookup here adds the forced-visited
branch in front and instruments the questions:

* `ForcedVisited R u`: the record's own cells of Γ_i or Γ_{i+1} (`HasArc R.arcs0 u ∨ HasArc R.arcs1 u`);
* `visited2Q R ov u : Bool × List Query`: `(true, [])` on a forced cell; `(R.erase.N ⟨u, _⟩, [])` inside the
  ORIGINAL `R.erase.NDom`; `(ov ⟨u, _⟩, [.vis u (ov ⟨u, _⟩)])` elsewhere — one visitedness question, no rotor
  or parity question, no residual input, no blank inference; `visited2 R ov u` is the value alone, the forced
  branch over `visitedLookup` (`visited2Q_fst`). Nothing marks a cell visited because it belongs to a target
  domain, and V_{i+3} is never used.

Proved for arbitrary records and oracle functions: the branch equations (`visited2Q_forced`,
`visited2Q_stored`, `visited2Q_oracle`), no question on a forced or stored cell (`visited2Q_noQuery`), every
question a visitedness question outside the original dom(N) with the oracle's own answer
(`visited2Q_visOnly`, `visited2Q_visOutside`, `visited2Q_lawful`), the local event bound (`visited2Q_length`),
that `true` and `false` are both ordinary values — off the forced cells the value IS the stored or answered
Boolean (`visited2_not_forced`) — and finite-footprint determinism (`visited2Q_det`, `visited2Q_noQuery_ext`).

At an actual return of a block-aligned start realising the record, with a correct T_i visitedness oracle: the
value is the actual T_{i+2} visitedness (`visited2_correct`), and every fresh answer is both the T_i and the
T_{i+2} visited flag of its cell — the cell is off Γ_i and Γ_{i+1}, so the lap identity leaves its flag
unchanged (`visited2Q_answer_timestamps`). No oddness, reflection invariance, rotor oracle or residual-label
correctness enters.
-/

namespace TurmiteLean.Parity
open Classical

/-- A question is a visitedness question at a cell outside the original dom(N). -/
def Query.VisOutside (R : StoredArcState) : Query → Prop
  | .vis u _ => ¬ R.erase.NDom u
  | .rotor _ _ => False

theorem Query.lawful_of_visOutside (R : StoredArcState) (q : Query) (h : q.VisOutside R) : q.Lawful R := by
  cases q with
  | vis u b => exact h
  | rotor x r => exact absurd h id

/-- Agreement of a visitedness oracle with a recorded question: the recorded answer at a recorded visitedness
question; no condition at a rotor question. -/
def Query.AgreesVis (R : StoredArcState) (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) : Query → Prop
  | .vis u b => ∀ h : ¬ R.erase.NDom u, ov' ⟨u, h⟩ = b
  | .rotor _ _ => True

theorem Query.agreesVis_of_agreesWith (R : StoredArcState) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (q : Query) (h : q.AgreesWith R o' ov') : q.AgreesVis R ov' := by
  cases q with
  | vis u b => exact h
  | rotor x r => trivial

/-- The record's own cells of Γ_i or Γ_{i+1}: visited by the two laps before T_{i+2}. -/
def ForcedVisited (R : StoredArcState) (u : Cell) : Prop := HasArc R.arcs0 u ∨ HasArc R.arcs1 u

section Lookup
variable (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- The instrumented T_{i+2} visitedness lookup: forced on the record's Γ_i/Γ_{i+1} cells, the stored N inside
the original dom(N), the restricted T_i oracle outside it (one visitedness question). -/
noncomputable def visited2Q (u : Cell) : Bool × List Query :=
  if ForcedVisited R u then (true, [])
  else if h : R.erase.NDom u then (R.erase.N ⟨u, h⟩, [])
  else (ov ⟨u, h⟩, [.vis u (ov ⟨u, h⟩)])

/-- The T_{i+2} visitedness as the lookups see it: the forced branch over the existing `visitedLookup`. -/
noncomputable def visited2 (u : Cell) : Bool :=
  if ForcedVisited R u then true else visitedLookup R.erase ov u

/-! ### Branch equations -/

theorem visited2Q_forced (u : Cell) (h : ForcedVisited R u) : visited2Q R ov u = (true, []) := by
  simp only [visited2Q, h, ↓reduceIte]

theorem visited2Q_stored (u : Cell) (hf : ¬ ForcedVisited R u) (hn : R.erase.NDom u) :
    visited2Q R ov u = (R.erase.N ⟨u, hn⟩, []) := by
  simp only [visited2Q, hf, hn, ↓reduceIte, ↓reduceDIte]

theorem visited2Q_oracle (u : Cell) (hf : ¬ ForcedVisited R u) (hn : ¬ R.erase.NDom u) :
    visited2Q R ov u = (ov ⟨u, hn⟩, [.vis u (ov ⟨u, hn⟩)]) := by
  simp only [visited2Q, hf, hn, ↓reduceIte, ↓reduceDIte]

/-- **Exact projection**: the looked-up value is `visited2`. -/
theorem visited2Q_fst (u : Cell) : (visited2Q R ov u).1 = visited2 R ov u := by
  unfold visited2
  by_cases hf : ForcedVisited R u
  · rw [visited2Q_forced R ov u hf]
    simp only [hf, ↓reduceIte]
  · simp only [hf, ↓reduceIte]
    by_cases hn : R.erase.NDom u
    · rw [visited2Q_stored R ov u hf hn, visitedLookup_stored R.erase ov u hn]
    · rw [visited2Q_oracle R ov u hf hn, visitedLookup_oracle R.erase ov u hn]

theorem visited2_forced (u : Cell) (h : ForcedVisited R u) : visited2 R ov u = true := by
  simp only [visited2, h, ↓reduceIte]

/-- **Ordinary values**: off the forced cells the value is exactly the stored or answered Boolean — `true` and
`false` alike, nothing is coerced. -/
theorem visited2_not_forced (u : Cell) (h : ¬ ForcedVisited R u) : visited2 R ov u = visitedLookup R.erase ov u := by
  simp only [visited2, h, ↓reduceIte]

theorem visited2Q_snd_forced (u : Cell) (h : ForcedVisited R u) : (visited2Q R ov u).2 = [] := by
  rw [visited2Q_forced R ov u h]

theorem visited2Q_snd_stored (u : Cell) (hn : R.erase.NDom u) : (visited2Q R ov u).2 = [] := by
  by_cases hf : ForcedVisited R u
  · rw [visited2Q_forced R ov u hf]
  · rw [visited2Q_stored R ov u hf hn]

theorem visited2Q_snd_oracle (u : Cell) (hf : ¬ ForcedVisited R u) (hn : ¬ R.erase.NDom u) :
    (visited2Q R ov u).2 = [.vis u (ov ⟨u, hn⟩)] := by
  rw [visited2Q_oracle R ov u hf hn]

/-- **No question on a forced or stored cell.** -/
theorem visited2Q_noQuery (u : Cell) (h : ForcedVisited R u ∨ R.erase.NDom u) : (visited2Q R ov u).2 = [] := by
  rcases h with h | h
  · exact visited2Q_snd_forced R ov u h
  · exact visited2Q_snd_stored R ov u h

/-- **Every question is a visitedness question at a cell outside the original dom(N)**, off the forced cells,
with the oracle's own answer. -/
theorem visited2Q_visOnly (u : Cell) :
    ∀ q ∈ (visited2Q R ov u).2, ∃ hn : ¬ R.erase.NDom u, ¬ ForcedVisited R u ∧ q = .vis u (ov ⟨u, hn⟩) := by
  intro q hq
  by_cases hf : ForcedVisited R u
  · rw [visited2Q_snd_forced R ov u hf] at hq
    cases hq
  · by_cases hn : R.erase.NDom u
    · rw [visited2Q_snd_stored R ov u hn] at hq
      cases hq
    · rw [visited2Q_snd_oracle R ov u hf hn, List.mem_singleton] at hq
      exact ⟨hn, hf, hq⟩

theorem visited2Q_visOutside (u : Cell) : ∀ q ∈ (visited2Q R ov u).2, q.VisOutside R := by
  intro q hq
  obtain ⟨hn, _, rfl⟩ := visited2Q_visOnly R ov u q hq
  exact hn

theorem visited2Q_lawful (u : Cell) : ∀ q ∈ (visited2Q R ov u).2, q.Lawful R :=
  fun q hq => Query.lawful_of_visOutside R q (visited2Q_visOutside R ov u q hq)

/-- **Local event bound**: at most one question per lookup. -/
theorem visited2Q_length (u : Cell) : (visited2Q R ov u).2.length ≤ 1 := by
  by_cases hf : ForcedVisited R u
  · rw [visited2Q_snd_forced R ov u hf]
    exact Nat.zero_le 1
  · by_cases hn : R.erase.NDom u
    · rw [visited2Q_snd_stored R ov u hn]
      exact Nat.zero_le 1
    · rw [visited2Q_snd_oracle R ov u hf hn]
      exact Nat.le_refl 1

/-- A forced or stored cell is independent of the oracle. -/
theorem visited2Q_noQuery_ext (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : Cell)
    (h : ForcedVisited R u ∨ R.erase.NDom u) : visited2Q R ov u = visited2Q R ov' u := by
  by_cases hf : ForcedVisited R u
  · rw [visited2Q_forced R ov u hf, visited2Q_forced R ov' u hf]
  · have hn : R.erase.NDom u := by
      rcases h with h | h
      · exact absurd h hf
      · exact h
    rw [visited2Q_stored R ov u hf hn, visited2Q_stored R ov' u hf hn]

/-- **Finite-footprint determinism**: an oracle returning the recorded answer on the recorded question gives
the same value and the same transcript. -/
theorem visited2Q_det (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : Cell)
    (h : ∀ q ∈ (visited2Q R ov u).2, q.AgreesVis R ov') : visited2Q R ov' u = visited2Q R ov u := by
  by_cases hf : ForcedVisited R u
  · exact (visited2Q_noQuery_ext R ov ov' u (Or.inl hf)).symm
  · by_cases hn : R.erase.NDom u
    · exact (visited2Q_noQuery_ext R ov ov' u (Or.inr hn)).symm
    · rw [visited2Q_snd_oracle R ov u hf hn] at h
      have hq : (Query.vis u (ov ⟨u, hn⟩)).AgreesVis R ov' := h _ (List.mem_singleton.mpr rfl)
      have he : ov' ⟨u, hn⟩ = ov ⟨u, hn⟩ := hq hn
      rw [visited2Q_oracle R ov u hf hn, visited2Q_oracle R ov' u hf hn, he]

end Lookup

/-! ## The two-lap identity and correctness at an actual return -/

theorem decide_congr_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]
  · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.mpr hq))]

/-- **The two-lap visitedness identity**: V_{i+2} = V_i ∪ cells(Γ_i) ∪ cells(Γ_{i+1}), from the lap iteration. -/
theorem visitedIter_two_lap (σ₀ : SymbolField) (i : Nat) (V : Cell → Bool) (x : Cell) :
    visitedIter (i + 2) σ₀ V x =
      ((visitedIter i σ₀ V x || decide (GammaCells σ₀ i x)) || decide (GammaCells σ₀ (i + 1) x)) := by
  have e2 : visitedIter (i + 2) σ₀ V = lapVisited (lapIter (i + 1) σ₀) (visitedIter (i + 1) σ₀ V) :=
    visitedIter_succ' (i + 1) σ₀ V
  have e1 : visitedIter (i + 1) σ₀ V = lapVisited (lapIter i σ₀) (visitedIter i σ₀ V) := visitedIter_succ' i σ₀ V
  rw [e2, e1]
  unfold lapVisited
  rw [decide_congr_iff (gammaCell_iff (lapIter i σ₀) x).symm,
    decide_congr_iff (gammaCell_iff (lapIter (i + 1) σ₀) x).symm]
  rfl

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- The forced cells are the actual cells of Γ_i ∪ Γ_{i+1}. -/
theorem forcedVisited_iff (hR : RealisesArcs R σ₀ i) (u : Cell) :
    ForcedVisited R u ↔ GammaCells σ₀ i u ∨ GammaCells σ₀ (i + 1) u := by
  unfold ForcedVisited
  rw [hR.hasArc0_iff u, hR.hasArc1_iff u]

/-- **Local correctness**: the value is the actual T_{i+2} visitedness, for every cell — forced cells by the
two-lap identity, the others by the existing T_i lookup correctness and the identity's untouched case. -/
theorem visited2_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (u : Cell) :
    visited2 R ov u = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u := by
  rw [W_returnTime_visited σ₀ hb (i + 2), visitedIter_two_lap]
  by_cases hf : ForcedVisited R u
  · rw [visited2_forced R ov u hf]
    rcases (forcedVisited_iff hR u).mp hf with h0 | h1
    · rw [decide_eq_true h0]
      simp only [Bool.or_true, Bool.true_or]
    · rw [decide_eq_true h1]
      simp only [Bool.or_true]
  · have h0 : ¬ GammaCells σ₀ i u := fun h => hf ((forcedVisited_iff hR u).mpr (Or.inl h))
    have h1 : ¬ GammaCells σ₀ (i + 1) u := fun h => hf ((forcedVisited_iff hR u).mpr (Or.inr h))
    rw [visited2_not_forced R ov u hf, decide_eq_false h0, decide_eq_false h1, Bool.or_false, Bool.or_false,
      visitedLookup_correct_arcs σ₀ hb i R hR ov hov u, W_returnTime_visited σ₀ hb i]

theorem visited2Q_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (u : Cell) :
    (visited2Q R ov u).1 = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u := by
  rw [visited2Q_fst]
  exact visited2_correct hR hb ov hov u

/-- **Timestamps.** Every fresh answer is the T_i visited flag of its cell (the oracle's contract) and the
T_{i+2} flag as well: the cell is off Γ_i and Γ_{i+1}, so the two-lap identity leaves its flag unchanged. -/
theorem visited2Q_answer_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (u : Cell) :
    ∀ q ∈ (visited2Q R ov u).2, ∃ v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
      v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
      v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u := by
  intro q hq
  obtain ⟨hn, hf, rfl⟩ := visited2Q_visOnly R ov u q hq
  have hi : ov ⟨u, hn⟩ = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u := hov ⟨u, hn⟩
  refine ⟨ov ⟨u, hn⟩, rfl, hn, hf, hi, ?_⟩
  rw [← visited2_correct hR hb ov hov u, visited2_not_forced R ov u hf, visitedLookup_oracle R.erase ov u hn]

end Actual

end TurmiteLean.Parity
