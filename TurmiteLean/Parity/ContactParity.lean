import TurmiteLean.Parity.ContactPersistence

/-!
# Last contact III: the local parity formula at a contact and the current component's raw label

**The local formula, for a general certificate.** For any certificate `C : Certificate σ V o` — the origin label
o arbitrary, not fixed to 1 — any cell w of Γ(σ) (`GammaCell σ w`) and ANY side s of w, entry or exit,
`Certificate.lapLabels_gammaCell` gives the updated label

  `lapLabels σ C.τ ⟨w, s⟩ = if Exchanged σ w ∨ OnGamma σ ⟨w, s⟩ then o + 1 else o`,

derived from the reviewed results by cases: (A) w exchanged — `exchanged_uniform` (this covers every doubly passed
cell, which is exchanged by `exchanged_of_double`, and every side; `Certificate.lapLabels_doubly_passed`);
(B) w not exchanged and ⟨w, s⟩ on Γ — `gamma_label` and the indicator 1; (C) w not exchanged and ⟨w, s⟩ off Γ — the
indicator 0 and the label o: w is passed exactly once (not 0 since w is on Γ, not 2 since doubly passed cells are
exchanged), `label_arcEntry` moves the label to the entry side of s's arc, which is the entry side off Γ
(`onGamma_arcEntry`), and the matching flip law (`flip_law_fst` / `flip_law_snd`, which come from the exchange rule
and the cell equation) says that label is not o + 1, hence o (`parity_eq_of_ne_succ`). The two halves without
`if` are `Certificate.lapLabels_of_exchanged_or_onGamma` (no Γ premise needed) and
`Certificate.lapLabels_gammaCell_of_not`.

**At an actual return, of any parity.** `stageCertificate_succ_τ`: the stage certificate at j+1 is the lap-label
update of the one at j. The stage certificate at j, cast to its origin label `natParity j` (`originIter_eq`), is a
general certificate in the above sense, so for a cell w of Γ_j and any side s (`historyParity_succ_gammaCell`)

  `historyParity σ₀ hb (j + 1) ⟨w, s⟩ =`
    `if Exchanged (lapIter j σ₀) w ∨ OnGamma (lapIter j σ₀) ⟨w, s⟩ then natParity (j + 1) else natParity j`.

The index j may be even: no odd-return certificate is used. `contactValue σ₀ j w s` names the right-hand side
(`contactValue_eq`): a noncomputable abbreviation of that expression in the actual state T_j (a classical `if`),
not an evaluator of any execution.

**The current component's raw label.** For the last contact j of the fixed T_i component K of p and a witness
⟨w, s⟩ of K with w on Γ_j (`lastContact_historyParity`): `historyParity σ₀ hb i p = contactValue σ₀ j w s`,
combining preservation after the last contact at p's cell (`lastContact_historyParity_between`, from
`lastContact_counters`), the component identity from j+1 to i (`lastContact_component`), the constancy of actual
crossing parity on a component (the reviewed `historyParity_eq_of_connected`, here at T_{j+1}) and the local formula
at j+1 (`lastContact_historyParity_at_succ`). The value does not depend on the chosen contact cell and side at that
greatest index (`lastContact_value_unique`); `exists_lastContact_value` packages existence from a visited cell of K;
`lastContact_value_interval` gives the same value at every return from j+1 through i; for a component with the
reviewed `ComponentCertificate` at i, `ComponentCertificate.lastContact_historyParity_later` and
`ComponentCertificate.lastContact_value_interval_later` extend it through T_{i+3}.

**A historical certificate.** The index j and the predicates `Exchanged (lapIter j σ₀) w` and
`OnGamma (lapIter j σ₀) ⟨w, s⟩` concern the earlier actual state T_j. Nothing here claims that they, or the value
they determine, are recoverable from the stored state S_i, the present rotor oracle or the present visitedness
oracle; the theorems identify a historical source of the actual raw label, nothing more.

Classical choice: the module opens `Classical` for the `if` on a proposition (`Classical.propDecidable`, as for the
reviewed `gammaParity`); `Classical.em` splits on the `if` condition (cases A and B against case C).
-/

namespace TurmiteLean.Parity
open Classical

/-- A parity different from o + 1 is o. -/
theorem parity_eq_of_ne_succ (a o : Parity) (h : a ≠ o + 1) : a = o := by
  revert a o
  decide

/-! ## The local formula for a general certificate -/

namespace Certificate
variable {σ : SymbolField} {V : Cell → Bool} {o : Parity}

/-- **Exchanged cells and Γ half-edges are updated to o + 1** — no Γ-cell premise is needed: an exchanged cell by
the reviewed `exchanged_uniform` (every side), a half-edge on Γ by `gamma_label` and the indicator 1. -/
theorem lapLabels_of_exchanged_or_onGamma (C : Certificate σ V o) (w : Cell) (s : Side)
    (h : Exchanged σ w ∨ OnGamma σ ⟨w, s⟩) : lapLabels σ C.τ ⟨w, s⟩ = o + 1 := by
  rcases h with hx | hs
  · exact C.exchanged_uniform w hx s
  · show C.τ ⟨w, s⟩ + gammaParity σ ⟨w, s⟩ = o + 1
    rw [C.gamma_label hs, gammaParity_of σ _ hs]

/-- **A doubly passed cell is updated to o + 1 on all four sides** (it is exchanged, `exchanged_of_double`). -/
theorem lapLabels_doubly_passed (C : Certificate σ V o) (w : Cell) (hw : visitCount σ w = 2) (s : Side) :
    lapLabels σ C.τ ⟨w, s⟩ = o + 1 :=
  C.exchanged_uniform w (exchanged_of_double σ w hw) s

/-- **An unexchanged cell of Γ keeps the label o on every side off Γ.** The cell is passed exactly once (not zero
times, being on Γ; not twice, since doubly passed cells are exchanged); the label of ⟨w, s⟩ is that of the entry
side of its arc (`label_arcEntry`), which is the entry side off Γ (`onGamma_arcEntry`), and the matching flip law
(`flip_law_fst` / `flip_law_snd`) excludes o + 1 there. The indicator of ⟨w, s⟩ is 0. -/
theorem lapLabels_gammaCell_of_not (C : Certificate σ V o) (w : Cell) (hw : GammaCell σ w) (s : Side)
    (h : ¬ (Exchanged σ w ∨ OnGamma σ ⟨w, s⟩)) : lapLabels σ C.τ ⟨w, s⟩ = o := by
  have hx : ¬ Exchanged σ w := fun hx => h (Or.inl hx)
  have hs : ¬ OnGamma σ ⟨w, s⟩ := fun hs => h (Or.inr hs)
  show C.τ ⟨w, s⟩ + gammaParity σ ⟨w, s⟩ = o
  rw [gammaParity_of_not σ _ hs, parity_add_zero]
  have hpos := (gammaCell_iff σ w).mp hw
  have hc1 : visitCount σ w = 1 := by
    rcases visitCount_cases σ w with h0 | h1 | h2
    · omega
    · exact h1
    · exact absurd (exchanged_of_double σ w h2) hx
  have hes : ¬ OnGamma σ ⟨w, arcEntry (oddColour w) (tiling σ w) s⟩ :=
    fun he => hs ((onGamma_arcEntry σ w s).mp he)
  rw [C.label_arcEntry w s]
  rcases (visitCount_one_iff σ w).mp hc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases (entry_iff_pair (oddColour w) _).mp (arcEntry_entry (oddColour w) (tiling σ w) s) with he | he
    · exact (hes (by rw [he]; exact h1)).elim
    · rw [he]
      exact parity_eq_of_ne_succ _ o (fun hl => hx ((C.flip_law_fst w h1 h2).mpr hl))
  · rcases (entry_iff_pair (oddColour w) _).mp (arcEntry_entry (oddColour w) (tiling σ w) s) with he | he
    · rw [he]
      exact parity_eq_of_ne_succ _ o (fun hl => hx ((C.flip_law_snd w h1 h2).mpr hl))
    · exact (hes (by rw [he]; exact h2)).elim

/-- **The local parity formula at a cell of Γ, for a general certificate** (origin label o arbitrary): for a cell
w of Γ(σ) and any side s — entry or exit, doubly passed cells included —
`lapLabels σ C.τ ⟨w, s⟩ = if Exchanged σ w ∨ OnGamma σ ⟨w, s⟩ then o + 1 else o`. -/
theorem lapLabels_gammaCell (C : Certificate σ V o) (w : Cell) (hw : GammaCell σ w) (s : Side) :
    lapLabels σ C.τ ⟨w, s⟩ = if Exchanged σ w ∨ OnGamma σ ⟨w, s⟩ then o + 1 else o := by
  rcases Classical.em (Exchanged σ w ∨ OnGamma σ ⟨w, s⟩) with h | h
  · rw [ite_eq_left h]
    exact C.lapLabels_of_exchanged_or_onGamma w s h
  · rw [ite_eq_right h]
    exact C.lapLabels_gammaCell_of_not w hw s h

end Certificate

/-! ## At an actual return, of any parity -/

/-- **The stage certificate at j+1 is the lap-label update of the one at j** (the step of the reviewed
`stageCertificate_τ`: `Certificate.propagateIter_τ` and `labelsIter_succ'`). -/
theorem stageCertificate_succ_τ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (q : LatticeHalfEdge) :
    (stageCertificate σ₀ hb (j + 1)).τ q = lapLabels (lapIter j σ₀) (stageCertificate σ₀ hb j).τ q := by
  show ((evenZeroCertificate σ₀ hb.even emptyVisited).propagateIter (j + 1)).τ q =
    lapLabels (lapIter j σ₀) ((evenZeroCertificate σ₀ hb.even emptyVisited).propagateIter j).τ q
  rw [Certificate.propagateIter_τ, Certificate.propagateIter_τ, labelsIter_succ']

/-- **The local formula at the actual return j, of any parity**: for a cell w of Γ_j and any side s, the actual
crossing parity at the return time of j + 1 is
`if Exchanged (lapIter j σ₀) w ∨ OnGamma (lapIter j σ₀) ⟨w, s⟩ then natParity (j + 1) else natParity j`.
Through the reviewed `stageCertificate_eq_history`, `stageCertificate_succ_τ` and `Certificate.lapLabels_gammaCell`
for the stage certificate at j cast to its origin label `natParity j` (`originIter_eq`). No oddness of j. -/
theorem historyParity_succ_gammaCell (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (w : Cell)
    (hw : GammaCells σ₀ j w) (s : Side) :
    historyParity σ₀ hb (j + 1) ⟨w, s⟩ =
      if Exchanged (lapIter j σ₀) w ∨ OnGamma (lapIter j σ₀) ⟨w, s⟩ then natParity (j + 1) else natParity j := by
  have h1 : (stageCertificate σ₀ hb (j + 1)).τ ⟨w, s⟩ = historyParity σ₀ hb (j + 1) ⟨w, s⟩ :=
    stageCertificate_eq_history σ₀ hb (j + 1) ⟨w, s⟩
  have h0 : originIter j 0 = natParity j := by
    rw [originIter_eq, parity_zero_add]
  rw [← h1, stageCertificate_succ_τ, natParity_succ]
  exact ((stageCertificate σ₀ hb j).castOrigin h0).lapLabels_gammaCell w hw s

/-- **The historical value at a contact**: the right-hand side of `historyParity_succ_gammaCell`. It is defined from
the index j and the stage field `lapIter j σ₀` alone — for a block-aligned start, the actual symbols at the
earlier return T_j (`W_returnTime_symbols`). -/
noncomputable def contactValue (σ₀ : SymbolField) (j : Nat) (w : Cell) (s : Side) : Parity :=
  if Exchanged (lapIter j σ₀) w ∨ OnGamma (lapIter j σ₀) ⟨w, s⟩ then natParity (j + 1) else natParity j

/-- The unfolding of `contactValue`. -/
theorem contactValue_eq (σ₀ : SymbolField) (j : Nat) (w : Cell) (s : Side) :
    contactValue σ₀ j w s =
      if Exchanged (lapIter j σ₀) w ∨ OnGamma (lapIter j σ₀) ⟨w, s⟩ then natParity (j + 1) else natParity j :=
  rfl

/-! ## The current component's raw label -/

/-- **Preservation of the label of p after the last contact**: the actual crossing parity of p at every return
from j+1 through i equals that at T_i (p's own cell lies in the fixed component; `lastContact_counters`). -/
theorem lastContact_historyParity_between (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (p : LatticeHalfEdge)
    (j : Nat) (hj : LastContact σ₀ i p j) :
    ∀ m, j < m → m ≤ i → historyParity σ₀ hb m p = historyParity σ₀ hb i p := by
  intro m hm1 hm2
  exact ((lastContact_counters hb hj p.cell p.side (.refl _) m hm1 hm2 p.side).2).symm

/-- **The label of p at T_{j+1} is the historical value**: the component of p at T_{j+1} is the fixed T_i component
(`lastContact_component`), so the witness ⟨w, s⟩ is T_{j+1}-connected to p; the actual crossing parity is constant
on that component (`historyParity_eq_of_connected` at j + 1), and the local formula gives its value at ⟨w, s⟩
(`historyParity_succ_gammaCell`). -/
theorem lastContact_historyParity_at_succ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (p : LatticeHalfEdge)
    (j : Nat) (hj : LastContact σ₀ i p j) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) (hg : GammaCells σ₀ j w) :
    historyParity σ₀ hb (j + 1) p = contactValue σ₀ j w s := by
  have hji : j + 1 ≤ i := Nat.succ_le_of_lt hj.1
  have hw1 : (tiling (lapIter (j + 1) σ₀)).CurveConnected p ⟨w, s⟩ :=
    (lastContact_component hj (j + 1) (Nat.lt_succ_self j) hji ⟨w, s⟩).mpr hw
  rw [historyParity_eq_of_connected σ₀ hb (j + 1) hw1]
  exact historyParity_succ_gammaCell σ₀ hb j w hg s

/-- **The current component's raw label is the historical value at its last contact**: for the last contact j of
the fixed T_i component of p and a contact witness ⟨w, s⟩ of that component with w on Γ_j,
`historyParity σ₀ hb i p = contactValue σ₀ j w s` — preservation after the last contact
(`lastContact_historyParity_between` at j + 1), then `lastContact_historyParity_at_succ` (component identity from
j+1 to i, constancy on a component, the local formula). A historical certificate: j and the predicates in
`contactValue σ₀ j w s` concern the earlier actual state T_j; nothing here claims they are recoverable from S_i, the
present rotor oracle or the present visitedness oracle. -/
theorem lastContact_historyParity (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (p : LatticeHalfEdge)
    (j : Nat) (hj : LastContact σ₀ i p j) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) (hg : GammaCells σ₀ j w) :
    historyParity σ₀ hb i p = contactValue σ₀ j w s := by
  rw [← lastContact_historyParity_between σ₀ hb i p j hj (j + 1) (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj.1)]
  exact lastContact_historyParity_at_succ σ₀ hb i p j hj w s hw hg

/-- **The same value at every return from j+1 through i.** -/
theorem lastContact_value_interval (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (p : LatticeHalfEdge)
    (j : Nat) (hj : LastContact σ₀ i p j) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) (hg : GammaCells σ₀ j w) :
    ∀ m, j < m → m ≤ i → historyParity σ₀ hb m p = contactValue σ₀ j w s := by
  intro m hm1 hm2
  rw [lastContact_historyParity_between σ₀ hb i p j hj m hm1 hm2]
  exact lastContact_historyParity σ₀ hb i p j hj w s hw hg

/-- **Independence from the chosen contact cell and side** at the greatest contact index: two witnesses of the last
contact give the same historical value (both equal the actual crossing parity of p at T_i). -/
theorem lastContact_value_unique (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (p : LatticeHalfEdge)
    (j : Nat) (hj : LastContact σ₀ i p j) (w w' : Cell) (s s' : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) (hg : GammaCells σ₀ j w)
    (hw' : (tiling (lapIter i σ₀)).CurveConnected p ⟨w', s'⟩) (hg' : GammaCells σ₀ j w') :
    contactValue σ₀ j w s = contactValue σ₀ j w' s' :=
  (lastContact_historyParity σ₀ hb i p j hj w s hw hg).symm.trans
    (lastContact_historyParity σ₀ hb i p j hj w' s' hw' hg')

/-- **Existence form**: if some cell of the fixed component is visited at T_i, there are a last contact j and a
contact witness ⟨w, s⟩, and the actual crossing parity of p at T_i is their historical value. -/
theorem exists_lastContact_value (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (p : LatticeHalfEdge)
    (hvis : ∃ (w : Cell) (s : Side), (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩ ∧
      visitedIter i σ₀ emptyVisited w = true) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact σ₀ i p j ∧ (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩ ∧
      GammaCells σ₀ j w ∧ historyParity σ₀ hb i p = contactValue σ₀ j w s := by
  obtain ⟨w₀, s₀, hw₀, hv₀⟩ := hvis
  obtain ⟨j, hj⟩ := lastContact_of_visited σ₀ i p w₀ s₀ hw₀ hv₀
  obtain ⟨w, s, hw, hg⟩ := lastContact_witness hj
  exact ⟨j, w, s, hj, hw, hg, lastContact_historyParity σ₀ hb i p j hj w s hw hg⟩

/-- **Through T_{i+3} for a certified component**: with the reviewed `ComponentCertificate` at i, the actual
crossing parity of p at the returns i, i+1, i+2, i+3 is the historical value (`ComponentCertificate.walker` at p's
own cell). -/
theorem ComponentCertificate.lastContact_historyParity_later {σ₀ : SymbolField} {i : Nat} {p : LatticeHalfEdge}
    {j : Nat} (hC : ComponentCertificate σ₀ i p) (hb : BlockAligned σ₀) (hj : LastContact σ₀ i p j) (w : Cell)
    (s : Side) (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) (hg : GammaCells σ₀ j w) :
    ∀ k, k ≤ 3 → historyParity σ₀ hb (i + k) p = contactValue σ₀ j w s := by
  intro k hk
  have h1 : historyParity σ₀ hb (i + k) p = historyParity σ₀ hb i p :=
    (hC.walker hb p.cell p.side (.refl _) k hk).2.2.2.1 p.side
  rw [h1]
  exact lastContact_historyParity σ₀ hb i p j hj w s hw hg

/-- **The same value at every return from j+1 through i+3** for a certified component
(`ComponentCertificate.lastContact_preserved_later` at p's own cell). -/
theorem ComponentCertificate.lastContact_value_interval_later {σ₀ : SymbolField} {i : Nat} {p : LatticeHalfEdge}
    {j : Nat} (hC : ComponentCertificate σ₀ i p) (hb : BlockAligned σ₀) (hj : LastContact σ₀ i p j) (w : Cell)
    (s : Side) (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) (hg : GammaCells σ₀ j w) :
    ∀ m, j < m → m ≤ i + 3 → historyParity σ₀ hb m p = contactValue σ₀ j w s := by
  intro m hm1 hm2
  have h1 : historyParity σ₀ hb m p = historyParity σ₀ hb i p :=
    (hC.lastContact_preserved_later hb hj p.cell p.side (.refl _) m hm1 hm2 p.side).2
  rw [h1]
  exact lastContact_historyParity σ₀ hb i p j hj w s hw hg

end TurmiteLean.Parity
