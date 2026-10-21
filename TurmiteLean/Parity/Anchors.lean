import TurmiteLean.Parity.Observable

/-!
# The core M7 anchors on actual crossing history

M7_PARITY_REDUCTION.md v4 §3 (Lemma P2, Theorem M7.1): at an odd return i, for a T_i curve K ≠ Γ_i through an
anchor cell w, the crossing parity τ_i(K) is a function of the stored state at w. Here the anchor VALUES are
functions of the observable fields only (`b1Value` of F0; `b2Value` of G1, F1; `b3Value` of fos and the
stored π(w); `cValue`), `anchorValue` dispatches on the record's own domain tests, and each rule is proved
on the ACTUAL crossing parity `historyParity` of a block-aligned return (`stageCertificate_eq_history`,
through `oddCertificate_τ`):

* (B1) w ∈ cells(Γ_i): τ_i(K) = [w ∉ F_i] (`b1_sound`). K's arc at w is off Γ_i because K ≠ Γ_i (derived,
  `not_onGamma_of_connected`), so w is passed once by Γ_i; (PI) at T_i with τ_i(Γ_i) = 1 and the exchange rule.
* (B2) w ∈ cells(Γ_{i+1}) ∖ cells(Γ_i): 0 if K's named arc is on Γ_{i+1}, else [w ∈ F_{i+1}] (`b2_sound`). The
  tile of w is the same at T_i and T_{i+1} (lap i does not touch w), the labels of w's arcs are transported by
  P1, Γ_{i+1}'s label at T_{i+1} is 0, and (PI) at T_i with σ_i(w) = σ_{i+1}(w).
* (B3) w ∈ Π_i: 1 if K's named arc is a stored fossil arc, else π(w) + 1 (`b3_sound`). The fossil label 1 at
  T_{i+1} (`fossil_label`) is transported to T_i by P1 through the untouched cell; (PI) at T_i.
* (C) w unvisited at T_i: 0 (`c_stored_sound` from the stored N on dom(N); `c_observed_sound` from a local
  observation at w outside dom(N), under the correctness premise `ObservationCorrect`).

The certificate-level forms (`Certificate.anchor_*`) hold for every certificate with origin label 1; the
history theorems instantiate the odd-return certificate. Both arcs of a cell may lie on one curve and both may
be fossil arcs: no distinctness is assumed, each needed one is derived from the named arc's membership.
`node7_anchor`/`node11_anchor` combine `anchorValue_sound` with `node7_history`/`node11_history` — p′ = the
anchor value, π′ = 1 + the anchor value — and `anchors_consistent` shows every recognised anchor of one curve
gives the same value. These are sufficiency results: a curve without a recognised anchor is simply not decided
here.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Incidence helpers -/

theorem onGamma_of_connected {σ : SymbolField} {p q : LatticeHalfEdge} (hp : OnGamma σ p)
    (h : (tiling σ).CurveConnected p q) : OnGamma σ q :=
  (tiling σ).curveGraph.connected_trans hp h

theorem not_onGamma_of_connected {σ : SymbolField} {p q : LatticeHalfEdge} (hq : ¬ OnGamma σ q)
    (h : (tiling σ).CurveConnected q p) : ¬ OnGamma σ p :=
  fun hp => hq (onGamma_of_connected hp ((tiling σ).curveGraph.connected_symm h))

/-- At a singly passed attachment site the companion occupies the other arc only: no half-edge of the
site's origin-curve arc is curve-connected to the other arc, so the companion passes its site once. -/
theorem companion_site_once (σ : SymbolField) (x : Cell) (u : Side) (h : AttachedAt σ x u) (s : Side)
    (hs : OnGamma σ ⟨x, s⟩) : ¬ (tiling σ).CurveConnected ⟨x, u⟩ ⟨x, s⟩ :=
  fun hc => h.2.2 (onGamma_of_connected hs ((tiling σ).curveGraph.connected_symm hc))

theorem parity_left_solve (a b c : Parity) : a + b = c ↔ b = c + a := by
  revert a b c; decide

/-! ## The anchor rules at the certificate level -/

namespace Certificate
variable {σ : SymbolField} {V : Cell → Bool}

/-- (B1). A cell of the origin curve on a curve other than Γ: the curve's label is [w not exchanged]. K's arc
at w is off Γ (derived from K ≠ Γ), so w is passed once; (PI) with the origin label 1. -/
theorem anchor_gamma (C : Certificate σ V 1) (w : Cell) (hw : GammaCell σ w) (q : LatticeHalfEdge)
    (hq : ¬ OnGamma σ q) (k : Side) (hk : (tiling σ).CurveConnected q ⟨w, k⟩) :
    C.τ q = if Exchanged σ w then 0 else 1 := by
  have hk' : ¬ OnGamma σ ⟨w, k⟩ := not_onGamma_of_connected hq hk
  have hpos := (gammaCell_iff σ w).mp hw
  have hc : visitCount σ w = 1 := by
    rcases visitCount_cases σ w with h | h | h
    · omega
    · exact h
    · exact absurd ((visitCount_two_iff σ w).mp h k) hk'
  obtain ⟨e, he⟩ := hw
  have hke : k ≠ e := fun h => hk' (by rw [h]; exact he)
  have hkm : k ≠ (tiling σ w).mate e := fun h => hk' (by rw [h]; exact (onGamma_mate σ w e).mpr he)
  have hcell : parity (σ w) = 1 + C.τ ⟨w, k⟩ := by
    rw [C.cell_equation_arcs w e k hke hkm, C.gamma_label he]
  have ht : C.τ ⟨w, k⟩ = parity (σ w) + 1 := (parity_left_solve 1 _ _).mp hcell.symm
  rw [C.constant_on_connected hk, ht]
  by_cases hE : Exchanged σ w
  · simp only [hE, ↓reduceIte]
    rw [(exchanged_single_iff σ w hc).mp hE]
    decide
  · simp only [hE, ↓reduceIte]
    have h0 : parity (σ w) = 0 := by
      rcases parity_cases (parity (σ w)) with h | h
      · exact h
      · exact absurd ((exchanged_single_iff σ w hc).mpr h) hE
    rw [h0]
    decide

/-- (B2, the named arc on the next origin curve). A cell off Γ(σ) whose named arc lies on Γ(lapSymbols σ):
label 0 — the next origin label, transported to σ through the untouched cell (P1). -/
theorem anchor_next_gamma_arc (C : Certificate σ V 1) (w : Cell) (hw : ¬ GammaCell σ w)
    (q : LatticeHalfEdge) (k : Side) (hk : (tiling σ).CurveConnected q ⟨w, k⟩)
    (hk1 : OnGamma (lapSymbols σ) ⟨w, k⟩) : C.τ q = 0 := by
  have hu : Untouched σ w := (not_gammaCell_iff σ w).mp hw
  rw [C.constant_on_connected hk, ← untouched_labels hu C.τ k]
  exact (C.next_gamma_label hk1).trans (by decide : (1 : Parity) + 1 = 0)

/-- (B2, the named arc off the next origin curve). A cell off Γ(σ), on Γ(lapSymbols σ), whose named arc is
not on it: the label is the exchange indicator of the next lap — the cell is passed once by the next
origin curve, whose arc at w carries 0; (PI) at σ with σ w = (lapSymbols σ) w. -/
theorem anchor_next_gamma_other (C : Certificate σ V 1) (w : Cell) (hw : ¬ GammaCell σ w)
    (hw1 : GammaCell (lapSymbols σ) w) (q : LatticeHalfEdge) (k : Side)
    (hk : (tiling σ).CurveConnected q ⟨w, k⟩) (hk1 : ¬ OnGamma (lapSymbols σ) ⟨w, k⟩) :
    C.τ q = if Exchanged (lapSymbols σ) w then 1 else 0 := by
  have hu : Untouched σ w := (not_gammaCell_iff σ w).mp hw
  have hpos := (gammaCell_iff _ w).mp hw1
  have hc : visitCount (lapSymbols σ) w = 1 := by
    rcases visitCount_cases (lapSymbols σ) w with h | h | h
    · omega
    · exact h
    · exact absurd ((visitCount_two_iff _ w).mp h k) hk1
  obtain ⟨e, he⟩ := hw1
  have hke : k ≠ e := fun h => hk1 (by rw [h]; exact he)
  have hkm : k ≠ (tiling σ w).mate e := by
    intro h
    apply hk1
    rw [h, ← untouched_tile hu]
    exact (onGamma_mate _ w e).mpr he
  have he0 : C.τ ⟨w, e⟩ = 0 := by
    rw [← untouched_labels hu C.τ e]
    exact (C.next_gamma_label he).trans (by decide : (1 : Parity) + 1 = 0)
  have hcell : parity (σ w) = C.τ ⟨w, k⟩ := by
    rw [C.cell_equation_arcs w e k hke hkm, he0, parity_zero_add]
  rw [C.constant_on_connected hk, ← hcell, ← untouched_symbol hu]
  by_cases hE : Exchanged (lapSymbols σ) w
  · simp only [hE, ↓reduceIte]
    exact (exchanged_single_iff _ w hc).mp hE
  · simp only [hE, ↓reduceIte]
    rcases parity_cases (parity (lapSymbols σ w)) with h | h
    · exact h
    · exact absurd ((exchanged_single_iff _ w hc).mpr h) hE

/-- (B3, the named arc on a fossil). A cell off Γ(σ) whose named arc lies on a companion attached by the lap
of `lapSymbols σ` — the hypothesis is `OnCompanion (lapSymbols σ) ⟨w, k⟩`, a curve of the tiling of
`lapSymbols σ` through a site of THAT lap (for σ = T_i with i odd: the even lap i+1, so a fossil of Φ_i in
the T_{i+1} tiling), not `OnCompanion σ`: label 1 — the fossil label at the next return, transported to σ
through the untouched cell (P1). -/
theorem anchor_fossil_arc (C : Certificate σ V 1) (w : Cell) (hw : ¬ GammaCell σ w) (q : LatticeHalfEdge)
    (k : Side) (hk : (tiling σ).CurveConnected q ⟨w, k⟩) (hf : OnCompanion (lapSymbols σ) ⟨w, k⟩) :
    C.τ q = 1 := by
  have hu : Untouched σ w := (not_gammaCell_iff σ w).mp hw
  obtain ⟨x, u, ⟨hx1, hx, hxu⟩, hc⟩ := hf
  let C' := C.propagate.castOrigin (by decide : (1 : Parity) + 1 = 0)
  have hxu' : C'.τ ⟨x, u⟩ = 1 := C'.fossil_label x hx1 hx u hxu
  have hwk : C'.τ ⟨w, k⟩ = 1 := (C'.constant_on_connected hc).symm.trans hxu'
  rw [C.constant_on_connected hk, ← untouched_labels hu C.τ k]
  exact hwk

/-- (B3, the named arc not a fossil arc). A cell off Γ(σ) carrying an arc of a companion attached by the lap
of `lapSymbols σ` (`CompanionCell (lapSymbols σ) w`: a fossil cell, in the T_{i+1} tiling) whose named arc is
not such an arc (`¬ OnCompanion (lapSymbols σ) ⟨w, k⟩`): the label is the symbol parity plus one — (PI) at σ
with the fossil arc's label 1. The named arc may itself lie on the same curve as the fossil arc; nothing
about that is assumed. -/
theorem anchor_fossil_other (C : Certificate σ V 1) (w : Cell) (hw : ¬ GammaCell σ w)
    (hwf : CompanionCell (lapSymbols σ) w) (q : LatticeHalfEdge) (k : Side)
    (hk : (tiling σ).CurveConnected q ⟨w, k⟩) (hk1 : ¬ OnCompanion (lapSymbols σ) ⟨w, k⟩) :
    C.τ q = parity (σ w) + 1 := by
  have hu : Untouched σ w := (not_gammaCell_iff σ w).mp hw
  obtain ⟨f, hf⟩ := hwf
  have hkf : k ≠ f := fun h => hk1 (by rw [h]; exact hf)
  have hkm : k ≠ (tiling σ w).mate f := by
    intro h
    apply hk1
    rw [h, ← untouched_tile hu]
    exact (onCompanion_mate _ w f).mpr hf
  have hf1 : C.τ ⟨w, f⟩ = 1 := C.anchor_fossil_arc w hw ⟨w, f⟩ f (.refl _) hf
  have hcell : parity (σ w) = 1 + C.τ ⟨w, k⟩ := by
    rw [C.cell_equation_arcs w f k hkf hkm, hf1]
  rw [C.constant_on_connected hk]
  exact (parity_left_solve 1 _ _).mp hcell.symm

/-- (C). A curve through an unvisited cell has label 0. -/
theorem anchor_unvisited {o : Parity} (C : Certificate σ V o) (w : Cell) (hw : V w = false)
    (q : LatticeHalfEdge) (k : Side) (hk : (tiling σ).CurveConnected q ⟨w, k⟩) : C.τ q = 0 := by
  rw [C.constant_on_connected hk]
  exact C.unvisited_zero w hw k

end Certificate

/-! ## The anchor values, from the stored fields only -/

/-- (B1): `[w ∉ F_i]`, from the stored exchange set F0. -/
noncomputable def b1Value (F0 : Cell → Prop) (w : Cell) : Parity := if F0 w then 0 else 1

/-- (B2): 0 if the named arc ⟨w, k⟩ is a stored Γ_{i+1} arc, else `[w ∈ F_{i+1}]`; from G1 and F1. -/
noncomputable def b2Value (G1 : LatticeHalfEdge → Prop) (F1 : Cell → Prop) (w : Cell) (k : Side) :
    Parity :=
  if G1 ⟨w, k⟩ then 0 else if F1 w then 1 else 0

/-- (B3): 1 if the named arc ⟨w, k⟩ is a stored fossil arc, else the stored π(w) + 1; from fos and π(w). -/
noncomputable def b3Value (fos : LatticeHalfEdge → Prop) (πw : Parity) (w : Cell) (k : Side) : Parity :=
  if fos ⟨w, k⟩ then 1 else πw + 1

/-- (C): 0. -/
def cValue : Parity := 0

/-- (C) from the stored visitedness bit at w: available iff the bit is `false`. -/
def cStored : Bool → Option Parity
  | false => some cValue
  | true => none

/-- (C) from a local observation at w (`none`: no observation made): available iff w is observed unvisited. -/
def cObserved : Option Bool → Option Parity
  | some false => some cValue
  | _ => none

/-- A local visitedness observation at the single cell w is correct when, if made, it reports the actual
walker's visited flag at T_i. The decoder receives this one optional bit, never the visited set. -/
def ObservationCorrect (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (w : Cell) (obs : Option Bool) :
    Prop :=
  ∀ b, obs = some b → (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w = b

/-- The anchor value of the curve through the named arc ⟨w, k⟩, from the record, the named arc and the
optional local observation: (B1) on stored cells(Γ_i); (B2) on stored cells(Γ_{i+1}) off Γ_i; (B3) on the
stored Π; (C) from the stored N on dom(N), from the observation outside it; `none` when no rule applies. -/
noncomputable def anchorValue (S : ObservableState) (w : Cell) (k : Side) (obs : Option Bool) :
    Option Parity :=
  if S.Gamma0Cell w then some (b1Value S.F0 w)
  else if S.Gamma1Cell w then some (b2Value S.G1 S.F1 w k)
  else if h : S.PiDom w then some (b3Value S.fos (S.π ⟨w, h⟩) w k)
  else if h : S.NDom w then cStored (S.N ⟨w, h⟩)
  else cObserved obs

/-- The named arc is well defined: naming the arc by the T_i mate of k at w gives the same anchor value for a
realising record — the (B2) and (B3) tests are arc tests (Γ_{i+1} and the fossils are closed under the mate
at w, whose tile is the same at T_i and T_{i+1} off Γ_i), and (B1), (C) do not read k. -/
theorem anchorValue_mate (σ₀ : SymbolField) (i : Nat) (S : ObservableState) (hS : Realises S σ₀ i)
    (w : Cell) (k : Side) (obs : Option Bool) :
    anchorValue S w ((tiling (lapIter i σ₀) w).mate k) obs = anchorValue S w k obs := by
  unfold anchorValue
  by_cases h0 : S.Gamma0Cell w
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    have hu : Untouched (lapIter i σ₀) w :=
      (not_gammaCell_iff _ w).mp (fun hg => h0 ((hS.gamma0_iff w).mpr hg))
    have ht : tiling (lapIter (i + 1) σ₀) w = tiling (lapIter i σ₀) w := by
      rw [lapIter_succ']
      exact untouched_tile hu
    by_cases h1 : S.Gamma1Cell w
    · simp only [h1, ↓reduceIte]
      unfold b2Value
      have key : S.G1 ⟨w, (tiling (lapIter i σ₀) w).mate k⟩ ↔ S.G1 ⟨w, k⟩ := by
        rw [hS.G1_iff, hS.G1_iff, ← ht]
        exact onGamma_mate _ w k
      rw [key]
    · simp only [h1, ↓reduceIte]
      by_cases hp : S.PiDom w
      · simp only [hp, ↓reduceDIte]
        unfold b3Value
        have key : S.fos ⟨w, (tiling (lapIter i σ₀) w).mate k⟩ ↔ S.fos ⟨w, k⟩ := by
          rw [hS.fos_iff, hS.fos_iff, ← ht]
          exact onCompanion_mate _ w k
        rw [key]
      · simp only [hp, ↓reduceDIte]

/-! ## Soundness on actual crossing history -/

/-- (B1) on actual history. -/
theorem b1_sound (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1)
    (S : ObservableState) (hS : Realises S σ₀ i) (w : Cell) (hw : S.Gamma0Cell w) (q : LatticeHalfEdge)
    (hq : ¬ OnGamma (lapIter i σ₀) q) (k : Side) (hk : (tiling (lapIter i σ₀)).CurveConnected q ⟨w, k⟩) :
    historyParity σ₀ hb i q = b1Value S.F0 w := by
  rw [← oddCertificate_τ σ₀ hb i hi,
    (oddCertificate σ₀ hb i hi).anchor_gamma w ((hS.gamma0_iff w).mp hw) q hq k hk]
  unfold b1Value
  rw [hS.F0_iff]

/-- (B2) on actual history. -/
theorem b2_sound (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1)
    (S : ObservableState) (hS : Realises S σ₀ i) (w : Cell) (hw0 : ¬ S.Gamma0Cell w)
    (hw1 : S.Gamma1Cell w) (q : LatticeHalfEdge) (k : Side)
    (hk : (tiling (lapIter i σ₀)).CurveConnected q ⟨w, k⟩) :
    historyParity σ₀ hb i q = b2Value S.G1 S.F1 w k := by
  have e1 : lapIter (i + 1) σ₀ = lapSymbols (lapIter i σ₀) := lapIter_succ' i σ₀
  have hw : ¬ GammaCell (lapIter i σ₀) w := fun hg => hw0 ((hS.gamma0_iff w).mpr hg)
  unfold b2Value
  rw [← oddCertificate_τ σ₀ hb i hi]
  by_cases hg : S.G1 ⟨w, k⟩
  · simp only [hg, ↓reduceIte]
    have hg' : OnGamma (lapSymbols (lapIter i σ₀)) ⟨w, k⟩ := by
      rw [← e1]
      exact (hS.G1_iff _).mp hg
    exact (oddCertificate σ₀ hb i hi).anchor_next_gamma_arc w hw q k hk hg'
  · simp only [hg, ↓reduceIte]
    have hg' : ¬ OnGamma (lapSymbols (lapIter i σ₀)) ⟨w, k⟩ := by
      rw [← e1]
      exact fun h => hg ((hS.G1_iff _).mpr h)
    have hw1' : GammaCell (lapSymbols (lapIter i σ₀)) w := by
      rw [← e1]
      exact (hS.gamma1_iff w).mp hw1
    rw [(oddCertificate σ₀ hb i hi).anchor_next_gamma_other w hw hw1' q k hk hg', hS.F1_iff, e1]

/-- (B3) on actual history. -/
theorem b3_sound (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1)
    (S : ObservableState) (hS : Realises S σ₀ i) (w : Cell) (hw : S.PiDom w) (q : LatticeHalfEdge)
    (k : Side) (hk : (tiling (lapIter i σ₀)).CurveConnected q ⟨w, k⟩) :
    historyParity σ₀ hb i q = b3Value S.fos (S.π ⟨w, hw⟩) w k := by
  have e1 : lapIter (i + 1) σ₀ = lapSymbols (lapIter i σ₀) := lapIter_succ' i σ₀
  have hw' := hw
  obtain ⟨hwf, hwg0, _⟩ := hw'
  have hw0 : ¬ GammaCell (lapIter i σ₀) w := fun hg => hwg0 ((hS.gamma0_iff w).mpr hg)
  unfold b3Value
  rw [← oddCertificate_τ σ₀ hb i hi]
  by_cases hf : S.fos ⟨w, k⟩
  · simp only [hf, ↓reduceIte]
    have hf' : OnCompanion (lapSymbols (lapIter i σ₀)) ⟨w, k⟩ := by
      rw [← e1]
      exact (hS.fos_iff _).mp hf
    exact (oddCertificate σ₀ hb i hi).anchor_fossil_arc w hw0 q k hk hf'
  · simp only [hf, ↓reduceIte]
    have hf' : ¬ OnCompanion (lapSymbols (lapIter i σ₀)) ⟨w, k⟩ := by
      rw [← e1]
      exact fun h => hf ((hS.fos_iff _).mpr h)
    have hwf' : CompanionCell (lapSymbols (lapIter i σ₀)) w := by
      rw [← e1]
      exact (hS.fosCell_iff w).mp hwf
    rw [(oddCertificate σ₀ hb i hi).anchor_fossil_other w hw0 hwf' q k hk hf', hS.π_eq w hw]

/-- (C) from the stored visitedness, on actual history. -/
theorem c_stored_sound (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1)
    (S : ObservableState) (hS : Realises S σ₀ i) (w : Cell) (hw : S.NDom w) (hN : S.N ⟨w, hw⟩ = false)
    (q : LatticeHalfEdge) (k : Side) (hk : (tiling (lapIter i σ₀)).CurveConnected q ⟨w, k⟩) :
    historyParity σ₀ hb i q = cValue := by
  rw [← oddCertificate_τ σ₀ hb i hi]
  have hv : visitedIter i σ₀ emptyVisited w = false := by
    rw [← hS.N_eq w hw]
    exact hN
  exact (oddCertificate σ₀ hb i hi).anchor_unvisited w hv q k hk

/-- (C) from a correct local observation, on actual history. -/
theorem c_observed_sound (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (w : Cell)
    (obs : Option Bool) (hobs : ObservationCorrect σ₀ hb i w obs) (h : obs = some false)
    (q : LatticeHalfEdge) (k : Side) (hk : (tiling (lapIter i σ₀)).CurveConnected q ⟨w, k⟩) :
    historyParity σ₀ hb i q = cValue := by
  rw [← oddCertificate_τ σ₀ hb i hi]
  have hv : visitedIter i σ₀ emptyVisited w = false := by
    rw [← W_returnTime_visited σ₀ hb i]
    exact hobs false h
  exact (oddCertificate σ₀ hb i hi).anchor_unvisited w hv q k hk

/-- **Anchor soundness.** For a block-aligned start, an odd return i, a realising record, a T_i curve
K ≠ Γ_i through the named arc ⟨w, k⟩ and a correct local observation: whenever `anchorValue` returns a value,
it is the actual crossing parity of K at T_i. -/
theorem anchorValue_sound (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1)
    (S : ObservableState) (hS : Realises S σ₀ i) (q : LatticeHalfEdge) (hq : ¬ OnGamma (lapIter i σ₀) q)
    (w : Cell) (k : Side) (hk : (tiling (lapIter i σ₀)).CurveConnected q ⟨w, k⟩) (obs : Option Bool)
    (hobs : ObservationCorrect σ₀ hb i w obs) (v : Parity) (hv : anchorValue S w k obs = some v) :
    historyParity σ₀ hb i q = v := by
  unfold anchorValue at hv
  split at hv
  case isTrue h0 =>
    rw [← Option.some.inj hv]
    exact b1_sound σ₀ hb i hi S hS w h0 q hq k hk
  case isFalse h0 =>
    split at hv
    case isTrue h1 =>
      rw [← Option.some.inj hv]
      exact b2_sound σ₀ hb i hi S hS w h0 h1 q k hk
    case isFalse h1 =>
      split at hv
      case isTrue hp =>
        rw [← Option.some.inj hv]
        exact b3_sound σ₀ hb i hi S hS w hp q k hk
      case isFalse hp =>
        split at hv
        case isTrue hn =>
          cases hN : S.N ⟨w, hn⟩
          case false =>
            rw [hN] at hv
            rw [← Option.some.inj hv]
            exact c_stored_sound σ₀ hb i hi S hS w hn hN q k hk
          case true =>
            rw [hN] at hv
            simp [cStored] at hv
        case isFalse hn =>
          cases obs with
          | none => simp [cObserved] at hv
          | some b =>
            cases b with
            | false =>
              rw [← Option.some.inj hv]
              exact c_observed_sound σ₀ hb i hi w (some false) hobs rfl q k hk
            | true => simp [cObserved] at hv

/-- The same, stated on the raw counters: the actual crossing count of K's edge modulo 2 is the anchor value. -/
theorem anchorValue_sound_counters (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1)
    (S : ObservableState) (hS : Realises S σ₀ i) (q : LatticeHalfEdge) (hq : ¬ OnGamma (lapIter i σ₀) q)
    (w : Cell) (k : Side) (hk : (tiling (lapIter i σ₀)).CurveConnected q ⟨w, k⟩) (obs : Option Bool)
    (hobs : ObservationCorrect σ₀ hb i w obs) (v : Parity) (hv : anchorValue S w k obs = some v) :
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters q % 2 = v.val :=
  congrArg Fin.val (anchorValue_sound σ₀ hb i hi S hS q hq w k hk obs hobs v hv)

/-- **Consistency.** Two recognised anchors of one curve give the same value. -/
theorem anchors_consistent (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1)
    (S : ObservableState) (hS : Realises S σ₀ i) (q : LatticeHalfEdge) (hq : ¬ OnGamma (lapIter i σ₀) q)
    (w : Cell) (k : Side) (hk : (tiling (lapIter i σ₀)).CurveConnected q ⟨w, k⟩) (obs : Option Bool)
    (hobs : ObservationCorrect σ₀ hb i w obs) (v : Parity) (hv : anchorValue S w k obs = some v)
    (w' : Cell) (k' : Side) (hk' : (tiling (lapIter i σ₀)).CurveConnected q ⟨w', k'⟩) (obs' : Option Bool)
    (hobs' : ObservationCorrect σ₀ hb i w' obs') (v' : Parity) (hv' : anchorValue S w' k' obs' = some v') :
    v = v' :=
  (anchorValue_sound σ₀ hb i hi S hS q hq w k hk obs hobs v hv).symm.trans
    (anchorValue_sound σ₀ hb i hi S hS q hq w' k' hk' obs' hobs' v' hv')

/-- **Extensionality.** Two actual block-aligned returns realising one record, each with a curve off its
origin curve through the same named arc, and one observation correct for both: the two curves have the same
actual crossing parity whenever the anchor value is available. -/
theorem anchor_ext (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀') (i i' : Nat)
    (hi : i % 2 = 1) (hi' : i' % 2 = 1) (S : ObservableState) (hS : Realises S σ₀ i)
    (hS' : Realises S σ₀' i') (q q' : LatticeHalfEdge) (hq : ¬ OnGamma (lapIter i σ₀) q)
    (hq' : ¬ OnGamma (lapIter i' σ₀') q') (w : Cell) (k : Side)
    (hk : (tiling (lapIter i σ₀)).CurveConnected q ⟨w, k⟩)
    (hk' : (tiling (lapIter i' σ₀')).CurveConnected q' ⟨w, k⟩) (obs : Option Bool)
    (hobs : ObservationCorrect σ₀ hb i w obs) (hobs' : ObservationCorrect σ₀' hb' i' w obs) (v : Parity)
    (hv : anchorValue S w k obs = some v) :
    historyParity σ₀ hb i q = historyParity σ₀' hb' i' q' := by
  rw [anchorValue_sound σ₀ hb i hi S hS q hq w k hk obs hobs v hv,
    anchorValue_sound σ₀' hb' i' hi' S hS' q' hq' w k hk' obs hobs' v hv]

/-! ## The anchors decide the node-(7′) and node-(11′) formulas -/

/-- **Node (7′) by an anchor.** For a node-(7) decision cell y with role arc a on Γ_{i+3} and other-arc side
b: if the T_i curve through ⟨y, b⟩ carries a recognised anchor ⟨w, k⟩ with value v, then p′(y) = v and lap
i+3 exchanges y iff v = 1. The answer is determined by the record's fields at w (F0; G1 and F1; fos and π(w);
N(w)), the named arc ⟨w, k⟩, and the observation at w when w is outside dom(N). -/
theorem node7_anchor (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (y : Cell)
    (h : Node7Domain σ₀ i y) (a : Side) (ha : OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩) (b : Side)
    (hb1 : b ≠ a) (hb2 : b ≠ (tiling (lapIter (i + 3) σ₀) y).mate a) (S : ObservableState)
    (hS : Realises S σ₀ i) (w : Cell) (k : Side)
    (hk : (tiling (lapIter i σ₀)).CurveConnected ⟨y, b⟩ ⟨w, k⟩) (obs : Option Bool)
    (hobs : ObservationCorrect σ₀ hb i w obs) (v : Parity) (hv : anchorValue S w k obs = some v) :
    parity (lapIter (i + 3) σ₀ y) = v ∧ (ExchangeSet σ₀ (i + 3) y ↔ v = 1) := by
  have h' := h
  obtain ⟨_, _, hk2⟩ := h'
  have hq : ¬ OnGamma (lapIter i σ₀) ⟨y, b⟩ := fun hg => hk2 (Or.inl ⟨b, hg⟩)
  have hv' := anchorValue_sound σ₀ hb i hi S hS ⟨y, b⟩ hq w k hk obs hobs v hv
  rw [node7_history σ₀ hb i hi y h a ha b hb1 hb2, node7_exchange_history σ₀ hb i hi y h a ha b hb1 hb2,
    hv']
  exact ⟨rfl, Iff.rfl⟩

/-- **Node (11′) by an anchor.** For a node-(11) decision cell z with fossil arc f and other-arc side b: if
the T_i curve through ⟨z, b⟩ carries a recognised anchor ⟨w, k⟩ with value v, then π′(z) = 1 + v. -/
theorem node11_anchor (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (z : Cell)
    (h : Node11Domain σ₀ i z) (f : Side) (hf : AttachedArcs σ₀ (i + 3) ⟨z, f⟩) (b : Side) (hb1 : b ≠ f)
    (hb2 : b ≠ (tiling (lapIter (i + 3) σ₀) z).mate f) (S : ObservableState) (hS : Realises S σ₀ i)
    (w : Cell) (k : Side) (hk : (tiling (lapIter i σ₀)).CurveConnected ⟨z, b⟩ ⟨w, k⟩) (obs : Option Bool)
    (hobs : ObservationCorrect σ₀ hb i w obs) (v : Parity) (hv : anchorValue S w k obs = some v) :
    parity (lapIter (i + 2) σ₀ z) = 1 + v := by
  have h' := h
  obtain ⟨_, hk2⟩ := h'
  have hq : ¬ OnGamma (lapIter i σ₀) ⟨z, b⟩ := fun hg => hk2 (Or.inl ⟨b, hg⟩)
  have hv' := anchorValue_sound σ₀ hb i hi S hS ⟨z, b⟩ hq w k hk obs hobs v hv
  rw [node11_history σ₀ hb i hi z h f hf b hb1 hb2, hv']

/-! ## The blank start -/

theorem anchorValue_sound_blank (i : Nat) (hi : i % 2 = 1) (q : LatticeHalfEdge)
    (hq : ¬ OnGamma (lapIter i blank) q) (w : Cell) (k : Side)
    (hk : (tiling (lapIter i blank)).CurveConnected q ⟨w, k⟩) (obs : Option Bool)
    (hobs : ObservationCorrect blank blank_blockAligned i w obs) (v : Parity)
    (hv : anchorValue (observe blank i) w k obs = some v) :
    historyParity blank blank_blockAligned i q = v :=
  anchorValue_sound blank blank_blockAligned i hi (observe blank i) (observe_realises blank i) q hq w k hk
    obs hobs v hv

end TurmiteLean.Parity
