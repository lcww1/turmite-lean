import TurmiteLean.Parity.StoredArcs

/-!
# Domain-restricted geometry and visitedness lookups

M7_PARITY_REDUCTION.md v4 §4 ("Oracles and their domains"): the geometry oracle Q_rot(c) = r_i(c) is permitted
only for c ∉ M_i, the visitedness oracle Q_vis(u) = χ_{V_i}(u) only for u ∉ dom(N_i); on the material the
rotors are (K1), and ρ_{i+2} = r_i ⊕ [F_i] ⊕ [F_{i+1}] there. Here:

* `materialRotor R x h` is the T_i rotor recovered from the refined record on its material (a total function
  of the cell and its membership proof; `materialRotor1`, `materialRotor2` flip on F0, then F1);
* `rotorLookup R oracle x` answers the recovered rotor on the material and the oracle elsewhere, the oracle's
  ARGUMENT TYPE being the cells outside the material (`{c // ¬ R.Material c}`); `rotorLookup1`, `rotorLookup2`
  are the T_{i+1}, T_{i+2} rotor fields — the recovered next-stage rotors on the material and the SAME T_i
  oracle outside it, which the no-flip facts justify;
* `visitedLookup S oracle u` answers the stored N on dom(N) and the oracle elsewhere, the oracle's argument
  type being the cells outside dom(N).

The branch is selected by the record's own domain test (`Material`, `NDom`); the oracle's correctness is a
separate premise (`RotorOracleCorrect`, `VisOracleCorrect`: the oracle reports the actual T_i rotor /
visited flag). Proved: the branch equations, correctness against the actual return state for every realising
block-aligned return (`rotorLookup_correct`, `rotorLookup1_correct`, `rotorLookup2_correct`,
`visitedLookup_correct`), extensionality under equal stored data and equal relevant oracle answers
(`rotorLookup_ext`, `visitedLookup_ext`), that stored cells need no oracle at all (`rotorLookup_material_ext`,
`visitedLookup_stored_ext`), and the no-flip facts: a cell off the material is untouched by laps i, i+1,
i+2 (`offMaterial_untouchedDuring`, through the containments F_j ⊆ cells(Γ_j) ⊆ M for j = i, i+1 and
cells(Γ_{i+2}) ⊆ cells(Γ_{i+1}) ∪ cells(Φ_i) ⊆ M, the existing `gammaCells_succ_subset`), so its T_i rotor is
its rotor at T_{i+1}, T_{i+2} and T_{i+3} (`rotor_offMaterial`), and the exchange sets of the three laps lie in
the material (`exchanged_subset_material`).

These are mathematical state-only functions (classical `if` on the record's propositions; the oracles are
arbitrary functions on their restricted domains), not executable finite-query code: nothing here is a
finite adaptive-query implementation, a query bound or a trace termination claim.
-/

namespace TurmiteLean.Parity
open Classical

theorem optionGet_of_eq_some {α : Type} {o : Option α} {a : α} (h : o = some a) (hs : o.isSome = true) :
    o.get hs = a := by
  subst h
  rfl

namespace StoredArcState
variable (R : StoredArcState)

/-- The T_i rotor recovered on the material. -/
noncomputable def materialRotor (x : Cell) (h : R.Material x) : Rotor :=
  rotorOfTile (oddColour x) ((R.recoverTile x).get (R.recoverTile_isSome x h))

/-- The T_{i+1} rotor on the material: flipped on F0. -/
noncomputable def materialRotor1 (x : Cell) (h : R.Material x) : Rotor :=
  if R.F0 x then Tile.switchRotor (R.materialRotor x h) else R.materialRotor x h

/-- The T_{i+2} rotor on the material: flipped on F0, then on F1. -/
noncomputable def materialRotor2 (x : Cell) (h : R.Material x) : Rotor :=
  if R.F1 x then Tile.switchRotor (R.materialRotor1 x h) else R.materialRotor1 x h

/-- Geometry lookup at T_i: the recovered rotor on the material, the oracle — typed on the cells outside the
material — elsewhere. -/
noncomputable def rotorLookup (oracle : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) : Rotor :=
  if h : R.Material x then R.materialRotor x h else oracle ⟨x, h⟩

/-- The T_{i+1} rotor field: the next-stage rotor on the material, the T_i oracle outside it. -/
noncomputable def rotorLookup1 (oracle : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) : Rotor :=
  if h : R.Material x then R.materialRotor1 x h else oracle ⟨x, h⟩

/-- The T_{i+2} rotor field: the second next-stage rotor on the material, the T_i oracle outside it. -/
noncomputable def rotorLookup2 (oracle : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) : Rotor :=
  if h : R.Material x then R.materialRotor2 x h else oracle ⟨x, h⟩

/-! ### Branch equations -/

theorem rotorLookup_material (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) (h : R.Material x) :
    R.rotorLookup o x = R.materialRotor x h := by
  simp only [rotorLookup, h, ↓reduceDIte]
theorem rotorLookup_oracle (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) (h : ¬ R.Material x) :
    R.rotorLookup o x = o ⟨x, h⟩ := by
  simp only [rotorLookup, h, ↓reduceDIte]
theorem rotorLookup1_material (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) (h : R.Material x) :
    R.rotorLookup1 o x = R.materialRotor1 x h := by
  simp only [rotorLookup1, h, ↓reduceDIte]
theorem rotorLookup1_oracle (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) (h : ¬ R.Material x) :
    R.rotorLookup1 o x = o ⟨x, h⟩ := by
  simp only [rotorLookup1, h, ↓reduceDIte]
theorem rotorLookup2_material (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) (h : R.Material x) :
    R.rotorLookup2 o x = R.materialRotor2 x h := by
  simp only [rotorLookup2, h, ↓reduceDIte]
theorem rotorLookup2_oracle (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) (h : ¬ R.Material x) :
    R.rotorLookup2 o x = o ⟨x, h⟩ := by
  simp only [rotorLookup2, h, ↓reduceDIte]

/-! ### Extensionality under equal stored data and equal relevant oracle answers -/

theorem rotorLookup_ext (o o' : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (hx : ∀ h : ¬ R.Material x, o ⟨x, h⟩ = o' ⟨x, h⟩) : R.rotorLookup o x = R.rotorLookup o' x := by
  by_cases h : R.Material x
  · rw [R.rotorLookup_material o x h, R.rotorLookup_material o' x h]
  · rw [R.rotorLookup_oracle o x h, R.rotorLookup_oracle o' x h, hx h]
theorem rotorLookup1_ext (o o' : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (hx : ∀ h : ¬ R.Material x, o ⟨x, h⟩ = o' ⟨x, h⟩) : R.rotorLookup1 o x = R.rotorLookup1 o' x := by
  by_cases h : R.Material x
  · rw [R.rotorLookup1_material o x h, R.rotorLookup1_material o' x h]
  · rw [R.rotorLookup1_oracle o x h, R.rotorLookup1_oracle o' x h, hx h]
theorem rotorLookup2_ext (o o' : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (hx : ∀ h : ¬ R.Material x, o ⟨x, h⟩ = o' ⟨x, h⟩) : R.rotorLookup2 o x = R.rotorLookup2 o' x := by
  by_cases h : R.Material x
  · rw [R.rotorLookup2_material o x h, R.rotorLookup2_material o' x h]
  · rw [R.rotorLookup2_oracle o x h, R.rotorLookup2_oracle o' x h, hx h]

/-- A stored (material) cell needs no oracle: the three lookups there are independent of the oracle. -/
theorem rotorLookup_material_ext (o o' : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (h : R.Material x) :
    R.rotorLookup o x = R.rotorLookup o' x ∧ R.rotorLookup1 o x = R.rotorLookup1 o' x ∧
      R.rotorLookup2 o x = R.rotorLookup2 o' x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [R.rotorLookup_material o x h, R.rotorLookup_material o' x h]
  · rw [R.rotorLookup1_material o x h, R.rotorLookup1_material o' x h]
  · rw [R.rotorLookup2_material o x h, R.rotorLookup2_material o' x h]

end StoredArcState

/-! ## The visitedness lookup -/

/-- Visitedness lookup: the stored N on dom(N), the oracle — typed on the cells outside dom(N) — elsewhere. -/
noncomputable def visitedLookup (S : ObservableState) (oracle : {u : Cell // ¬ S.NDom u} → Bool) (u : Cell) :
    Bool :=
  if h : S.NDom u then S.N ⟨u, h⟩ else oracle ⟨u, h⟩

theorem visitedLookup_stored (S : ObservableState) (o : {u : Cell // ¬ S.NDom u} → Bool) (u : Cell)
    (h : S.NDom u) : visitedLookup S o u = S.N ⟨u, h⟩ := by
  simp only [visitedLookup, h, ↓reduceDIte]
theorem visitedLookup_oracle (S : ObservableState) (o : {u : Cell // ¬ S.NDom u} → Bool) (u : Cell)
    (h : ¬ S.NDom u) : visitedLookup S o u = o ⟨u, h⟩ := by
  simp only [visitedLookup, h, ↓reduceDIte]
theorem visitedLookup_ext (S : ObservableState) (o o' : {u : Cell // ¬ S.NDom u} → Bool) (u : Cell)
    (hu : ∀ h : ¬ S.NDom u, o ⟨u, h⟩ = o' ⟨u, h⟩) : visitedLookup S o u = visitedLookup S o' u := by
  by_cases h : S.NDom u
  · rw [visitedLookup_stored S o u h, visitedLookup_stored S o' u h]
  · rw [visitedLookup_oracle S o u h, visitedLookup_oracle S o' u h, hu h]
/-- A cell of dom(N) needs no oracle. -/
theorem visitedLookup_stored_ext (S : ObservableState) (o o' : {u : Cell // ¬ S.NDom u} → Bool) (u : Cell)
    (h : S.NDom u) : visitedLookup S o u = visitedLookup S o' u := by
  rw [visitedLookup_stored S o u h, visitedLookup_stored S o' u h]

/-! ## Oracle correctness premises -/

/-- A rotor oracle is correct when it reports the actual T_i rotor at every cell it is asked. -/
def RotorOracleCorrect (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) : Prop :=
  ∀ c, o c = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols c.val)

/-- A visitedness oracle is correct when it reports the actual visited flag at T_i at every cell it is
asked. -/
def VisOracleCorrect (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (S : ObservableState)
    (o : {u : Cell // ¬ S.NDom u} → Bool) : Prop :=
  ∀ u, o u = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u.val

/-! ## Correctness on actual block-aligned returns -/

namespace RealisesArcs
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

theorem materialRotor_eq (hR : RealisesArcs R σ₀ i) (x : Cell) (hx : R.Material x) :
    R.materialRotor x hx = rotorOf (lapIter i σ₀ x) := by
  unfold StoredArcState.materialRotor
  rw [optionGet_of_eq_some (hR.recoverTile_eq x hx) (R.recoverTile_isSome x hx), rotorOfTile_tiling]

theorem materialRotor1_eq (hR : RealisesArcs R σ₀ i) (x : Cell) (hx : R.Material x) :
    R.materialRotor1 x hx = rotorOf (lapIter (i + 1) σ₀ x) := by
  unfold StoredArcState.materialRotor1
  rw [hR.materialRotor_eq x hx, hR.F0, lapIter_succ', rotorOf_lapSymbols]

theorem materialRotor2_eq (hR : RealisesArcs R σ₀ i) (x : Cell) (hx : R.Material x) :
    R.materialRotor2 x hx = rotorOf (lapIter (i + 2) σ₀ x) := by
  unfold StoredArcState.materialRotor2
  have e2 : lapIter (i + 2) σ₀ = lapSymbols (lapIter (i + 1) σ₀) := lapIter_succ' (i + 1) σ₀
  rw [hR.materialRotor1_eq x hx, hR.F1, e2, rotorOf_lapSymbols]

/-- The exchange sets of laps i, i+1 and i+2 lie in the material: F_i ⊆ cells(Γ_i), F_{i+1} ⊆ cells(Γ_{i+1}),
F_{i+2} ⊆ cells(Γ_{i+2}) ⊆ cells(Γ_{i+1}) ∪ cells(Φ_i). -/
theorem exchanged_subset_material (hR : RealisesArcs R σ₀ i) (x : Cell) :
    (Exchanged (lapIter i σ₀) x → R.Material x) ∧ (Exchanged (lapIter (i + 1) σ₀) x → R.Material x) ∧
      (Exchanged (lapIter (i + 2) σ₀) x → R.Material x) := by
  have hm := hR.material_iff x
  have gamma_of_exchanged : ∀ σ : SymbolField, Exchanged σ x → GammaCell σ x := by
    intro σ he
    rw [gammaCell_iff]
    rcases (exchanged_iff σ x).mp he with ⟨h1, _⟩ | h2 <;> omega
  refine ⟨fun he => hm.mpr (Or.inl (gamma_of_exchanged _ he)),
    fun he => hm.mpr (Or.inr (Or.inr (Or.inl (gamma_of_exchanged _ he)))), fun he => ?_⟩
  have hg : GammaCells σ₀ (i + 1 + 1) x := gamma_of_exchanged _ he
  rcases gammaCells_succ_subset σ₀ (i + 1) x hg with h | h
  · exact hm.mpr (Or.inr (Or.inr (Or.inl h)))
  · exact hm.mpr (Or.inr (Or.inr (Or.inr h)))

/-- **No flip off the material.** A cell outside the material is untouched by laps i, i+1 and i+2. -/
theorem offMaterial_untouchedDuring (hR : RealisesArcs R σ₀ i) (x : Cell) (hx : ¬ R.Material x) :
    UntouchedDuring (lapIter i σ₀) 3 x := by
  have hm := hR.material_iff x
  intro j hj
  rw [← lapIter_add, ← not_gammaCell_iff]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact fun hg => hx (hm.mpr (Or.inl hg))
  · exact fun hg => hx (hm.mpr (Or.inr (Or.inr (Or.inl hg))))
  · intro hg
    have hg' : GammaCells σ₀ (i + 1 + 1) x := hg
    rcases gammaCells_succ_subset σ₀ (i + 1) x hg' with h | h
    · exact hx (hm.mpr (Or.inr (Or.inr (Or.inl h))))
    · exact hx (hm.mpr (Or.inr (Or.inr (Or.inr h))))

/-- The T_i rotor of a cell off the material is its rotor at T_{i+1}, T_{i+2} and T_{i+3}. -/
theorem rotor_offMaterial (hR : RealisesArcs R σ₀ i) (x : Cell) (hx : ¬ R.Material x) :
    rotorOf (lapIter (i + 1) σ₀ x) = rotorOf (lapIter i σ₀ x) ∧
    rotorOf (lapIter (i + 2) σ₀ x) = rotorOf (lapIter i σ₀ x) ∧
    rotorOf (lapIter (i + 3) σ₀ x) = rotorOf (lapIter i σ₀ x) := by
  have hu := hR.offMaterial_untouchedDuring x hx
  refine ⟨?_, ?_, ?_⟩
  · rw [lapIter_add, iter_symbol 1 x (untouchedDuring_mono (by omega) hu)]
  · rw [lapIter_add, iter_symbol 2 x (untouchedDuring_mono (by omega) hu)]
  · rw [lapIter_add, iter_symbol 3 x hu]

/-- **Lookup correctness at T_i.** For a realising block-aligned return and a correct oracle the geometry
lookup is the actual T_i rotor everywhere. -/
theorem rotorLookup_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (x : Cell) :
    R.rotorLookup o x = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols x) := by
  rw [W_returnTime_symbols σ₀ hb i]
  by_cases h : R.Material x
  · rw [R.rotorLookup_material o x h, hR.materialRotor_eq x h]
  · rw [R.rotorLookup_oracle o x h, ho ⟨x, h⟩, W_returnTime_symbols σ₀ hb i]

/-- **Lookup correctness at T_{i+1}**: the recovered next-stage rotor on the material, the T_i oracle off
it (no flip there). -/
theorem rotorLookup1_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (x : Cell) :
    R.rotorLookup1 o x = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols x) := by
  rw [W_returnTime_symbols σ₀ hb (i + 1)]
  by_cases h : R.Material x
  · rw [R.rotorLookup1_material o x h, hR.materialRotor1_eq x h]
  · rw [R.rotorLookup1_oracle o x h, ho ⟨x, h⟩, W_returnTime_symbols σ₀ hb i, (hR.rotor_offMaterial x h).1]

/-- **Lookup correctness at T_{i+2}.** -/
theorem rotorLookup2_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (x : Cell) :
    R.rotorLookup2 o x = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x) := by
  rw [W_returnTime_symbols σ₀ hb (i + 2)]
  by_cases h : R.Material x
  · rw [R.rotorLookup2_material o x h, hR.materialRotor2_eq x h]
  · rw [R.rotorLookup2_oracle o x h, ho ⟨x, h⟩, W_returnTime_symbols σ₀ hb i,
      (hR.rotor_offMaterial x h).2.1]

end RealisesArcs

/-- **Visitedness lookup correctness.** For a realising block-aligned return and a correct oracle the
lookup is the actual visited flag at T_i everywhere. -/
theorem visitedLookup_correct (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (S : ObservableState)
    (hS : Realises S σ₀ i) (o : {u : Cell // ¬ S.NDom u} → Bool) (ho : VisOracleCorrect σ₀ hb i S o)
    (u : Cell) : visitedLookup S o u = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u := by
  by_cases h : S.NDom u
  · rw [visitedLookup_stored S o u h, hS.N_eq u h, W_returnTime_visited σ₀ hb i]
  · rw [visitedLookup_oracle S o u h, ho ⟨u, h⟩]

/-- The same through the erasure of a realising refined record. -/
theorem visitedLookup_correct_arcs (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (hR : RealisesArcs R σ₀ i) (o : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (ho : VisOracleCorrect σ₀ hb i R.erase o) (u : Cell) :
    visitedLookup R.erase o u = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u :=
  visitedLookup_correct σ₀ hb i R.erase hR.erase_realises o ho u

/-- **Extensionality across returns (T_i).** Two actual block-aligned returns realising the same refined
record, with oracles agreeing at a cell off the material, have the same T_i rotor at that cell; on the
material the lookups agree whatever the oracles. (The conclusion is the T_i stage only; the T_{i+1} and
T_{i+2} corollaries are `rotorLookup1_ext_returns` and `rotorLookup2_ext_returns` in `Tracing.lean`.) -/
theorem rotorLookup_ext_returns (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (i i' : Nat) (R : StoredArcState) (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i')
    (o o' : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ho' : RotorOracleCorrect σ₀' hb' i' R o') (x : Cell)
    (hx : ∀ h : ¬ R.Material x, o ⟨x, h⟩ = o' ⟨x, h⟩) :
    rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols x) =
      rotorOf ((W σ₀' (returnTime σ₀' hb'.finiteRotorSupport i')).symbols x) := by
  rw [← hR.rotorLookup_correct hb o ho x, ← hR'.rotorLookup_correct hb' o' ho' x]
  exact R.rotorLookup_ext o o' x hx

end TurmiteLean.Parity
