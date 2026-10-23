import TurmiteLean.Parity.Node7Contexts

/-!
# Node (7): the known parity branches of σ_{i+3} mod 2 on the captured Γ_{i+3}

`knownParity3 R path2 r x` is a partial parity on the cells of the captured replay, from finite captured
data and the existing state-only recovery `parityAt R x = recoverParity2 R.erase x` (σ_{i+2} mod 2 on K2):

* a doubly passed cell of the replay (`passCount3 r x = 2`): `some 0` — the parity is zero by H1 at lap i+3;
* a singly passed cell on the reconstructed Γ_{i+2} (`0 < passCountOf path2 x`): the recovered σ_{i+2} parity
  updated by the Γ_{i+2} pass count modulo two, `p + parity (increment (passCountOf path2 x))` — (T2) at lap
  i+2, exact, the time of the recovered parity being T_{i+2} and of the result T_{i+3};
* a singly passed cell off Γ_{i+2} but in the record's K2 domain: the recovered σ_{i+2} parity unchanged —
  lap i+2 does not touch the cell;
* a singly passed cell off Γ_{i+2} and off K2: `none` — the node-(7) decision contexts supply it;
* a cell the replay does not pass: `none` — the claimed domain is Γ_{i+3} only, no full-field recovery.

Missing recovery (`parityAt R x = none`) propagates as `none`; nothing substitutes zero. At an actual return
(the record realised, block-aligned start, presentation, correct rotor oracle, node-(5) execution complete):
every `some` value is the actual σ_{i+3} parity (`knownParity3_correct`), every `some` lies on Γ_{i+3}
(`knownParity3_domain`), and the partition is exhaustive (`knownParity3_or_context`): every cell of Γ_{i+3}
either receives a known parity or carries a generated context — no doubly passed cell carries a context
(`knownParity3_none_of_context`: a generated context's cell has no known parity; `knownParity3_or_context`: every
cell of Γ_{i+3} has a known parity or a generated context). The inclusion cells(Γ_{i+2}) ⊆ K2 is DERIVED (`gamma2_subset_k2`), not
assumed, so the Γ_{i+2} branch's recovered parity is always available there.

Time stamps: `parityAt` is σ_{i+2} mod 2 (T_{i+2}); the known parity is σ_{i+3} mod 2 (T_{i+3}); H1 is used at
lap i+3 (`stageH1 σ₀ hb (i + 3)`) for the doubly passed case and at laps i, i+1 inside `recoverParity2_correct`
for the recovered parity — both supplied by `BlockAligned`.
-/

namespace TurmiteLean.Parity
open Classical

/-- The known parity branches. -/
noncomputable def knownParity3 (R : StoredArcState) (path2 : List LatticeHalfEdge) (r : ReplayResult) (x : Cell) :
    Option Parity :=
  if passCount3 r x = 2 then some 0
  else if passCount3 r x = 1 then
    if 0 < passCountOf path2 x then (parityAt R x).map (fun p => p + parity (increment (passCountOf path2 x)))
    else if R.erase.K2Dom x then parityAt R x
    else none
  else none

section Operational
variable (R : StoredArcState) (path2 : List LatticeHalfEdge) (r : ReplayResult)

theorem knownParity3_two (x : Cell) (h : passCount3 r x = 2) : knownParity3 R path2 r x = some 0 := by
  simp only [knownParity3, h, ↓reduceIte]

theorem knownParity3_one_gamma2 (x : Cell) (h1 : passCount3 r x = 1) (h2 : 0 < passCountOf path2 x) :
    knownParity3 R path2 r x = (parityAt R x).map (fun p => p + parity (increment (passCountOf path2 x))) := by
  have hne : (passCount3 r x = 2) = False := eq_false (by omega)
  have h1' : (passCount3 r x = 1) = True := eq_true h1
  have h2' : (0 < passCountOf path2 x) = True := eq_true h2
  simp only [knownParity3, hne, h1', h2', ↓reduceIte]

theorem knownParity3_one_k2 (x : Cell) (h1 : passCount3 r x = 1) (h2 : ¬ 0 < passCountOf path2 x)
    (h3 : R.erase.K2Dom x) : knownParity3 R path2 r x = parityAt R x := by
  have hne : (passCount3 r x = 2) = False := eq_false (by omega)
  have h1' : (passCount3 r x = 1) = True := eq_true h1
  have h2' : (0 < passCountOf path2 x) = False := eq_false h2
  have h3' : (R.erase.K2Dom x) = True := eq_true h3
  simp only [knownParity3, hne, h1', h2', h3', ↓reduceIte]

/-- The remaining singly passed cells: off Γ_{i+2} and off K2 — the decision cells. -/
theorem knownParity3_one_free (x : Cell) (h1 : passCount3 r x = 1) (h2 : ¬ 0 < passCountOf path2 x)
    (h3 : ¬ R.erase.K2Dom x) : knownParity3 R path2 r x = none := by
  have hne : (passCount3 r x = 2) = False := eq_false (by omega)
  have h1' : (passCount3 r x = 1) = True := eq_true h1
  have h2' : (0 < passCountOf path2 x) = False := eq_false h2
  have h3' : (R.erase.K2Dom x) = False := eq_false h3
  simp only [knownParity3, hne, h1', h2', h3', ↓reduceIte]

/-- Off the captured curve nothing is claimed. -/
theorem knownParity3_off (x : Cell) (h1 : passCount3 r x ≠ 1) (h2 : passCount3 r x ≠ 2) :
    knownParity3 R path2 r x = none := by
  have h1' : (passCount3 r x = 1) = False := eq_false h1
  have h2' : (passCount3 r x = 2) = False := eq_false h2
  simp only [knownParity3, h1', h2', ↓reduceIte]

/-- A value is claimed only at a cell passed once or twice by the replay. -/
theorem knownParity3_some_count (x : Cell) (p : Parity) (h : knownParity3 R path2 r x = some p) :
    passCount3 r x = 1 ∨ passCount3 r x = 2 := by
  by_cases h1 : passCount3 r x = 1
  · exact Or.inl h1
  · by_cases h2 : passCount3 r x = 2
    · exact Or.inr h2
    · rw [knownParity3_off R path2 r x h1 h2] at h
      cases h

/-- A generated context's cell has no known parity, and conversely a cell passed once with no known parity
is a decision cell of the replay (when the recovered parity is available where it is read). -/
theorem knownParity3_none_of_context (ctx : DecisionContext) (h : ctx ∈ node7Contexts R path2 r) :
    knownParity3 R path2 r ctx.cell = none := by
  obtain ⟨h1, h2, h3⟩ := node7Contexts_cell R path2 r ctx h
  exact knownParity3_one_free R path2 r ctx.cell h1 (by omega) h3

end Operational

/-! ## At an actual return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **cells(Γ_{i+2}) ⊆ K2, derived**: a cell of Γ_{i+2} carries a Γ_{i+1} or fossil arc, hence lies in K2. -/
theorem gamma2_subset_k2 (hR : RealisesArcs R σ₀ i) (x : Cell) (hx : GammaCell (lapIter (i + 2) σ₀) x) :
    R.erase.K2Dom x :=
  old_k2 R x (gamma2_cell_old hR x hx)

/-- The parity of σ_{i+3} at a cell of Γ_{i+2}: the σ_{i+2} parity plus the parity of the lap-(i+2) increment. -/
theorem parity3_on_gamma2 (σ₀ : SymbolField) (i : Nat) (x : Cell) :
    parity (lapIter (i + 3) σ₀ x) =
      parity (lapIter (i + 2) σ₀ x) + parity (increment (visitCount (lapIter (i + 2) σ₀) x)) := by
  have e3 : lapIter (i + 3) σ₀ = lapSymbols (lapIter (i + 2) σ₀) := lapIter_succ' (i + 2) σ₀
  rw [e3]
  unfold lapSymbols
  rw [parity_add]

/-- The symbol of a cell untouched by lap i+2 is unchanged at T_{i+3}. -/
theorem symbol3_untouched (σ₀ : SymbolField) (i : Nat) (x : Cell) (h : visitCount (lapIter (i + 2) σ₀) x = 0) :
    lapIter (i + 3) σ₀ x = lapIter (i + 2) σ₀ x := by
  have e3 : lapIter (i + 3) σ₀ = lapSymbols (lapIter (i + 2) σ₀) := lapIter_succ' (i + 2) σ₀
  rw [e3]
  exact untouched_symbol h

/-- **Every known parity is the actual σ_{i+3} parity.** -/
theorem knownParity3_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (x : Cell) (p : Parity)
    (h : knownParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x = some p) :
    p = parity (lapIter (i + 3) σ₀ x) := by
  have hc3 := passCount3_eq hR hb hD o ho b hall x
  have hc2 := passCount_eq hR hb hD x
  rcases knownParity3_some_count _ _ _ x p h with h1 | h2
  · by_cases hg : 0 < passCountOf (reconstructGamma R D).path x
    · rw [knownParity3_one_gamma2 _ _ _ x h1 hg] at h
      have hx2 : GammaCell (lapIter (i + 2) σ₀) x := (gammaCell_iff _ x).mpr (by rw [← hc2]; exact hg)
      rw [parity_gamma hR hb hD x hx2, Option.map_some] at h
      rw [← Option.some.inj h, parity3_on_gamma2 σ₀ i x, hc2]
    · by_cases hk : R.erase.K2Dom x
      · rw [knownParity3_one_k2 _ _ _ x h1 hg hk] at h
        have hrec : parityAt R x = some (parity (lapIter (i + 2) σ₀ x)) :=
          recoverParity2_correct σ₀ hb i R.erase hR.erase_realises x hk
        rw [hrec] at h
        rw [← Option.some.inj h, symbol3_untouched σ₀ i x (by rw [← hc2]; omega)]
      · rw [knownParity3_one_free _ _ _ x h1 hg hk] at h
        cases h
  · rw [knownParity3_two _ _ _ x h2] at h
    rw [← Option.some.inj h]
    exact (stageH1 σ₀ hb (i + 3) x (by rw [← hc3]; exact h2)).symm

/-- **Every known parity lies on Γ_{i+3}.** -/
theorem knownParity3_domain (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (x : Cell) (p : Parity)
    (h : knownParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x = some p) :
    GammaCell (lapIter (i + 3) σ₀) x := by
  have hc3 := passCount3_eq hR hb hD o ho b hall x
  rw [gammaCell_iff, ← hc3]
  rcases knownParity3_some_count _ _ _ x p h with h1 | h2 <;> omega

/-- **The partition is exhaustive**: every cell of Γ_{i+3} receives a known parity or carries exactly one
generated context (and a context cell has no known parity). -/
theorem knownParity3_or_context (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (x : Cell)
    (hx : GammaCell (lapIter (i + 3) σ₀) x) :
    (∃ p, knownParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x = some p) ∨
    ∃ ctx ∈ node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)),
      ctx.cell = x := by
  have hc3 := passCount3_eq hR hb hD o ho b hall x
  have hc2 := passCount_eq hR hb hD x
  have hpos := (gammaCell_iff _ x).mp hx
  have hle := visitCount_le_two (lapIter (i + 3) σ₀) x
  by_cases h2 : visitCount (lapIter (i + 3) σ₀) x = 2
  · left
    exact ⟨0, knownParity3_two R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x
      (by rw [hc3]; exact h2)⟩
  · have h1 : passCount3 (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x = 1 := by
      rw [hc3]
      omega
    by_cases hg : 0 < passCountOf (reconstructGamma R D).path x
    · left
      have hx2 : GammaCell (lapIter (i + 2) σ₀) x := (gammaCell_iff _ x).mpr (by rw [← hc2]; exact hg)
      rw [knownParity3_one_gamma2 _ _ _ x h1 hg, parity_gamma hR hb hD x hx2, Option.map_some]
      exact ⟨_, rfl⟩
    · by_cases hk : R.erase.K2Dom x
      · left
        rw [knownParity3_one_k2 _ _ _ x h1 hg hk]
        unfold parityAt
        rw [recoverParity2_correct σ₀ hb i R.erase hR.erase_realises x hk]
        exact ⟨_, rfl⟩
      · right
        have hv1 : visitCount (lapIter (i + 3) σ₀) x = 1 := by omega
        obtain ⟨s, hs_on, hs_pair⟩ : ∃ s, OnGamma (lapIter (i + 3) σ₀) ⟨x, s⟩ ∧
            (s = (entryPair (oddColour x)).1 ∨ s = (entryPair (oddColour x)).2) := by
          rcases (visitCount_one_iff _ x).mp hv1 with ⟨hh, _⟩ | ⟨_, hh⟩
          · exact ⟨_, hh, Or.inl rfl⟩
          · exact ⟨_, hh, Or.inr rfl⟩
        have hent : TruchetOrientation.isEntry (⟨x, s⟩ : LatticeHalfEdge) = true := by
          rw [isEntry_eq']
          exact (entry_iff_pair _ s).mpr hs_pair
        have hmem : (⟨x, s⟩ : LatticeHalfEdge) ∈ replayStates (replayGamma3 R D (foldSites R o (siteListOf R D) b)) :=
          (replayStates_mem_actual hR hb hD o ho b hall _).mpr ⟨hent, hs_on⟩
        exact node7Contexts_covers R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
          x ⟨x, s⟩ hmem rfl ⟨h1, by show passCountOf (reconstructGamma R D).path x = 0; omega, hk⟩

end Actual

end TurmiteLean.Parity
