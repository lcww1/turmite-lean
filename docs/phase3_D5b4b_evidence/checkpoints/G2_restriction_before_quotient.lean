import TurmiteLean.Phase3.GammaStar

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing

/-- Forward enumeration is the physical F-list order, not an orbit representative choice. -/
noncomputable def allFCells (F : ExchangedCells) : List F.CellIn :=
  (List.finRange F.size).map F.cellEnumeration.toFun

theorem all_f_cells_nodup (F : ExchangedCells) : (allFCells F).Nodup :=
  List.Pairwise.map _ (fun _ _ hn he => hn (bijection_injective F.cellEnumeration he)) (List.nodup_finRange F.size)

theorem all_f_cells_mem (F : ExchangedCells) (x : F.CellIn) : x ∈ allFCells F :=
  List.mem_map.mpr ⟨F.cellEnumeration.invFun x, List.mem_finRange _, F.cellEnumeration.right_inv x⟩

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (γ : MarkedOldOrbit T F h)

/-- Classification uses old ownership on the fixed full-F interval carrier. -/
noncomputable def selfSelection : SiteSelection F := by
  classical
  exact ⟨(allFCells F).filter (fun x => decide (SelfPredicate T F h γ x)),
    List.Pairwise.filter _ (all_f_cells_nodup F)⟩

theorem self_selection_mem (x : F.CellIn) : x ∈ (selfSelection T F h γ).sites ↔ SelfPredicate T F h γ x := by
  classical
  simp only [selfSelection, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hx => ⟨all_f_cells_mem F x,hx⟩⟩

noncomputable def selfConfiguration : Configuration := selectedConfiguration T (selfSelection T F h γ)

theorem self_factor_owner (x : F.CellIn) (self : SelfPredicate T F h γ x) (J : Interval T F h) :
    ownerOld T F h (intervalEndSwitch T F h x J) = ownerOld T F h J := by
  classical
  by_cases hf : J = siteInterval T F h x false
  · subst J
    rw [site_factor_first]
    exact self.2.trans self.1.symm
  · by_cases hz : J = siteInterval T F h x true
    · subst J
      rw [site_factor_second]
      exact self.1.trans self.2.symm
    · have fixed : intervalEndSwitch T F h x J = J := by
        apply Classical.byContradiction
        intro moved
        exact ((site_factor_support T F h x J).mp moved).elim hf hz
      rw [fixed]

theorem self_factor_non_gamma_fixed (x : F.CellIn) (self : SelfPredicate T F h γ x)
    (J : Interval T F h) (nonGamma : ownerOld T F h J ≠ γ) : intervalEndSwitch T F h x J = J := by
  apply Classical.byContradiction
  intro moved
  rcases (site_factor_support T F h x J).mp moved with hf | hz
  · exact nonGamma (hf ▸ self.1)
  · exact nonGamma (hz ▸ self.2)

theorem self_product_owner (xs : List F.CellIn) (self : ∀ x ∈ xs, SelfPredicate T F h γ x)
    (J : Interval T F h) : ownerOld T F h (endSwitchProduct T F h (xs.map Subtype.val) J) = ownerOld T F h J := by
  induction xs generalizing J with
  | nil => rfl
  | cons x xs ih =>
    change ownerOld T F h (endSwitchAt T F h x.val (endSwitchProduct T F h (xs.map Subtype.val) J)) = _
    rw [end_switch_at_selected_cell, self_factor_owner T F h γ x (self x (by simp))]
    exact ih (fun y hy => self y (by simp [hy])) J

theorem self_product_non_gamma_fixed (xs : List F.CellIn) (self : ∀ x ∈ xs, SelfPredicate T F h γ x)
    (J : Interval T F h) (nonGamma : ownerOld T F h J ≠ γ) : endSwitchProduct T F h (xs.map Subtype.val) J = J := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change endSwitchAt T F h x.val (endSwitchProduct T F h (xs.map Subtype.val) J) = _
    rw [ih (fun y hy => self y (by simp [hy])), end_switch_at_selected_cell]
    exact self_factor_non_gamma_fixed T F h γ x (self x (by simp)) J nonGamma

theorem self_owner_successor (J : Interval T F h) :
    ownerOld T F h (currentSuccessor T F h (selfConfiguration T F h γ) J) = ownerOld T F h J := by
  change ownerOld T F h (currentSuccessor T F h (toggleSites T (selfSelection T F h γ).sites) J) = _
  rw [selected_successor_factorisation, owner_old_successor]
  exact self_product_owner T F h γ _ (fun x hx => (self_selection_mem T F h γ x).mp hx) J

theorem self_owner_predecessor (J : Interval T F h) :
    ownerOld T F h (currentPredecessor T F h (selfConfiguration T F h γ) J) = ownerOld T F h J := by
  have he := self_owner_successor T F h γ (currentPredecessor T F h (selfConfiguration T F h γ) J)
  rw [current_right_inv] at he
  exact he.symm

theorem self_gamma_preserved (J : Interval T F h) :
    ownerOld T F h (currentSuccessor T F h (selfConfiguration T F h γ) J) = γ ↔ ownerOld T F h J = γ := by
  rw [self_owner_successor]

theorem self_gamma_inverse_preserved (J : Interval T F h) :
    ownerOld T F h (currentPredecessor T F h (selfConfiguration T F h γ) J) = γ ↔ ownerOld T F h J = γ := by
  rw [self_owner_predecessor]

theorem self_non_gamma_rotation_unchanged (J : Interval T F h) (nonGamma : ownerOld T F h J ≠ γ) :
    currentSuccessor T F h (selfConfiguration T F h γ) J = currentSuccessor T F h T J := by
  change currentSuccessor T F h (toggleSites T (selfSelection T F h γ).sites) J = _
  rw [selected_successor_factorisation,
    self_product_non_gamma_fixed T F h γ _ (fun x hx => (self_selection_mem T F h γ x).mp hx) J nonGamma]

theorem self_non_gamma_inverse_unchanged (J : Interval T F h) (nonGamma : ownerOld T F h J ≠ γ) :
    currentPredecessor T F h (selfConfiguration T F h γ) J = currentPredecessor T F h T J := by
  have hn : ownerOld T F h (currentPredecessor T F h T J) ≠ γ := by
    rw [owner_old_predecessor]
    exact nonGamma
  have hs := self_non_gamma_rotation_unchanged T F h γ (currentPredecessor T F h T J) hn
  rw [current_right_inv] at hs
  have he := congrArg (currentPredecessor T F h (selfConfiguration T F h γ)) hs
  rw [current_left_inv] at he
  exact he.symm

abbrev GammaInterval := {J : Interval T F h // ownerOld T F h J = γ}
abbrev Companion := {K : MarkedOldOrbit T F h // K ≠ γ}

/-- Both subtype preservation laws precede construction of the restriction. -/
noncomputable def gammaRestriction : Bijection (GammaInterval T F h γ) (GammaInterval T F h γ) where
  toFun J := ⟨currentSuccessor T F h (selfConfiguration T F h γ) J.val,
    (self_owner_successor T F h γ J.val).trans J.property⟩
  invFun J := ⟨currentPredecessor T F h (selfConfiguration T F h γ) J.val,
    (self_owner_predecessor T F h γ J.val).trans J.property⟩
  left_inv J := Subtype.ext (current_left_inv T F h (selfConfiguration T F h γ) J.val)
  right_inv J := Subtype.ext (current_right_inv T F h (selfConfiguration T F h γ) J.val)

theorem gamma_restriction_left_inv (J : GammaInterval T F h γ) :
    (gammaRestriction T F h γ).invFun ((gammaRestriction T F h γ).toFun J) = J :=
  (gammaRestriction T F h γ).left_inv J

theorem gamma_restriction_right_inv (J : GammaInterval T F h γ) :
    (gammaRestriction T F h γ).toFun ((gammaRestriction T F h γ).invFun J) = J :=
  (gammaRestriction T F h γ).right_inv J

end TurmiteLean.Phase3
