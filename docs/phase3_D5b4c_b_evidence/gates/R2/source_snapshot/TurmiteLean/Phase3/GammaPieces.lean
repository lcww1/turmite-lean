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

theorem self_owner_power (n : Nat) (J : Interval T F h) :
    ownerOld T F h (currentIntervalPower T F h (selfConfiguration T F h γ) n J) = ownerOld T F h J := by
  induction n with
  | zero => rfl
  | succ n ih => rw [current_interval_power_succ, self_owner_successor, ih]

theorem self_native_owner {J K : Interval T F h}
    (native : CurrentIntervalOrbit T F h (selfConfiguration T F h γ) J K) : ownerOld T F h J = ownerOld T F h K := by
  obtain ⟨m,n,he⟩ := native
  exact (self_owner_power T F h γ m J).symm.trans
    ((congrArg (ownerOld T F h) he).trans (self_owner_power T F h γ n K))

theorem self_non_gamma_power (n : Nat) (J : Interval T F h) (nonGamma : ownerOld T F h J ≠ γ) :
    currentIntervalPower T F h (selfConfiguration T F h γ) n J = currentIntervalPower T F h T n J := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [current_interval_power_succ, ih]
    have hn : ownerOld T F h (currentIntervalPower T F h T n J) ≠ γ := by
      rw [owner_old_power]
      exact nonGamma
    exact self_non_gamma_rotation_unchanged T F h γ _ hn

theorem self_non_gamma_native_iff (J K : Interval T F h)
    (nonJ : ownerOld T F h J ≠ γ) (nonK : ownerOld T F h K ≠ γ) :
    CurrentIntervalOrbit T F h (selfConfiguration T F h γ) J K ↔ CurrentIntervalOrbit T F h T J K := by
  constructor
  · rintro ⟨m,n,he⟩
    exact ⟨m,n,(self_non_gamma_power T F h γ m J nonJ).symm.trans
      (he.trans (self_non_gamma_power T F h γ n K nonK))⟩
  · rintro ⟨m,n,he⟩
    exact ⟨m,n,(self_non_gamma_power T F h γ m J nonJ).trans
      (he.trans (self_non_gamma_power T F h γ n K nonK).symm)⟩

/-- Native iterates of the actual restricted bijection, independent of connectivity. -/
noncomputable def gammaPiecePower : Nat → GammaInterval T F h γ → GammaInterval T F h γ
  | 0,J => J
  | n+1,J => (gammaRestriction T F h γ).toFun (gammaPiecePower n J)

theorem gamma_piece_power_val (n : Nat) (J : GammaInterval T F h γ) :
    (gammaPiecePower T F h γ n J).val = currentIntervalPower T F h (selfConfiguration T F h γ) n J.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change currentSuccessor T F h (selfConfiguration T F h γ) (gammaPiecePower T F h γ n J).val =
      currentSuccessor T F h (selfConfiguration T F h γ) (currentIntervalPower T F h (selfConfiguration T F h γ) n J.val)
    rw [ih]

def GammaPieceOrbit (J K : GammaInterval T F h γ) : Prop :=
  ∃ m n, gammaPiecePower T F h γ m J = gammaPiecePower T F h γ n K

theorem gamma_piece_native_iff (J K : GammaInterval T F h γ) :
    GammaPieceOrbit T F h γ J K ↔ CurrentIntervalOrbit T F h (selfConfiguration T F h γ) J.val K.val := by
  constructor
  · rintro ⟨m,n,he⟩
    exact ⟨m,n,(gamma_piece_power_val T F h γ m J).symm.trans
      ((congrArg Subtype.val he).trans (gamma_piece_power_val T F h γ n K))⟩
  · rintro ⟨m,n,he⟩
    refine ⟨m,n,Subtype.ext ?_⟩
    rw [gamma_piece_power_val, gamma_piece_power_val, he]

theorem gamma_piece_orbit_refl (J : GammaInterval T F h γ) : GammaPieceOrbit T F h γ J J := ⟨0,0,rfl⟩

theorem gamma_piece_orbit_symm {J K : GammaInterval T F h γ} :
    GammaPieceOrbit T F h γ J K → GammaPieceOrbit T F h γ K J := by
  rintro ⟨m,n,he⟩
  exact ⟨n,m,he.symm⟩

theorem gamma_piece_orbit_trans {J K L : GammaInterval T F h γ}
    (hj : GammaPieceOrbit T F h γ J K) (hk : GammaPieceOrbit T F h γ K L) : GammaPieceOrbit T F h γ J L :=
  (gamma_piece_native_iff T F h γ J L).mpr (current_interval_orbit_trans T F h (selfConfiguration T F h γ)
    ((gamma_piece_native_iff T F h γ J K).mp hj) ((gamma_piece_native_iff T F h γ K L).mp hk))

def gammaPieceSetoid : Setoid (GammaInterval T F h γ) where
  r := GammaPieceOrbit T F h γ
  iseqv := ⟨gamma_piece_orbit_refl T F h γ, gamma_piece_orbit_symm T F h γ, gamma_piece_orbit_trans T F h γ⟩

def GammaPiece := Quotient (gammaPieceSetoid T F h γ)
def pieceOf (J : GammaInterval T F h γ) : GammaPiece T F h γ := Quotient.mk _ J

theorem gamma_piece_class_eq_iff (J K : GammaInterval T F h γ) :
    pieceOf T F h γ J = pieceOf T F h γ K ↔ GammaPieceOrbit T F h γ J K :=
  ⟨Quotient.exact, fun he => Quotient.sound (s := gammaPieceSetoid T F h γ) he⟩

theorem marked_old_representative (K : MarkedOldOrbit T F h) : ∃ J : Interval T F h, ownerOld T F h J = K := by
  induction K using Quotient.inductionOn with
  | h J => exact ⟨J,rfl⟩

theorem gamma_piece_nonempty : ∃ _P : GammaPiece T F h γ, True := by
  obtain ⟨J,hJ⟩ := marked_old_representative T F h γ
  exact ⟨pieceOf T F h γ ⟨J,hJ⟩, trivial⟩

/-- Choice here selects a unique preimage value, not an orientation or an orbit representative. -/
noncomputable def canonicalBijection {A : Type u} {B : Type v} (f : A → B)
    (injective : ∀ {a b}, f a = f b → a = b) (surjective : ∀ b, ∃ a, f a = b) : Bijection A B where
  toFun := f
  invFun b := Classical.choose (surjective b)
  left_inv a := injective (Classical.choose_spec (surjective (f a)))
  right_inv b := Classical.choose_spec (surjective b)

abbrev GammaFullOrbit := {O : CurrentIntervalOrbitClass T F h (selfConfiguration T F h γ) //
  ∃ J : GammaInterval T F h γ, currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J.val = O}

noncomputable def gammaPieceToFull : GammaPiece T F h γ → GammaFullOrbit T F h γ :=
  Quotient.lift (fun J => ⟨currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J.val, J, rfl⟩)
    (fun J K hr => Subtype.ext ((currentIntervalOrbitClass_eq_iff T F h (selfConfiguration T F h γ) _ _).mpr
      ((gamma_piece_native_iff T F h γ J K).mp hr)))

theorem gamma_piece_full_injective {P Q : GammaPiece T F h γ}
    (equal : gammaPieceToFull T F h γ P = gammaPieceToFull T F h γ Q) : P = Q := by
  induction P using Quotient.inductionOn with
  | h J =>
    induction Q using Quotient.inductionOn with
    | h K =>
      have he := congrArg Subtype.val equal
      exact Quotient.sound (s := gammaPieceSetoid T F h γ) ((gamma_piece_native_iff T F h γ J K).mpr
        ((currentIntervalOrbitClass_eq_iff T F h (selfConfiguration T F h γ) _ _).mp he))

theorem gamma_piece_full_surjective (O : GammaFullOrbit T F h γ) :
    ∃ P, gammaPieceToFull T F h γ P = O := by
  obtain ⟨J,hJ⟩ := O.property
  exact ⟨pieceOf T F h γ J,Subtype.ext hJ⟩

noncomputable def gammaPieceFullOrbitBijection : Bijection (GammaPiece T F h γ) (GammaFullOrbit T F h γ) :=
  canonicalBijection (gammaPieceToFull T F h γ) (gamma_piece_full_injective T F h γ) (gamma_piece_full_surjective T F h γ)

theorem gamma_full_no_mixing (O : GammaFullOrbit T F h γ) (J : Interval T F h)
    (member : currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J = O.val) : ownerOld T F h J = γ := by
  obtain ⟨K,hK⟩ := O.property
  exact (self_native_owner T F h γ
    ((currentIntervalOrbitClass_eq_iff T F h (selfConfiguration T F h γ) J K.val).mp (member.trans hK.symm))).trans K.property

noncomputable def selfIntervalClassify (J : Interval T F h) : Sum (GammaPiece T F h γ) (Companion T F h γ) := by
  classical
  exact if hj : ownerOld T F h J = γ then Sum.inl (pieceOf T F h γ ⟨J,hj⟩) else Sum.inr ⟨ownerOld T F h J,hj⟩

theorem self_interval_classify_respects {J K : Interval T F h}
    (native : CurrentIntervalOrbit T F h (selfConfiguration T F h γ) J K) :
    selfIntervalClassify T F h γ J = selfIntervalClassify T F h γ K := by
  classical
  have owner := self_native_owner T F h γ native
  by_cases hj : ownerOld T F h J = γ
  · have hk := owner.symm.trans hj
    simp only [selfIntervalClassify, hj, hk, ↓reduceDIte]
    exact congrArg Sum.inl (Quotient.sound (s := gammaPieceSetoid T F h γ)
      ((gamma_piece_native_iff T F h γ _ _).mpr native))
  · have hk : ownerOld T F h K ≠ γ := fun he => hj (owner.trans he)
    simp only [selfIntervalClassify, hj, hk, ↓reduceDIte]
    exact congrArg Sum.inr (Subtype.ext owner)

noncomputable def selfOrbitClassify : CurrentIntervalOrbitClass T F h (selfConfiguration T F h γ) →
    Sum (GammaPiece T F h γ) (Companion T F h γ) :=
  Quotient.lift (selfIntervalClassify T F h γ) (fun _ _ hn => self_interval_classify_respects T F h γ hn)

theorem self_classify_gamma (J : GammaInterval T F h γ) :
    selfOrbitClassify T F h γ (currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J.val) =
      Sum.inl (pieceOf T F h γ J) := by
  classical
  change selfIntervalClassify T F h γ J.val = _
  simp only [selfIntervalClassify, J.property, ↓reduceDIte]

theorem self_classify_companion_interval (J : Interval T F h) (nonGamma : ownerOld T F h J ≠ γ) :
    selfOrbitClassify T F h γ (currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J) =
      Sum.inr (⟨ownerOld T F h J,nonGamma⟩ : Companion T F h γ) := by
  classical
  change selfIntervalClassify T F h γ J = _
  simp only [selfIntervalClassify, nonGamma, ↓reduceDIte]

theorem self_classify_injective {O P : CurrentIntervalOrbitClass T F h (selfConfiguration T F h γ)}
    (equal : selfOrbitClassify T F h γ O = selfOrbitClassify T F h γ P) : O = P := by
  classical
  induction O using Quotient.inductionOn with
  | h J =>
    induction P using Quotient.inductionOn with
    | h K =>
      change selfIntervalClassify T F h γ J = selfIntervalClassify T F h γ K at equal
      by_cases hj : ownerOld T F h J = γ <;> by_cases hk : ownerOld T F h K = γ
      · simp only [selfIntervalClassify, hj, hk, ↓reduceDIte] at equal
        exact Quotient.sound (s := currentIntervalOrbitSetoid T F h (selfConfiguration T F h γ))
          ((gamma_piece_native_iff T F h γ _ _).mp (Quotient.exact (Sum.inl.inj equal)))
      · simp only [selfIntervalClassify, hj, hk, ↓reduceDIte] at equal
        cases equal
      · simp only [selfIntervalClassify, hj, hk, ↓reduceDIte] at equal
        cases equal
      · simp only [selfIntervalClassify, hj, hk, ↓reduceDIte] at equal
        have ho := congrArg Subtype.val (Sum.inr.inj equal)
        exact Quotient.sound (s := currentIntervalOrbitSetoid T F h (selfConfiguration T F h γ))
          ((self_non_gamma_native_iff T F h γ J K hj hk).mpr ((currentIntervalOrbitClass_eq_iff T F h T J K).mp ho))

theorem self_classify_surjective (S : Sum (GammaPiece T F h γ) (Companion T F h γ)) :
    ∃ O, selfOrbitClassify T F h γ O = S := by
  classical
  rcases S with P | K
  · induction P using Quotient.inductionOn with
    | h J => exact ⟨currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J.val, self_classify_gamma T F h γ J⟩
  · obtain ⟨J,hJ⟩ := marked_old_representative T F h K.val
    have hj : ownerOld T F h J ≠ γ := fun he => K.property (hJ.symm.trans he)
    refine ⟨currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J,?_⟩
    exact (self_classify_companion_interval T F h γ J hj).trans (congrArg Sum.inr (Subtype.ext hJ))

noncomputable def selfNativeDecomposition :
    Bijection (CurrentIntervalOrbitClass T F h (selfConfiguration T F h γ)) (Sum (GammaPiece T F h γ) (Companion T F h γ)) :=
  canonicalBijection (selfOrbitClassify T F h γ) (self_classify_injective T F h γ) (self_classify_surjective T F h γ)

noncomputable def gammaPieceInSelf (P : GammaPiece T F h γ) : CurrentIntervalOrbitClass T F h (selfConfiguration T F h γ) :=
  (gammaPieceToFull T F h γ P).val

noncomputable def companionInSelf (K : Companion T F h γ) : CurrentIntervalOrbitClass T F h (selfConfiguration T F h γ) :=
  (selfNativeDecomposition T F h γ).invFun (Sum.inr K)

theorem self_classify_piece (P : GammaPiece T F h γ) :
    selfOrbitClassify T F h γ (gammaPieceInSelf T F h γ P) = Sum.inl P := by
  induction P using Quotient.inductionOn with
  | h J => exact self_classify_gamma T F h γ J

theorem self_classify_companion (K : Companion T F h γ) :
    selfOrbitClassify T F h γ (companionInSelf T F h γ K) = Sum.inr K :=
  (selfNativeDecomposition T F h γ).right_inv _

theorem self_piece_injective {P Q : GammaPiece T F h γ}
    (equal : gammaPieceInSelf T F h γ P = gammaPieceInSelf T F h γ Q) : P = Q := by
  have he := congrArg (selfOrbitClassify T F h γ) equal
  rw [self_classify_piece, self_classify_piece] at he
  exact Sum.inl.inj he

theorem self_companion_injective {K L : Companion T F h γ}
    (equal : companionInSelf T F h γ K = companionInSelf T F h γ L) : K = L := by
  have he := congrArg (selfOrbitClassify T F h γ) equal
  rw [self_classify_companion, self_classify_companion] at he
  exact Sum.inr.inj he

theorem self_piece_companion_distinct (P : GammaPiece T F h γ) (K : Companion T F h γ) :
    gammaPieceInSelf T F h γ P ≠ companionInSelf T F h γ K := by
  intro equal
  have he := congrArg (selfOrbitClassify T F h γ) equal
  rw [self_classify_piece, self_classify_companion] at he
  cases he

theorem self_companion_class (J : Interval T F h) (nonGamma : ownerOld T F h J ≠ γ) :
    currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J =
      companionInSelf T F h γ ⟨ownerOld T F h J,nonGamma⟩ := by
  apply self_classify_injective T F h γ
  rw [self_classify_companion_interval, self_classify_companion]

theorem self_order_perm (A : SiteSelection F) (complete : ∀ x, x ∈ A.sites ↔ SelfPredicate T F h γ x) :
    A.sites.Perm (selfSelection T F h γ).sites :=
  (List.perm_ext_iff_of_nodup A.nodup (selfSelection T F h γ).nodup).mpr
    (fun x => (complete x).trans (self_selection_mem T F h γ x).symm)

theorem self_permutation_order_independent (A : SiteSelection F)
    (complete : ∀ x, x ∈ A.sites ↔ SelfPredicate T F h γ x) :
    currentSegmentPermutation T F h (selectedConfiguration T A) = currentSegmentPermutation T F h (selfConfiguration T F h γ) :=
  selected_bijection_order_independent T F h T A (selfSelection T F h γ) (self_order_perm T F h γ A complete)

theorem current_equal_permutation_power {U V : Configuration}
    (equal : currentSegmentPermutation T F h U = currentSegmentPermutation T F h V) (n : Nat) (J : Interval T F h) :
    currentIntervalPower T F h U n J = currentIntervalPower T F h V n J := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [current_interval_power_succ, current_interval_power_succ, ih]
    exact congrFun (congrArg Bijection.toFun equal) _

theorem self_order_native_iff (A : SiteSelection F)
    (complete : ∀ x, x ∈ A.sites ↔ SelfPredicate T F h γ x) (J K : Interval T F h) :
    CurrentIntervalOrbit T F h (selectedConfiguration T A) J K ↔ CurrentIntervalOrbit T F h (selfConfiguration T F h γ) J K := by
  have hp := current_equal_permutation_power T F h (self_permutation_order_independent T F h γ A complete)
  constructor
  · rintro ⟨m,n,he⟩
    exact ⟨m,n,(hp m J).symm.trans (he.trans (hp n K))⟩
  · rintro ⟨m,n,he⟩
    exact ⟨m,n,(hp m J).trans (he.trans (hp n K).symm)⟩

theorem gamma_piece_order_partition (A : SiteSelection F)
    (complete : ∀ x, x ∈ A.sites ↔ SelfPredicate T F h γ x) (J K : GammaInterval T F h γ) :
    pieceOf T F h γ J = pieceOf T F h γ K ↔ CurrentIntervalOrbit T F h (selectedConfiguration T A) J.val K.val :=
  (gamma_piece_class_eq_iff T F h γ J K).trans ((gamma_piece_native_iff T F h γ J K).trans
    (self_order_native_iff T F h γ A complete J.val K.val).symm)

theorem gamma_piece_finite : FinitePorts (GammaPiece T F h γ) :=
  ComponentCardinality.finite_image (ComponentCardinality.finite_subtype
    (finite_of_cardinality (segment_edge_cardinality T F h)) (fun J => ownerOld T F h J = γ))
    (pieceOf T F h γ) (by intro P; induction P using Quotient.inductionOn with | h J => exact ⟨J,rfl⟩)

theorem companion_finite : FinitePorts (Companion T F h γ) :=
  ComponentCardinality.finite_subtype (current_native_orbits_finite T F h T) (fun K => K ≠ γ)

theorem self_selection_nil (none : ∀ x, ¬ SelfPredicate T F h γ x) : (selfSelection T F h γ).sites = [] := by
  cases he : (selfSelection T F h γ).sites with
  | nil => rfl
  | cons x xs =>
    exact False.elim (none x ((self_selection_mem T F h γ x).mp (by rw [he]; simp)))

theorem self_configuration_empty (none : ∀ x, ¬ SelfPredicate T F h γ x) : selfConfiguration T F h γ = T := by
  change toggleSites T (selfSelection T F h γ).sites = T
  rw [self_selection_nil T F h γ none]
  rfl

theorem gamma_no_self_one_piece (none : ∀ x, ¬ SelfPredicate T F h γ x) (P Q : GammaPiece T F h γ) : P = Q := by
  induction P using Quotient.inductionOn with
  | h J =>
    induction Q using Quotient.inductionOn with
    | h K =>
      apply Quotient.sound (s := gammaPieceSetoid T F h γ)
      apply (gamma_piece_native_iff T F h γ J K).mpr
      rw [self_configuration_empty T F h γ none]
      exact (currentIntervalOrbitClass_eq_iff T F h T J.val K.val).mp (J.property.trans K.property.symm)

theorem gamma_no_self_cardinality (none : ∀ x, ¬ SelfPredicate T F h γ x) : HasCardinality (GammaPiece T F h γ) 1 := by
  obtain ⟨P,_⟩ := gamma_piece_nonempty T F h γ
  exact ⟨canonicalBijection (fun _ : GammaPiece T F h γ => (0 : Fin 1))
    (fun _ => gamma_no_self_one_piece T F h γ none _ _)
    (fun i => ⟨P,Fin.ext (by have := i.isLt; omega)⟩)⟩

end TurmiteLean.Phase3
