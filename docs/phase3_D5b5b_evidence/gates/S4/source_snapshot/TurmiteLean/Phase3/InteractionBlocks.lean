import TurmiteLean.Phase3.RoutingHypergraph
import TurmiteLean.Phase2.SwitchFactorisation

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing

/-- A duplicate-free list of selected physical F-cells; no endpoint-pair deduplication. -/
structure SiteSelection (F : ExchangedCells) where
  sites : List F.CellIn
  nodup : sites.Nodup

abbrev SelectedSite {F : ExchangedCells} (A : SiteSelection F) := {x : F.CellIn // x ∈ A.sites}
abbrev SiteDart {F : ExchangedCells} (A : SiteSelection F) := SelectedSite A × Bool

noncomputable def siteInterval (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : F.CellIn) (b : Bool) : Interval T F h :=
  intervalOfEntry T F h (if b then cellSecondEntry F x else cellFirstEntry F x)

theorem site_intervals_distinct (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : F.CellIn) : siteInterval T F h x false ≠ siteInterval T F h x true :=
  intervals_of_distinct_entries T F h _ _ (cell_entries_distinct F x)

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (U : Configuration) (A : SiteSelection F)

abbrev InteractionVertex := CurrentIntervalOrbitClass T F h U

noncomputable def siteVertexOf (d : SiteDart A) : InteractionVertex T F h U :=
  currentIntervalOrbitClass T F h U (siteInterval T F h d.1.val d.2)

def siteEdgeOf (d : SiteDart A) : SelectedSite A := d.1

def SiteIncidence (O : InteractionVertex T F h U) (x : SelectedSite A) : Prop :=
  ∃ b : Bool, siteVertexOf T F h U A (x,b) = O

theorem site_darts_distinct (x : SelectedSite A) : (x,false) ≠ (x,true) := by
  intro he
  have hb := congrArg Prod.snd he
  cases hb

/-- Selected-site incidence on base native classes, independent of all final routing. -/
def SiteAdjacent (O P : InteractionVertex T F h U) : Prop :=
  ∃ x : SelectedSite A,
    (O = siteVertexOf T F h U A (x,false) ∧ P = siteVertexOf T F h U A (x,true)) ∨
    (O = siteVertexOf T F h U A (x,true) ∧ P = siteVertexOf T F h U A (x,false))

theorem site_adjacent_symm {O P : InteractionVertex T F h U} :
    SiteAdjacent T F h U A O P → SiteAdjacent T F h U A P O := by
  rintro ⟨x,hx⟩
  exact ⟨x,hx.elim (fun hx => Or.inr ⟨hx.2,hx.1⟩) (fun hx => Or.inl ⟨hx.2,hx.1⟩)⟩

inductive SiteConnected : InteractionVertex T F h U → InteractionVertex T F h U → Prop where
  | refl (O) : SiteConnected O O
  | step {O P Q} : SiteConnected O P → SiteAdjacent T F h U A P Q → SiteConnected O Q

theorem site_connected_refl (O : InteractionVertex T F h U) : SiteConnected T F h U A O O := .refl O

theorem site_connected_trans {O P Q : InteractionVertex T F h U} :
    SiteConnected T F h U A O P → SiteConnected T F h U A P Q → SiteConnected T F h U A O Q := by
  intro hop hpq
  induction hpq with
  | refl => exact hop
  | step _ hadj ih => exact .step ih hadj

theorem site_connected_symm {O P : InteractionVertex T F h U} :
    SiteConnected T F h U A O P → SiteConnected T F h U A P O := by
  intro hop
  induction hop with
  | refl => exact .refl _
  | step _ hadj ih =>
    exact site_connected_trans T F h U A
      (.step (.refl _) (site_adjacent_symm T F h U A hadj)) ih

def interactionSetoid : Setoid (InteractionVertex T F h U) where
  r := SiteConnected T F h U A
  iseqv := ⟨site_connected_refl T F h U A, site_connected_symm T F h U A, site_connected_trans T F h U A⟩

def InteractionComponent := Quotient (interactionSetoid T F h U A)
def interactionComponent (O : InteractionVertex T F h U) : InteractionComponent T F h U A := Quotient.mk _ O

noncomputable def blockOf (J : Interval T F h) : InteractionComponent T F h U A :=
  interactionComponent T F h U A (currentIntervalOrbitClass T F h U J)

theorem interaction_component_eq_iff (O P : InteractionVertex T F h U) :
    interactionComponent T F h U A O = interactionComponent T F h U A P ↔ SiteConnected T F h U A O P :=
  ⟨Quotient.exact, fun hc => Quotient.sound (s := interactionSetoid T F h U A) hc⟩

theorem block_eq_iff (J K : Interval T F h) : blockOf T F h U A J = blockOf T F h U A K ↔
    SiteConnected T F h U A (currentIntervalOrbitClass T F h U J) (currentIntervalOrbitClass T F h U K) :=
  interaction_component_eq_iff T F h U A _ _

theorem interaction_block_representative (κ : InteractionComponent T F h U A) :
    ∃ J : Interval T F h, blockOf T F h U A J = κ := by
  induction κ using Quotient.inductionOn with
  | h O =>
    induction O using Quotient.inductionOn with
    | h J => exact ⟨J,rfl⟩

theorem site_factor_first (x : F.CellIn) :
    intervalEndSwitch T F h x (siteInterval T F h x false) = siteInterval T F h x true := by
  apply bijection_injective (intervalEntryBijection T F h)
  change intervalEnd T F h (intervalEndSwitch T F h x (intervalOfEntry T F h (cellFirstEntry F x))) =
    intervalEnd T F h (intervalOfEntry T F h (cellSecondEntry F x))
  rw [interval_end_switch_end, show intervalEnd T F h (intervalOfEntry T F h (cellFirstEntry F x)) =
    cellFirstEntry F x from intervalEntry_of_entry T F h _,
    show intervalEnd T F h (intervalOfEntry T F h (cellSecondEntry F x)) =
    cellSecondEntry F x from intervalEntry_of_entry T F h _]
  exact cell_entry_switch_on F x _ rfl

theorem site_factor_second (x : F.CellIn) :
    intervalEndSwitch T F h x (siteInterval T F h x true) = siteInterval T F h x false := by
  rw [← site_factor_first T F h x, interval_end_switch_involutive]

theorem site_factor_support (x : F.CellIn) (J : Interval T F h) :
    intervalEndSwitch T F h x J ≠ J ↔ J = siteInterval T F h x false ∨ J = siteInterval T F h x true := by
  rw [interval_end_switch_support, cell_entry_pair]
  constructor
  · rintro (he | he)
    · left
      exact (intervalOfEntry_entry T F h J).symm.trans (congrArg (intervalOfEntry T F h) he)
    · right
      exact (intervalOfEntry_entry T F h J).symm.trans (congrArg (intervalOfEntry T F h) he)
  · rintro (rfl | rfl)
    · exact Or.inl (intervalEntry_of_entry T F h _)
    · exact Or.inr (intervalEntry_of_entry T F h _)

theorem interaction_base_invariant (J : Interval T F h) :
    blockOf T F h U A (currentSuccessor T F h U J) = blockOf T F h U A J := by
  apply congrArg (interactionComponent T F h U A)
  apply (currentIntervalOrbitClass_eq_iff T F h U _ _).mpr
  exact ⟨0,1,rfl⟩

theorem interaction_base_inverse_invariant (J : Interval T F h) :
    blockOf T F h U A (currentPredecessor T F h U J) = blockOf T F h U A J := by
  have he := interaction_base_invariant T F h U A (currentPredecessor T F h U J)
  rw [current_right_inv] at he
  exact he.symm

theorem interaction_factor_invariant (x : SelectedSite A) (J : Interval T F h) :
    blockOf T F h U A (intervalEndSwitch T F h x.val J) = blockOf T F h U A J := by
  by_cases he : intervalEndSwitch T F h x.val J = J
  · rw [he]
  apply (block_eq_iff T F h U A _ _).mpr
  rcases (site_factor_support T F h x.val J).mp he with rfl | rfl
  · rw [site_factor_first]
    exact .step (.refl _) ⟨x,Or.inr ⟨rfl,rfl⟩⟩
  · rw [site_factor_second]
    exact .step (.refl _) ⟨x,Or.inl ⟨rfl,rfl⟩⟩

theorem interaction_factor_inverse_invariant (x : SelectedSite A) (J : Interval T F h) :
    blockOf T F h U A ((intervalEndSwitchBijection T F h x.val).invFun J) = blockOf T F h U A J := by
  change blockOf T F h U A (intervalEndSwitch T F h x.val J) = _
  exact interaction_factor_invariant T F h U A x J

/-- Actual chronological tile toggles; the interval carrier is never re-extracted. -/
def toggleSites {F : ExchangedCells} : Configuration → List F.CellIn → Configuration
  | V, [] => V
  | V, x :: xs => toggleSites (toggle V x.val) xs

def selectedConfiguration {F : ExchangedCells} (U : Configuration) (A : SiteSelection F) : Configuration :=
  toggleSites U A.sites

theorem end_switch_at_selected_cell (x : F.CellIn) (J : Interval T F h) :
    endSwitchAt T F h x.val J = intervalEndSwitch T F h x J := by
  rcases x with ⟨c,hc⟩
  simp [endSwitchAt, hc]

theorem selected_successor_factorisation (xs : List F.CellIn) (J : Interval T F h) :
    currentSuccessor T F h (toggleSites U xs) J =
      currentSuccessor T F h U (endSwitchProduct T F h (xs.map Subtype.val) J) := by
  induction xs generalizing U J with
  | nil => rfl
  | cons x xs ih =>
    rw [toggleSites, ih, current_switch_right]
    change currentSuccessor T F h U (intervalEndSwitch T F h x (endSwitchProduct T F h _ J)) =
      currentSuccessor T F h U (endSwitchAt T F h x.val (endSwitchProduct T F h _ J))
    rw [end_switch_at_selected_cell]

theorem interaction_product_invariant (xs : List F.CellIn)
    (selected : ∀ x ∈ xs, x ∈ A.sites) (J : Interval T F h) :
    blockOf T F h U A (endSwitchProduct T F h (xs.map Subtype.val) J) = blockOf T F h U A J := by
  induction xs generalizing J with
  | nil => rfl
  | cons x xs ih =>
    change blockOf T F h U A (endSwitchAt T F h x.val (endSwitchProduct T F h _ J)) = _
    rw [end_switch_at_selected_cell]
    rw [interaction_factor_invariant T F h U A ⟨x,selected x (by simp)⟩]
    exact ih (fun y hy => selected y (by simp [hy])) J

theorem interaction_final_invariant (J : Interval T F h) :
    blockOf T F h U A (currentSuccessor T F h (selectedConfiguration U A) J) = blockOf T F h U A J := by
  rw [selectedConfiguration, selected_successor_factorisation, interaction_base_invariant]
  exact interaction_product_invariant T F h U A A.sites (fun _ hx => hx) J

theorem interaction_inverse_invariant (J : Interval T F h) :
    blockOf T F h U A (currentPredecessor T F h (selectedConfiguration U A) J) = blockOf T F h U A J := by
  have he := interaction_final_invariant T F h U A (currentPredecessor T F h (selectedConfiguration U A) J)
  rw [current_right_inv] at he
  exact he.symm

theorem interaction_power_invariant (n : Nat) (J : Interval T F h) :
    blockOf T F h U A (currentIntervalPower T F h (selectedConfiguration U A) n J) = blockOf T F h U A J := by
  induction n with
  | zero => rfl
  | succ n ih => rw [current_interval_power_succ, interaction_final_invariant, ih]

theorem interaction_native_containment {J K : Interval T F h}
    (native : CurrentIntervalOrbit T F h (selectedConfiguration U A) J K) :
    blockOf T F h U A J = blockOf T F h U A K := by
  obtain ⟨m,n,he⟩ := native
  exact (interaction_power_invariant T F h U A m J).symm.trans
    ((congrArg (blockOf T F h U A) he).trans (interaction_power_invariant T F h U A n K))

theorem site_adjacent_perm (B : SiteSelection F) (perm : A.sites.Perm B.sites)
    (O P : InteractionVertex T F h U) : SiteAdjacent T F h U A O P ↔ SiteAdjacent T F h U B O P := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨⟨x.val,perm.mem_iff.mp x.property⟩,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨⟨x.val,perm.mem_iff.mpr x.property⟩,hx⟩

theorem site_connected_of_perm (B : SiteSelection F) (perm : A.sites.Perm B.sites)
    {O P : InteractionVertex T F h U} (hc : SiteConnected T F h U A O P) : SiteConnected T F h U B O P := by
  induction hc with
  | refl => exact .refl _
  | step _ hadj ih => exact .step ih ((site_adjacent_perm T F h U A B perm _ _).mp hadj)

theorem interaction_blocks_order_independent (B : SiteSelection F) (perm : A.sites.Perm B.sites)
    (J K : Interval T F h) :
    blockOf T F h U A J = blockOf T F h U A K ↔ blockOf T F h U B J = blockOf T F h U B K := by
  rw [block_eq_iff, block_eq_iff]
  exact ⟨site_connected_of_perm T F h U A B perm, site_connected_of_perm T F h U B A perm.symm⟩

theorem selected_permutation_order_independent (B : SiteSelection F) (perm : A.sites.Perm B.sites)
    (J : Interval T F h) :
    currentSuccessor T F h (selectedConfiguration U A) J = currentSuccessor T F h (selectedConfiguration U B) J := by
  rw [selectedConfiguration, selectedConfiguration, selected_successor_factorisation, selected_successor_factorisation]
  exact congrArg (currentSuccessor T F h U) (end_product_perm T F h (perm.map Subtype.val) J)

theorem selected_inverse_order_independent (B : SiteSelection F) (perm : A.sites.Perm B.sites)
    (J : Interval T F h) :
    currentPredecessor T F h (selectedConfiguration U A) J = currentPredecessor T F h (selectedConfiguration U B) J := by
  apply bijection_injective (currentSegmentPermutation T F h (selectedConfiguration U A))
  change currentSuccessor T F h (selectedConfiguration U A) _ = currentSuccessor T F h (selectedConfiguration U A) _
  rw [current_right_inv, selected_permutation_order_independent T F h U A B perm, current_right_inv]

theorem selected_bijection_order_independent (B : SiteSelection F) (perm : A.sites.Perm B.sites) :
    currentSegmentPermutation T F h (selectedConfiguration U A) = currentSegmentPermutation T F h (selectedConfiguration U B) :=
  phase2_bijection_ext _ _ (funext (selected_permutation_order_independent T F h U A B perm))
    (funext (selected_inverse_order_independent T F h U A B perm))

noncomputable def nativeToInteraction : CurrentIntervalOrbitClass T F h (selectedConfiguration U A) →
    InteractionComponent T F h U A :=
  Quotient.lift (blockOf T F h U A) (fun _ _ native => interaction_native_containment T F h U A native)

theorem native_to_interaction_class (J : Interval T F h) :
    nativeToInteraction T F h U A (currentIntervalOrbitClass T F h (selectedConfiguration U A) J) =
      blockOf T F h U A J := rfl

theorem native_to_interaction_surjective (κ : InteractionComponent T F h U A) :
    ∃ O : CurrentIntervalOrbitClass T F h (selectedConfiguration U A), nativeToInteraction T F h U A O = κ := by
  obtain ⟨J,hJ⟩ := interaction_block_representative T F h U A κ
  exact ⟨currentIntervalOrbitClass T F h (selectedConfiguration U A) J,hJ⟩

abbrev InteractionFibre (κ : InteractionComponent T F h U A) :=
  {J : Interval T F h // blockOf T F h U A J = κ}

noncomputable def interactionRestriction (κ : InteractionComponent T F h U A) :
    Bijection (InteractionFibre T F h U A κ) (InteractionFibre T F h U A κ) where
  toFun J := ⟨currentSuccessor T F h (selectedConfiguration U A) J.val,
    (interaction_final_invariant T F h U A J.val).trans J.property⟩
  invFun J := ⟨currentPredecessor T F h (selectedConfiguration U A) J.val,
    (interaction_inverse_invariant T F h U A J.val).trans J.property⟩
  left_inv J := Subtype.ext (current_left_inv T F h (selectedConfiguration U A) J.val)
  right_inv J := Subtype.ext (current_right_inv T F h (selectedConfiguration U A) J.val)

theorem interaction_restriction_left_inv (κ : InteractionComponent T F h U A)
    (J : InteractionFibre T F h U A κ) :
    (interactionRestriction T F h U A κ).invFun ((interactionRestriction T F h U A κ).toFun J) = J :=
  (interactionRestriction T F h U A κ).left_inv J

theorem interaction_restriction_right_inv (κ : InteractionComponent T F h U A)
    (J : InteractionFibre T F h U A κ) :
    (interactionRestriction T F h U A κ).toFun ((interactionRestriction T F h U A κ).invFun J) = J :=
  (interactionRestriction T F h U A κ).right_inv J

/-- Native powers of the actual restricted permutation, not an orbit assigned by block. -/
noncomputable def restrictedPower (κ : InteractionComponent T F h U A) :
    Nat → InteractionFibre T F h U A κ → InteractionFibre T F h U A κ
  | 0,J => J
  | n+1,J => (interactionRestriction T F h U A κ).toFun (restrictedPower κ n J)

theorem restricted_power_val (κ : InteractionComponent T F h U A) (n : Nat)
    (J : InteractionFibre T F h U A κ) :
    (restrictedPower T F h U A κ n J).val = currentIntervalPower T F h (selectedConfiguration U A) n J.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change currentSuccessor T F h (selectedConfiguration U A) (restrictedPower T F h U A κ n J).val =
      currentSuccessor T F h (selectedConfiguration U A) (currentIntervalPower T F h (selectedConfiguration U A) n J.val)
    rw [ih]

def RestrictedOrbit (κ : InteractionComponent T F h U A) (J K : InteractionFibre T F h U A κ) : Prop :=
  ∃ m n, restrictedPower T F h U A κ m J = restrictedPower T F h U A κ n K

theorem restricted_orbit_iff_native (κ : InteractionComponent T F h U A)
    (J K : InteractionFibre T F h U A κ) :
    RestrictedOrbit T F h U A κ J K ↔ CurrentIntervalOrbit T F h (selectedConfiguration U A) J.val K.val := by
  constructor
  · rintro ⟨m,n,he⟩
    refine ⟨m,n,?_⟩
    exact (restricted_power_val T F h U A κ m J).symm.trans
      ((congrArg Subtype.val he).trans (restricted_power_val T F h U A κ n K))
  · rintro ⟨m,n,he⟩
    refine ⟨m,n,Subtype.ext ?_⟩
    rw [restricted_power_val, restricted_power_val, he]

def restrictedOrbitSetoid (κ : InteractionComponent T F h U A) : Setoid (InteractionFibre T F h U A κ) where
  r := RestrictedOrbit T F h U A κ
  iseqv := ⟨fun J => (restricted_orbit_iff_native T F h U A κ J J).mpr
      (current_interval_orbit_refl T F h (selectedConfiguration U A) J.val),
    fun ho => (restricted_orbit_iff_native T F h U A κ _ _).mpr
      (current_interval_orbit_symm T F h (selectedConfiguration U A)
        ((restricted_orbit_iff_native T F h U A κ _ _).mp ho)),
    fun ho hp => (restricted_orbit_iff_native T F h U A κ _ _).mpr
      (current_interval_orbit_trans T F h (selectedConfiguration U A)
        ((restricted_orbit_iff_native T F h U A κ _ _).mp ho)
        ((restricted_orbit_iff_native T F h U A κ _ _).mp hp))⟩

def RestrictedOrbitClass (κ : InteractionComponent T F h U A) := Quotient (restrictedOrbitSetoid T F h U A κ)
def restrictedOrbitClass (κ : InteractionComponent T F h U A) (J : InteractionFibre T F h U A κ) :
    RestrictedOrbitClass T F h U A κ := Quotient.mk _ J

def InteractionOrbitSum := Sigma (fun κ : InteractionComponent T F h U A => RestrictedOrbitClass T F h U A κ)

noncomputable def interactionOrbitRepresentative (J : Interval T F h) : InteractionOrbitSum T F h U A :=
  ⟨blockOf T F h U A J, restrictedOrbitClass T F h U A _ ⟨J,rfl⟩⟩

theorem interaction_orbit_rep_at (κ : InteractionComponent T F h U A) (J : Interval T F h)
    (member : blockOf T F h U A J = κ) :
    (⟨κ,restrictedOrbitClass T F h U A κ ⟨J,member⟩⟩ : InteractionOrbitSum T F h U A) =
      interactionOrbitRepresentative T F h U A J := by
  cases member
  rfl

theorem interaction_orbit_rep_well_defined {J K : Interval T F h}
    (native : CurrentIntervalOrbit T F h (selectedConfiguration U A) J K) :
    interactionOrbitRepresentative T F h U A J = interactionOrbitRepresentative T F h U A K := by
  let κ := blockOf T F h U A J
  have hk : blockOf T F h U A K = κ := (interaction_native_containment T F h U A native).symm
  have hr : restrictedOrbitClass T F h U A κ ⟨J,rfl⟩ = restrictedOrbitClass T F h U A κ ⟨K,hk⟩ :=
    Quotient.sound (s := restrictedOrbitSetoid T F h U A κ)
      ((restricted_orbit_iff_native T F h U A κ _ _).mpr native)
  exact (congrArg (fun O : RestrictedOrbitClass T F h U A κ => (⟨κ,O⟩ : InteractionOrbitSum T F h U A)) hr).trans
    (interaction_orbit_rep_at T F h U A κ K hk)

noncomputable def interactionOrbitDecompose : CurrentIntervalOrbitClass T F h (selectedConfiguration U A) →
    InteractionOrbitSum T F h U A :=
  Quotient.lift (interactionOrbitRepresentative T F h U A)
    (fun _ _ native => interaction_orbit_rep_well_defined T F h U A native)

noncomputable def interactionOrbitReassemble : InteractionOrbitSum T F h U A →
    CurrentIntervalOrbitClass T F h (selectedConfiguration U A)
  | ⟨κ,O⟩ => Quotient.lift
      (fun J : InteractionFibre T F h U A κ => currentIntervalOrbitClass T F h (selectedConfiguration U A) J.val)
      (fun J K hr => (currentIntervalOrbitClass_eq_iff T F h (selectedConfiguration U A) J.val K.val).mpr
        ((restricted_orbit_iff_native T F h U A κ J K).mp hr)) O

theorem interaction_decomposition_left_inv (O : CurrentIntervalOrbitClass T F h (selectedConfiguration U A)) :
    interactionOrbitReassemble T F h U A (interactionOrbitDecompose T F h U A O) = O := by
  induction O using Quotient.inductionOn with
  | h J => rfl

theorem interaction_decomposition_right_inv (S : InteractionOrbitSum T F h U A) :
    interactionOrbitDecompose T F h U A (interactionOrbitReassemble T F h U A S) = S := by
  rcases S with ⟨κ,O⟩
  induction O using Quotient.inductionOn with
  | h J =>
    rcases J with ⟨J,hJ⟩
    exact (interaction_orbit_rep_at T F h U A κ J hJ).symm

noncomputable def interactionOrbitDecomposition :
    Bijection (CurrentIntervalOrbitClass T F h (selectedConfiguration U A)) (InteractionOrbitSum T F h U A) where
  toFun := interactionOrbitDecompose T F h U A
  invFun := interactionOrbitReassemble T F h U A
  left_inv := interaction_decomposition_left_inv T F h U A
  right_inv := interaction_decomposition_right_inv T F h U A

theorem interaction_decomposition_representative (J : Interval T F h) :
    (interactionOrbitDecomposition T F h U A).toFun (currentIntervalOrbitClass T F h (selectedConfiguration U A) J) =
      interactionOrbitRepresentative T F h U A J := rfl

theorem invariant_relation_base_power (ρ : Setoid (Interval T F h))
    (base : ∀ J, ρ.r J (currentSuccessor T F h U J)) (n : Nat) (J : Interval T F h) :
    ρ.r J (currentIntervalPower T F h U n J) := by
  induction n with
  | zero => exact ρ.refl J
  | succ n ih => exact ρ.trans ih (base _)

theorem invariant_relation_base_native (ρ : Setoid (Interval T F h))
    (base : ∀ J, ρ.r J (currentSuccessor T F h U J)) {J K : Interval T F h}
    (native : CurrentIntervalOrbit T F h U J K) : ρ.r J K := by
  obtain ⟨m,n,he⟩ := native
  have hj := invariant_relation_base_power T F h U ρ base m J
  have hk := invariant_relation_base_power T F h U ρ base n K
  rw [he] at hj
  exact ρ.trans hj (ρ.symm hk)

/-- Minimality is for blocks fixed by every factor, not automorphism invariance. -/
theorem interaction_connected_least (ρ : Setoid (Interval T F h))
    (base : ∀ J, ρ.r J (currentSuccessor T F h U J))
    (factors : ∀ x : SelectedSite A, ∀ J, ρ.r J (intervalEndSwitch T F h x.val J))
    (J K : Interval T F h)
    (connected : SiteConnected T F h U A (currentIntervalOrbitClass T F h U J) (currentIntervalOrbitClass T F h U K)) :
    ρ.r J K := by
  have respect {L M : Interval T F h} (he : currentIntervalOrbitClass T F h U L = currentIntervalOrbitClass T F h U M) :
      ρ.r L M := invariant_relation_base_native T F h U ρ base ((currentIntervalOrbitClass_eq_iff T F h U L M).mp he)
  have lift : ∀ {O P : InteractionVertex T F h U}, SiteConnected T F h U A O P →
      ∀ L M : Interval T F h, currentIntervalOrbitClass T F h U L = O →
        currentIntervalOrbitClass T F h U M = P → ρ.r L M := by
    intro O P hc
    induction hc with
    | refl =>
      intro L M hL hM
      exact respect (hL.trans hM.symm)
    | step _ hadj ih =>
      intro L M hL hM
      rcases hadj with ⟨x,hx⟩
      rcases hx with ⟨hp,hq⟩ | ⟨hp,hq⟩
      · have hleft := ih L (siteInterval T F h x.val false) hL hp.symm
        have hmiddle := factors x (siteInterval T F h x.val false)
        rw [site_factor_first] at hmiddle
        have hright := respect (hq.symm.trans hM.symm)
        exact ρ.trans hleft (ρ.trans hmiddle hright)
      · have hleft := ih L (siteInterval T F h x.val true) hL hp.symm
        have hmiddle := factors x (siteInterval T F h x.val true)
        rw [site_factor_second] at hmiddle
        have hright := respect (hq.symm.trans hM.symm)
        exact ρ.trans hleft (ρ.trans hmiddle hright)
  exact lift connected J K rfl rfl

theorem interaction_finest_common_invariant (ρ : Setoid (Interval T F h))
    (base : ∀ J, ρ.r J (currentSuccessor T F h U J))
    (factors : ∀ x : SelectedSite A, ∀ J, ρ.r J (intervalEndSwitch T F h x.val J))
    (J K : Interval T F h) (sameBlock : blockOf T F h U A J = blockOf T F h U A K) : ρ.r J K :=
  interaction_connected_least T F h U A ρ base factors J K ((block_eq_iff T F h U A J K).mp sameBlock)

theorem interaction_invariant_partition_iff (ρ : Setoid (Interval T F h)) :
    ((∀ J, ρ.r J (currentSuccessor T F h U J)) ∧
      (∀ x : SelectedSite A, ∀ J, ρ.r J (intervalEndSwitch T F h x.val J))) ↔
    (∀ J K, blockOf T F h U A J = blockOf T F h U A K → ρ.r J K) := by
  constructor
  · rintro ⟨base,factors⟩ J K he
    exact interaction_finest_common_invariant T F h U A ρ base factors J K he
  · intro coarse
    exact ⟨fun J => coarse J _ (interaction_base_invariant T F h U A J).symm,
      fun x J => coarse J _ (interaction_factor_invariant T F h U A x J).symm⟩

theorem invariant_relation_from_endpoint_pairs (ρ : Setoid (Interval T F h))
    (pairs : ∀ x : SelectedSite A, ρ.r (siteInterval T F h x.val false) (siteInterval T F h x.val true))
    (x : SelectedSite A) (J : Interval T F h) : ρ.r J (intervalEndSwitch T F h x.val J) := by
  by_cases he : intervalEndSwitch T F h x.val J = J
  · rw [he]
    exact ρ.refl J
  rcases (site_factor_support T F h x.val J).mp he with rfl | rfl
  · rw [site_factor_first]
    exact pairs x
  · rw [site_factor_second]
    exact ρ.symm (pairs x)

theorem interaction_least_generated_relation (ρ : Setoid (Interval T F h))
    (baseOrbits : ∀ J K, CurrentIntervalOrbit T F h U J K → ρ.r J K)
    (pairs : ∀ x : SelectedSite A, ρ.r (siteInterval T F h x.val false) (siteInterval T F h x.val true))
    (J K : Interval T F h) (sameBlock : blockOf T F h U A J = blockOf T F h U A K) : ρ.r J K :=
  interaction_finest_common_invariant T F h U A ρ
    (fun J => baseOrbits J _ ⟨1,0,rfl⟩)
    (invariant_relation_from_endpoint_pairs T F h A ρ pairs) J K sameBlock

theorem site_connected_empty_iff (empty : A.sites = []) (O P : InteractionVertex T F h U) :
    SiteConnected T F h U A O P ↔ O = P := by
  constructor
  · intro hc
    induction hc with
    | refl => rfl
    | step _ hadj _ =>
      obtain ⟨x,_⟩ := hadj
      have hit := x.property
      simp [empty] at hit
  · intro he
    subst P
    exact .refl _

theorem empty_selection_block_iff_native (empty : A.sites = []) (J K : Interval T F h) :
    blockOf T F h U A J = blockOf T F h U A K ↔ CurrentIntervalOrbit T F h U J K := by
  rw [block_eq_iff, site_connected_empty_iff T F h U A empty, currentIntervalOrbitClass_eq_iff]

end TurmiteLean.Phase3
