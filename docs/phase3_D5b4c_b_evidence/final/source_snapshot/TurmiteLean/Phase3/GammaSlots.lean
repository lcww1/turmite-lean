import TurmiteLean.Phase3.CompanionIncidence

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (γ : MarkedOldOrbit T F h)

theorem gamma_slot_end (x : SingleSite T F h γ) :
    intervalEnd T F h (gammaIncoming T F h γ x).val = gammaVisit T F h γ x :=
  incoming_old_end T F h _

theorem gamma_slot_cell (x : SingleSite T F h γ) :
    (intervalEnd T F h (gammaIncoming T F h γ x).val).val.cell = x.val := by
  rw [gamma_slot_end]
  exact Subtype.ext (gamma_visit_cell T F h γ x)

theorem gammaIncoming_injective {x y : SingleSite T F h γ}
    (equal : gammaIncoming T F h γ x = gammaIncoming T F h γ y) : x = y := by
  apply Subtype.ext
  have he := congrArg (fun I : GammaInterval T F h γ => (intervalEnd T F h I.val).val.cell) equal
  rw [gamma_slot_cell,gamma_slot_cell] at he
  exact he

def CompanionSlotPredicate (K : Companion T F h γ) (I : GammaInterval T F h γ) : Prop :=
  ∃ x : CompanionSite T F h γ K, gammaIncoming T F h γ x.val = I

abbrev CompanionSlot (K : Companion T F h γ) :=
  {I : GammaInterval T F h γ // CompanionSlotPredicate T F h γ K I}

noncomputable def companionSiteToSlot (K : Companion T F h γ) (x : CompanionSite T F h γ K) : CompanionSlot T F h γ K :=
  ⟨gammaIncoming T F h γ x.val,x,rfl⟩

theorem companion_site_slot_injective (K : Companion T F h γ) {x y : CompanionSite T F h γ K}
    (equal : companionSiteToSlot T F h γ K x = companionSiteToSlot T F h γ K y) : x = y :=
  Subtype.ext (gammaIncoming_injective T F h γ (congrArg Subtype.val equal))

theorem companion_site_slot_surjective (K : Companion T F h γ) (I : CompanionSlot T F h γ K) :
    ∃ x, companionSiteToSlot T F h γ K x = I := by
  obtain ⟨x,hx⟩ := I.property
  exact ⟨x,Subtype.ext hx⟩

noncomputable def companionSlotBijection (K : Companion T F h γ) :
    Bijection (CompanionSite T F h γ K) (CompanionSlot T F h γ K) :=
  canonicalBijection (companionSiteToSlot T F h γ K) (companion_site_slot_injective T F h γ K)
    (companion_site_slot_surjective T F h γ K)

theorem companion_slot_left_inv (K : Companion T F h γ) (x : CompanionSite T F h γ K) :
    (companionSlotBijection T F h γ K).invFun ((companionSlotBijection T F h γ K).toFun x) = x :=
  (companionSlotBijection T F h γ K).left_inv x

theorem companion_slot_right_inv (K : Companion T F h γ) (I : CompanionSlot T F h γ K) :
    (companionSlotBijection T F h γ K).toFun ((companionSlotBijection T F h γ K).invFun I) = I :=
  (companionSlotBijection T F h γ K).right_inv I

theorem companion_slot_disjoint (K L : Companion T F h γ) (different : K ≠ L) (I : GammaInterval T F h γ) :
    CompanionSlotPredicate T F h γ K I → ¬ CompanionSlotPredicate T F h γ L I := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  have he := gammaIncoming_injective T F h γ (hx.trans hy.symm)
  exact different (x.property.symm.trans ((congrArg (companionOf T F h γ) he).trans y.property))

theorem gamma_single_slot_iff (I : GammaInterval T F h γ) :
    (∃ x : SingleSite T F h γ, gammaIncoming T F h γ x = I) ↔
      SinglePredicate T F h γ (intervalEnd T F h I.val).val.cell := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [gamma_slot_cell]
    exact x.property
  · intro hs
    let x : SingleSite T F h γ := ⟨(intervalEnd T F h I.val).val.cell,hs⟩
    have he : intervalEnd T F h I.val = gammaVisit T F h γ x :=
      gamma_visit_unique T F h γ x _ rfl ((owner_old_end_visit T F h I.val).trans I.property)
    refine ⟨x,Subtype.ext ?_⟩
    change incomingOld T F h (gammaVisit T F h γ x) = I.val
    exact (congrArg (incomingOld T F h) he).symm.trans (incoming_old_of_end T F h I.val)

/-- The label itself supplies local coverage. There is no global STAR assumption. -/
theorem gamma_end_self_or_single (I : GammaInterval T F h γ) :
    SelfPredicate T F h γ (intervalEnd T F h I.val).val.cell ∨
      SinglePredicate T F h γ (intervalEnd T F h I.val).val.cell := by
  classical
  let x := (intervalEnd T F h I.val).val.cell
  have owns : ownerOldVisit T F h (intervalEnd T F h I.val) = γ :=
    (owner_old_end_visit T F h I.val).trans I.property
  have cover : ownerOld T F h (siteInterval T F h x false) = γ ∨
      ownerOld T F h (siteInterval T F h x true) = γ := by
    rcases (cell_entry_pair F x (intervalEnd T F h I.val)).mp rfl with hf | hz
    · exact Or.inl ((congrArg (ownerOldVisit T F h) hf).symm.trans owns)
    · exact Or.inr ((congrArg (ownerOldVisit T F h) hz).symm.trans owns)
  rcases cover with hf | hz
  · by_cases he : ownerOld T F h (siteInterval T F h x true) = γ
    · exact Or.inl ⟨hf,he⟩
    · exact Or.inr (Or.inl ⟨hf,he⟩)
  · by_cases he : ownerOld T F h (siteInterval T F h x false) = γ
    · exact Or.inl ⟨he,hz⟩
    · exact Or.inr (Or.inr ⟨hz,he⟩)

theorem gamma_off_slots_self (I : GammaInterval T F h γ)
    (off : ¬ ∃ x : SingleSite T F h γ, gammaIncoming T F h γ x = I) :
    SelfPredicate T F h γ (intervalEnd T F h I.val).val.cell :=
  (gamma_end_self_or_single T F h γ I).resolve_right (fun hs => off ((gamma_single_slot_iff T F h γ I).mpr hs))

variable (star : Star T F h γ)

/-- Transport the canonical forward site rotation, retaining the entire occupied carrier. -/
noncomputable def companionSlotCarrierRotation (K : Companion T F h γ) :
    Bijection (CompanionSlot T F h γ K) (CompanionSlot T F h γ K) :=
  (companionSlotBijection T F h γ K).symm.trans
    ((companionSiteRotation T F h γ star K).trans (companionSlotBijection T F h γ K))

noncomputable def companionSlotForward (K : Companion T F h γ) (I : GammaInterval T F h γ) : GammaInterval T F h γ := by
  classical
  exact if hit : CompanionSlotPredicate T F h γ K I
    then ((companionSlotCarrierRotation T F h γ star K).toFun ⟨I,hit⟩).val else I

noncomputable def companionSlotBackward (K : Companion T F h γ) (I : GammaInterval T F h γ) : GammaInterval T F h γ := by
  classical
  exact if hit : CompanionSlotPredicate T F h γ K I
    then ((companionSlotCarrierRotation T F h γ star K).invFun ⟨I,hit⟩).val else I

theorem companion_slot_forward_off (K : Companion T F h γ) (I : GammaInterval T F h γ)
    (off : ¬ CompanionSlotPredicate T F h γ K I) : companionSlotForward T F h γ star K I = I := by
  classical
  simp only [companionSlotForward,off,↓reduceDIte]

theorem companion_slot_backward_off (K : Companion T F h γ) (I : GammaInterval T F h γ)
    (off : ¬ CompanionSlotPredicate T F h γ K I) : companionSlotBackward T F h γ star K I = I := by
  classical
  simp only [companionSlotBackward,off,↓reduceDIte]

theorem companion_slot_forward_hit (K : Companion T F h γ) (I : CompanionSlot T F h γ K) :
    companionSlotForward T F h γ star K I.val = ((companionSlotCarrierRotation T F h γ star K).toFun I).val := by
  classical
  simp only [companionSlotForward,I.property,↓reduceDIte]

theorem companion_slot_backward_hit (K : Companion T F h γ) (I : CompanionSlot T F h γ K) :
    companionSlotBackward T F h γ star K I.val = ((companionSlotCarrierRotation T F h γ star K).invFun I).val := by
  classical
  simp only [companionSlotBackward,I.property,↓reduceDIte]

theorem companion_slot_rotation_left_inv (K : Companion T F h γ) (I : GammaInterval T F h γ) :
    companionSlotBackward T F h γ star K (companionSlotForward T F h γ star K I) = I := by
  classical
  by_cases hit : CompanionSlotPredicate T F h γ K I
  · let J : CompanionSlot T F h γ K := ⟨I,hit⟩
    rw [companion_slot_forward_hit T F h γ star K J,companion_slot_backward_hit]
    exact congrArg Subtype.val ((companionSlotCarrierRotation T F h γ star K).left_inv J)
  · rw [companion_slot_forward_off T F h γ star K I hit,companion_slot_backward_off T F h γ star K I hit]

theorem companion_slot_rotation_right_inv (K : Companion T F h γ) (I : GammaInterval T F h γ) :
    companionSlotForward T F h γ star K (companionSlotBackward T F h γ star K I) = I := by
  classical
  by_cases hit : CompanionSlotPredicate T F h γ K I
  · let J : CompanionSlot T F h γ K := ⟨I,hit⟩
    rw [companion_slot_backward_hit T F h γ star K J,companion_slot_forward_hit]
    exact congrArg Subtype.val ((companionSlotCarrierRotation T F h γ star K).right_inv J)
  · rw [companion_slot_backward_off T F h γ star K I hit,companion_slot_forward_off T F h γ star K I hit]

noncomputable def companionSlotRotation (K : Companion T F h γ) : Bijection (GammaInterval T F h γ) (GammaInterval T F h γ) where
  toFun := companionSlotForward T F h γ star K
  invFun := companionSlotBackward T F h γ star K
  left_inv := companion_slot_rotation_left_inv T F h γ star K
  right_inv := companion_slot_rotation_right_inv T F h γ star K

theorem companion_slot_rotation_on (K : Companion T F h γ) (x : CompanionSite T F h γ K) :
    (companionSlotRotation T F h γ star K).toFun (gammaIncoming T F h γ x.val) =
      gammaIncoming T F h γ ((companionSiteRotation T F h γ star K).toFun x).val := by
  let e := companionSlotBijection T F h γ K
  change companionSlotForward T F h γ star K (e.toFun x).val = _
  rw [companion_slot_forward_hit]
  change (e.toFun ((companionSiteRotation T F h γ star K).toFun (e.invFun (e.toFun x)))).val = _
  rw [e.left_inv]
  rfl

theorem companion_slot_rotation_inverse_on (K : Companion T F h γ) (x : CompanionSite T F h γ K) :
    (companionSlotRotation T F h γ star K).invFun (gammaIncoming T F h γ x.val) =
      gammaIncoming T F h γ ((companionSiteRotation T F h γ star K).invFun x).val := by
  let e := companionSlotBijection T F h γ K
  change companionSlotBackward T F h γ star K (e.toFun x).val = _
  rw [companion_slot_backward_hit]
  change (e.toFun ((companionSiteRotation T F h γ star K).invFun (e.invFun (e.toFun x)))).val = _
  rw [e.left_inv]
  rfl

theorem companion_slot_rotation_off (K : Companion T F h γ) (I : GammaInterval T F h γ)
    (off : ¬ CompanionSlotPredicate T F h γ K I) : (companionSlotRotation T F h γ star K).toFun I = I :=
  companion_slot_forward_off T F h γ star K I off

theorem companion_slot_rotation_inverse_off (K : Companion T F h γ) (I : GammaInterval T F h γ)
    (off : ¬ CompanionSlotPredicate T F h γ K I) : (companionSlotRotation T F h γ star K).invFun I = I :=
  companion_slot_backward_off T F h γ star K I off

theorem companion_slot_rotation_preserves_slots (K : Companion T F h γ) (I : GammaInterval T F h γ) :
    CompanionSlotPredicate T F h γ K ((companionSlotRotation T F h γ star K).toFun I) ↔ CompanionSlotPredicate T F h γ K I := by
  classical
  by_cases hit : CompanionSlotPredicate T F h γ K I
  · constructor
    · exact fun _ => hit
    · intro _
      rw [show (companionSlotRotation T F h γ star K).toFun I =
        ((companionSlotCarrierRotation T F h γ star K).toFun ⟨I,hit⟩).val from companion_slot_forward_hit T F h γ star K ⟨I,hit⟩]
      exact ((companionSlotCarrierRotation T F h γ star K).toFun ⟨I,hit⟩).property
  · rw [companion_slot_rotation_off T F h γ star K I hit]

theorem companion_slot_rotation_eq_id_of_sites_fixed (K : Companion T F h γ)
    (fixed : ∀ x : CompanionSite T F h γ K, (companionSiteRotation T F h γ star K).toFun x = x)
    (I : GammaInterval T F h γ) : (companionSlotRotation T F h γ star K).toFun I = I := by
  classical
  by_cases hit : CompanionSlotPredicate T F h γ K I
  · obtain ⟨x,rfl⟩ := hit
    rw [companion_slot_rotation_on,fixed]
  · exact companion_slot_rotation_off T F h γ star K I hit

theorem companion_slot_inverse_preserves_slots (K : Companion T F h γ) (I : GammaInterval T F h γ) :
    CompanionSlotPredicate T F h γ K ((companionSlotRotation T F h γ star K).invFun I) ↔ CompanionSlotPredicate T F h γ K I := by
  have he := companion_slot_rotation_preserves_slots T F h γ star K ((companionSlotRotation T F h γ star K).invFun I)
  rw [Bijection.right_inv] at he
  exact he.symm

theorem companion_slot_rotations_commute (K L : Companion T F h γ) (different : K ≠ L) (I : GammaInterval T F h γ) :
    (companionSlotRotation T F h γ star K).toFun ((companionSlotRotation T F h γ star L).toFun I) =
      (companionSlotRotation T F h γ star L).toFun ((companionSlotRotation T F h γ star K).toFun I) := by
  classical
  by_cases hk : CompanionSlotPredicate T F h γ K I
  · have hl := companion_slot_disjoint T F h γ K L different I hk
    have hl' := companion_slot_disjoint T F h γ K L different _
      ((companion_slot_rotation_preserves_slots T F h γ star K I).mpr hk)
    rw [companion_slot_rotation_off T F h γ star L I hl,companion_slot_rotation_off T F h γ star L _ hl']
  · by_cases hl : CompanionSlotPredicate T F h γ L I
    · have hk' := companion_slot_disjoint T F h γ L K (Ne.symm different) _
        ((companion_slot_rotation_preserves_slots T F h γ star L I).mpr hl)
      rw [companion_slot_rotation_off T F h γ star K I hk,companion_slot_rotation_off T F h γ star K _ hk']
    · rw [companion_slot_rotation_off T F h γ star L I hl,companion_slot_rotation_off T F h γ star K I hk,
        companion_slot_rotation_off T F h γ star L I hl]

theorem companion_slot_rotations_commute_all (K L : Companion T F h γ) (I : GammaInterval T F h γ) :
    (companionSlotRotation T F h γ star K).toFun ((companionSlotRotation T F h γ star L).toFun I) =
      (companionSlotRotation T F h γ star L).toFun ((companionSlotRotation T F h γ star K).toFun I) := by
  classical
  by_cases he : K = L
  · subst L; rfl
  · exact companion_slot_rotations_commute T F h γ star K L he I

/-- A standard-library duplicate-removal fact, confined to the new declaration family. -/
theorem slot_erase_dups_nodup {A : Type u} [BEq A] [LawfulBEq A] (xs : List A) : xs.eraseDups.Nodup := by
  have all : ∀ n (ys : List A), ys.length = n → ys.eraseDups.Nodup := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys he
      cases ys with
      | nil => exact List.nodup_nil
      | cons a ys =>
        rw [List.eraseDups_cons]
        apply List.nodup_cons.mpr
        constructor
        · intro hit
          have no := (List.mem_filter.mp (List.mem_eraseDups.mp hit)).2
          simpa using no
        · apply ih (ys.filter (fun b => !(b == a))).length _ _ rfl
          have bound := List.length_filter_le (fun b => !(b == a)) ys
          simp only [List.length_cons] at he
          omega
  exact all xs.length xs rfl

noncomputable def allSingleSites : List (SingleSite T F h γ) := by
  classical
  exact (allFCells F).filterMap (fun x => if hs : SinglePredicate T F h γ x then some ⟨x,hs⟩ else none)

theorem all_single_sites_mem (x : SingleSite T F h γ) : x ∈ allSingleSites T F h γ := by
  classical
  apply List.mem_filterMap.mpr
  refine ⟨x.val,all_f_cells_mem F x.val,?_⟩
  simp only [x.property,↓reduceDIte]

/-- First-occurrence deduplication of companion identities, never piece supports. -/
noncomputable def companionEnumeration : List (Companion T F h γ) := by
  classical
  exact ((allSingleSites T F h γ).map (companionOf T F h γ)).eraseDups

theorem companion_enumeration_nodup : (companionEnumeration T F h γ).Nodup := by
  classical
  unfold companionEnumeration
  apply slot_erase_dups_nodup

theorem companion_enumeration_mem (star : Star T F h γ) (K : Companion T F h γ) : K ∈ companionEnumeration T F h γ := by
  classical
  obtain ⟨x,_⟩ := companion_site_nonempty T F h γ star K
  apply List.mem_eraseDups.mpr
  exact List.mem_map.mpr ⟨x.val,all_single_sites_mem T F h γ x.val,x.property⟩

noncomputable def companionSlotProductFor : List (Companion T F h γ) → Bijection (GammaInterval T F h γ) (GammaInterval T F h γ)
  | [] => ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  | K :: L => (companionSlotProductFor L).trans (companionSlotRotation T F h γ star K)

theorem companion_slot_product_cons (K : Companion T F h γ) (L : List (Companion T F h γ)) (I : GammaInterval T F h γ) :
    (companionSlotProductFor T F h γ star (K::L)).toFun I =
      (companionSlotRotation T F h γ star K).toFun ((companionSlotProductFor T F h γ star L).toFun I) := rfl

theorem companion_slot_product_inverse_cons (K : Companion T F h γ) (L : List (Companion T F h γ)) (I : GammaInterval T F h γ) :
    (companionSlotProductFor T F h γ star (K::L)).invFun I =
      (companionSlotProductFor T F h γ star L).invFun ((companionSlotRotation T F h γ star K).invFun I) := rfl

theorem companion_slot_product_order {L M : List (Companion T F h γ)} (perm : L.Perm M) (I : GammaInterval T F h γ) :
    (companionSlotProductFor T F h γ star L).toFun I = (companionSlotProductFor T F h γ star M).toFun I := by
  induction perm generalizing I with
  | nil => rfl
  | cons K _ ih => exact congrArg (companionSlotRotation T F h γ star K).toFun (ih I)
  | swap K L rest => exact companion_slot_rotations_commute_all T F h γ star L K _
  | trans _ _ ih1 ih2 => exact (ih1 I).trans (ih2 I)

theorem companion_slot_product_inverse_order {L M : List (Companion T F h γ)} (perm : L.Perm M) (I : GammaInterval T F h γ) :
    (companionSlotProductFor T F h γ star L).invFun I = (companionSlotProductFor T F h γ star M).invFun I := by
  apply bijection_injective (companionSlotProductFor T F h γ star L)
  change (companionSlotProductFor T F h γ star L).toFun _ = (companionSlotProductFor T F h γ star L).toFun _
  rw [Bijection.right_inv,companion_slot_product_order T F h γ star perm,Bijection.right_inv]

noncomputable def companionSlotProduct : Bijection (GammaInterval T F h γ) (GammaInterval T F h γ) :=
  companionSlotProductFor T F h γ star (companionEnumeration T F h γ)

theorem companion_slot_product_left_inv (I : GammaInterval T F h γ) :
    (companionSlotProduct T F h γ star).invFun ((companionSlotProduct T F h γ star).toFun I) = I :=
  (companionSlotProduct T F h γ star).left_inv I

theorem companion_slot_product_right_inv (I : GammaInterval T F h γ) :
    (companionSlotProduct T F h γ star).toFun ((companionSlotProduct T F h γ star).invFun I) = I :=
  (companionSlotProduct T F h γ star).right_inv I

theorem companion_slot_product_complete (L : List (Companion T F h γ)) (nodup : L.Nodup) (complete : ∀ K, K ∈ L) :
    companionSlotProductFor T F h γ star L = companionSlotProduct T F h γ star := by
  have perm := (List.perm_ext_iff_of_nodup nodup (companion_enumeration_nodup T F h γ)).mpr
    (fun K => ⟨fun _ => companion_enumeration_mem T F h γ star K,fun _ => complete K⟩)
  exact phase2_bijection_ext _ _ (funext (companion_slot_product_order T F h γ star perm))
    (funext (companion_slot_product_inverse_order T F h γ star perm))

theorem companion_slot_other_companion (K L : Companion T F h γ) (different : K ≠ L)
    (x : CompanionSite T F h γ K) :
    (companionSlotRotation T F h γ star L).toFun (gammaIncoming T F h γ x.val) = gammaIncoming T F h γ x.val :=
  companion_slot_rotation_off T F h γ star L _ (companion_slot_disjoint T F h γ K L different _ ⟨x,rfl⟩)

theorem companion_slot_product_away (K : Companion T F h γ) (L : List (Companion T F h γ))
    (away : K ∉ L) (x : CompanionSite T F h γ K) :
    (companionSlotProductFor T F h γ star L).toFun (gammaIncoming T F h γ x.val) = gammaIncoming T F h γ x.val := by
  induction L with
  | nil => rfl
  | cons J L ih =>
    rw [companion_slot_product_cons,ih (fun hit => away (List.mem_cons_of_mem J hit))]
    exact companion_slot_other_companion T F h γ star K J (fun he => away (he ▸ List.mem_cons_self)) x

theorem companion_slot_product_for_on (L : List (Companion T F h γ)) (nodup : L.Nodup)
    (K : Companion T F h γ) (hit : K ∈ L) (x : CompanionSite T F h γ K) :
    (companionSlotProductFor T F h γ star L).toFun (gammaIncoming T F h γ x.val) =
      gammaIncoming T F h γ ((companionSiteRotation T F h γ star K).toFun x).val := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hit)
  | cons J L ih =>
    rcases List.mem_cons.mp hit with rfl | hit
    · rw [companion_slot_product_cons,companion_slot_product_away T F h γ star K L (List.nodup_cons.mp nodup).1 x,
        companion_slot_rotation_on]
    · rw [companion_slot_product_cons,ih (List.nodup_cons.mp nodup).2 hit]
      exact companion_slot_other_companion T F h γ star K J
        (fun he => (List.nodup_cons.mp nodup).1 (he ▸ hit)) ((companionSiteRotation T F h γ star K).toFun x)

theorem companion_slot_product_on (K : Companion T F h γ) (x : CompanionSite T F h γ K) :
    (companionSlotProduct T F h γ star).toFun (gammaIncoming T F h γ x.val) =
      gammaIncoming T F h γ ((companionSiteRotation T F h γ star K).toFun x).val :=
  companion_slot_product_for_on T F h γ star _ (companion_enumeration_nodup T F h γ) K
    (companion_enumeration_mem T F h γ star K) x

theorem companion_slot_product_for_off (L : List (Companion T F h γ)) (I : GammaInterval T F h γ)
    (off : ¬ ∃ x : SingleSite T F h γ, gammaIncoming T F h γ x = I) :
    (companionSlotProductFor T F h γ star L).toFun I = I := by
  induction L with
  | nil => rfl
  | cons K L ih =>
    rw [companion_slot_product_cons,ih]
    exact companion_slot_rotation_off T F h γ star K I (fun ⟨x,hx⟩ => off ⟨x.val,hx⟩)

theorem companion_slot_product_off (I : GammaInterval T F h γ)
    (off : ¬ ∃ x : SingleSite T F h γ, gammaIncoming T F h γ x = I) :
    (companionSlotProduct T F h γ star).toFun I = I := companion_slot_product_for_off T F h γ star _ I off

theorem companion_enumeration_empty (none : ∀ K : Companion T F h γ, False) : companionEnumeration T F h γ = [] := by
  cases he : companionEnumeration T F h γ with
  | nil => rfl
  | cons K L => exact False.elim (none K)

theorem companion_slot_product_no_companions (none : ∀ K : Companion T F h γ, False) (I : GammaInterval T F h γ) :
    (companionSlotProduct T F h γ star).toFun I = I := by
  unfold companionSlotProduct
  rw [companion_enumeration_empty T F h γ none]
  rfl

end TurmiteLean.Phase3
