import TurmiteLean.Phase3.CompanionIncidence

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (γ : MarkedOldOrbit T F h)

abbrev PieceVertex := GammaPiece T F h γ
abbrev CompanionEdge := Companion T F h γ
abbrev CompanionDart := Sigma (fun K : Companion T F h γ => CompanionSite T F h γ K)

noncomputable def pieceVertexOf (d : CompanionDart T F h γ) : PieceVertex T F h γ := sitePiece T F h γ d.2.val
def companionEdgeOf (d : CompanionDart T F h γ) : CompanionEdge T F h γ := d.1

def PieceIncidence (P : PieceVertex T F h γ) (K : CompanionEdge T F h γ) : Prop :=
  ∃ x : CompanionSite T F h γ K, sitePiece T F h γ x.val = P

/-- Site-witness adjacency, with no final successor or final native relation. -/
def PieceAdjacent (P Q : PieceVertex T F h γ) : Prop :=
  ∃ K : Companion T F h γ, ∃ x y : CompanionSite T F h γ K,
    sitePiece T F h γ x.val = P ∧ sitePiece T F h γ y.val = Q

theorem piece_adjacent_symm {P Q : PieceVertex T F h γ} : PieceAdjacent T F h γ P Q → PieceAdjacent T F h γ Q P := by
  rintro ⟨K,x,y,hx,hy⟩
  exact ⟨K,y,x,hy,hx⟩

inductive PieceConnected : PieceVertex T F h γ → PieceVertex T F h γ → Prop where
  | refl (P) : PieceConnected P P
  | step {P Q R} : PieceConnected P Q → PieceAdjacent T F h γ Q R → PieceConnected P R

theorem piece_connected_refl (P : PieceVertex T F h γ) : PieceConnected T F h γ P P := .refl P

theorem piece_connected_trans {P Q R : PieceVertex T F h γ} :
    PieceConnected T F h γ P Q → PieceConnected T F h γ Q R → PieceConnected T F h γ P R := by
  intro hp hq
  induction hq with
  | refl => exact hp
  | step _ hadj ih => exact .step ih hadj

theorem piece_connected_symm {P Q : PieceVertex T F h γ} :
    PieceConnected T F h γ P Q → PieceConnected T F h γ Q P := by
  intro hp
  induction hp with
  | refl => exact .refl _
  | step _ hadj ih =>
    exact piece_connected_trans T F h γ
      (.step (.refl _) (piece_adjacent_symm T F h γ hadj)) ih

def pieceComponentSetoid : Setoid (PieceVertex T F h γ) where
  r := PieceConnected T F h γ
  iseqv := ⟨piece_connected_refl T F h γ,piece_connected_symm T F h γ,piece_connected_trans T F h γ⟩

def PieceComponent := Quotient (pieceComponentSetoid T F h γ)
def pieceComponent (P : PieceVertex T F h γ) : PieceComponent T F h γ := Quotient.mk _ P

theorem piece_component_eq_iff (P Q : PieceVertex T F h γ) :
    pieceComponent T F h γ P = pieceComponent T F h γ Q ↔ PieceConnected T F h γ P Q :=
  ⟨Quotient.exact,fun he => Quotient.sound (s := pieceComponentSetoid T F h γ) he⟩

theorem same_companion_piece_connected (K : Companion T F h γ) (x y : CompanionSite T F h γ K) :
    PieceConnected T F h γ (sitePiece T F h γ x.val) (sitePiece T F h γ y.val) :=
  .step (.refl _) ⟨K,x,y,rfl,rfl⟩

theorem piece_components_finite : FinitePorts (PieceComponent T F h γ) :=
  ComponentCardinality.finite_image (gamma_piece_finite T F h γ) (pieceComponent T F h γ)
    (by intro C; induction C using Quotient.inductionOn with | h P => exact ⟨P,rfl⟩)

theorem piece_connected_no_companion (none : ∀ K : Companion T F h γ, False) (P Q : GammaPiece T F h γ) :
    PieceConnected T F h γ P Q ↔ P = Q := by
  constructor
  · intro hp
    induction hp with
    | refl => rfl
    | step _ hadj _ =>
      obtain ⟨K,_,_,_,_⟩ := hadj
      exact False.elim (none K)
  · rintro rfl
    exact .refl _

noncomputable def noCompanionPieceBijection (none : ∀ K : Companion T F h γ, False) :
    Bijection (PieceComponent T F h γ) (GammaPiece T F h γ) where
  toFun := Quotient.lift id (fun P Q hp => (piece_connected_no_companion T F h γ none P Q).mp hp)
  invFun := pieceComponent T F h γ
  left_inv C := by induction C using Quotient.inductionOn with | h P => rfl
  right_inv _ := rfl

theorem piece_singleton_cardinality (single : ∀ P Q : GammaPiece T F h γ, P = Q) : HasCardinality (PieceComponent T F h γ) 1 := by
  obtain ⟨P,_⟩ := gamma_piece_nonempty T F h γ
  have unique (C : PieceComponent T F h γ) : C = pieceComponent T F h γ P := by
    induction C using Quotient.inductionOn with
    | h Q => exact congrArg (pieceComponent T F h γ) (single Q P)
  exact ⟨canonicalBijection (fun _ : PieceComponent T F h γ => (0 : Fin 1))
    (fun {C D} _ => (unique C).trans (unique D).symm)
    (fun i => ⟨pieceComponent T F h γ P,Fin.ext (by have := i.isLt; omega)⟩)⟩

noncomputable def singleSelection : SiteSelection F := by
  classical
  exact ⟨(allFCells F).filter (fun x => decide (SinglePredicate T F h γ x)),
    List.Pairwise.filter _ (all_f_cells_nodup F)⟩

theorem single_selection_mem (x : F.CellIn) : x ∈ (singleSelection T F h γ).sites ↔ SinglePredicate T F h γ x := by
  classical
  simp only [singleSelection,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hx => ⟨all_f_cells_mem F x,hx⟩⟩

def selectedSingle (x : SelectedSite (singleSelection T F h γ)) : SingleSite T F h γ :=
  ⟨x.val,(single_selection_mem T F h γ x.val).mp x.property⟩

noncomputable def singleSelected (x : SingleSite T F h γ) : SelectedSite (singleSelection T F h γ) :=
  ⟨x.val,(single_selection_mem T F h γ x.val).mpr x.property⟩

noncomputable def singleSelectedBijection : Bijection (SelectedSite (singleSelection T F h γ)) (SingleSite T F h γ) where
  toFun := selectedSingle T F h γ
  invFun := singleSelected T F h γ
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

abbrev AttachmentBipartiteVertex := Sum (GammaPiece T F h γ) (Companion T F h γ)
abbrev AttachmentBipartiteDart := SingleSite T F h γ × Bool

noncomputable def attachmentVertexInSelf : AttachmentBipartiteVertex T F h γ → CurrentIntervalOrbitClass T F h (selfConfiguration T F h γ)
  | .inl P => gammaPieceInSelf T F h γ P
  | .inr K => companionInSelf T F h γ K

theorem attachment_vertex_classify (v : AttachmentBipartiteVertex T F h γ) :
    selfOrbitClassify T F h γ (attachmentVertexInSelf T F h γ v) = v := by
  cases v with
  | inl P => exact self_classify_piece T F h γ P
  | inr K => exact self_classify_companion T F h γ K

noncomputable def attachmentVertexBijection :
    Bijection (AttachmentBipartiteVertex T F h γ) (CurrentIntervalOrbitClass T F h (selfConfiguration T F h γ)) where
  toFun := attachmentVertexInSelf T F h γ
  invFun := selfOrbitClassify T F h γ
  left_inv := attachment_vertex_classify T F h γ
  right_inv O := self_classify_injective T F h γ (attachment_vertex_classify T F h γ (selfOrbitClassify T F h γ O))

noncomputable def attachmentDartBijection :
    Bijection (SiteDart (singleSelection T F h γ)) (AttachmentBipartiteDart T F h γ) :=
  (singleSelectedBijection T F h γ).prod (⟨id,id,fun _ => rfl,fun _ => rfl⟩ : Bijection Bool Bool)

/-- Bool still names the physical first/second entry; γ/K roles may be reversed at a site. -/
noncomputable def attachmentDartVertex (d : AttachmentBipartiteDart T F h γ) : AttachmentBipartiteVertex T F h γ :=
  selfOrbitClassify T F h γ (currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h d.1.val d.2))

def attachmentDartEdge (d : AttachmentBipartiteDart T F h γ) : SingleSite T F h γ := d.1

theorem attachment_dart_vertex (d : SiteDart (singleSelection T F h γ)) :
    attachmentVertexInSelf T F h γ (attachmentDartVertex T F h γ ((attachmentDartBijection T F h γ).toFun d)) =
      siteVertexOf T F h (selfConfiguration T F h γ) (singleSelection T F h γ) d := by
  change attachmentVertexInSelf T F h γ (selfOrbitClassify T F h γ
    (siteVertexOf T F h (selfConfiguration T F h γ) (singleSelection T F h γ) d)) = _
  exact (attachmentVertexBijection T F h γ).right_inv
    (siteVertexOf T F h (selfConfiguration T F h γ) (singleSelection T F h γ) d)

theorem attachment_dart_edge (d : SiteDart (singleSelection T F h γ)) :
    attachmentDartEdge T F h γ ((attachmentDartBijection T F h γ).toFun d) = selectedSingle T F h γ d.1 := rfl

theorem single_gamma_base_class (x : SingleSite T F h γ) :
    currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (gammaIncoming T F h γ x).val =
      gammaPieceInSelf T F h γ (sitePiece T F h γ x) := rfl

theorem single_companion_base_class (x : SingleSite T F h γ) :
    currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (incomingOld T F h (companionVisit T F h γ x)) =
      companionInSelf T F h γ (companionOf T F h γ x) :=
  self_companion_class T F h γ _ (companion_visit_owner_ne T F h γ x)

theorem single_site_base_pair (x : SingleSite T F h γ) :
    (currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h x.val false) =
        gammaPieceInSelf T F h γ (sitePiece T F h γ x) ∧
      currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h x.val true) =
        companionInSelf T F h γ (companionOf T F h γ x)) ∨
    (currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h x.val true) =
        gammaPieceInSelf T F h γ (sitePiece T F h γ x) ∧
      currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h x.val false) =
        companionInSelf T F h γ (companionOf T F h γ x)) := by
  rcases single_incoming_pair T F h γ x with hf | hz
  · exact Or.inl ⟨(congrArg (currentIntervalOrbitClass T F h (selfConfiguration T F h γ)) hf.1).symm.trans
        (single_gamma_base_class T F h γ x),
      (congrArg (currentIntervalOrbitClass T F h (selfConfiguration T F h γ)) hf.2).symm.trans
        (single_companion_base_class T F h γ x)⟩
  · exact Or.inr ⟨(congrArg (currentIntervalOrbitClass T F h (selfConfiguration T F h γ)) hz.1).symm.trans
        (single_gamma_base_class T F h γ x),
      (congrArg (currentIntervalOrbitClass T F h (selfConfiguration T F h γ)) hz.2).symm.trans
        (single_companion_base_class T F h γ x)⟩

theorem single_site_base_adjacent (x : SingleSite T F h γ) :
    SiteAdjacent T F h (selfConfiguration T F h γ) (singleSelection T F h γ)
      (gammaPieceInSelf T F h γ (sitePiece T F h γ x)) (companionInSelf T F h γ (companionOf T F h γ x)) := by
  refine ⟨singleSelected T F h γ x,?_⟩
  rcases single_site_base_pair T F h γ x with hf | hz
  · exact Or.inl ⟨hf.1.symm,hf.2.symm⟩
  · exact Or.inr ⟨hz.1.symm,hz.2.symm⟩

def AttachmentBipartiteAdjacent (v w : AttachmentBipartiteVertex T F h γ) : Prop :=
  ∃ x : SingleSite T F h γ,
    (v = Sum.inl (sitePiece T F h γ x) ∧ w = Sum.inr (companionOf T F h γ x)) ∨
    (v = Sum.inr (companionOf T F h γ x) ∧ w = Sum.inl (sitePiece T F h γ x))

theorem attachment_bipartite_adjacent_symm {v w : AttachmentBipartiteVertex T F h γ} :
    AttachmentBipartiteAdjacent T F h γ v w → AttachmentBipartiteAdjacent T F h γ w v := by
  rintro ⟨x,hx⟩
  exact ⟨x,hx.elim (fun he => Or.inr ⟨he.2,he.1⟩) (fun he => Or.inl ⟨he.2,he.1⟩)⟩

theorem attachment_bipartite_site_iff (v w : AttachmentBipartiteVertex T F h γ) :
    AttachmentBipartiteAdjacent T F h γ v w ↔
      SiteAdjacent T F h (selfConfiguration T F h γ) (singleSelection T F h γ)
        (attachmentVertexInSelf T F h γ v) (attachmentVertexInSelf T F h γ w) := by
  constructor
  · rintro ⟨x,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact single_site_base_adjacent T F h γ x
    · exact site_adjacent_symm _ _ _ _ _ (single_site_base_adjacent T F h γ x)
  · rintro ⟨x,hx⟩
    let y := selectedSingle T F h γ x
    have pair := single_site_base_pair T F h γ y
    have inj {a b : AttachmentBipartiteVertex T F h γ}
        (equal : attachmentVertexInSelf T F h γ a = attachmentVertexInSelf T F h γ b) : a = b :=
      bijection_injective (attachmentVertexBijection T F h γ) equal
    change (_ = currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h y.val false) ∧
      _ = currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h y.val true)) ∨
      (_ = currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h y.val true) ∧
       _ = currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h y.val false)) at hx
    refine ⟨y,?_⟩
    rcases hx with hx | hx <;> rcases pair with pair | pair
    · exact Or.inl ⟨inj (hx.1.trans pair.1),inj (hx.2.trans pair.2)⟩
    · exact Or.inr ⟨inj (hx.1.trans pair.2),inj (hx.2.trans pair.1)⟩
    · exact Or.inr ⟨inj (hx.1.trans pair.2),inj (hx.2.trans pair.1)⟩
    · exact Or.inl ⟨inj (hx.1.trans pair.1),inj (hx.2.trans pair.2)⟩

variable (star : Star T F h γ)

/-- Every incident site determines the same component; no neighbouring piece is selected. -/
theorem companion_component_unique (star : Star T F h γ) (K : Companion T F h γ) :
    ∃ C : PieceComponent T F h γ,
      (∃ x : CompanionSite T F h γ K, pieceComponent T F h γ (sitePiece T F h γ x.val) = C) ∧
      ∀ D : PieceComponent T F h γ,
        (∃ x : CompanionSite T F h γ K, pieceComponent T F h γ (sitePiece T F h γ x.val) = D) → D = C := by
  obtain ⟨x,_⟩ := companion_site_nonempty T F h γ star K
  refine ⟨pieceComponent T F h γ (sitePiece T F h γ x.val),⟨x,rfl⟩,?_⟩
  rintro D ⟨y,hy⟩
  exact hy.symm.trans (Quotient.sound (s := pieceComponentSetoid T F h γ) (same_companion_piece_connected T F h γ K y x))

noncomputable def companionPieceComponent (K : Companion T F h γ) : PieceComponent T F h γ :=
  Classical.choose (companion_component_unique T F h γ star K)

theorem companion_component_at_site (K : Companion T F h γ) (x : CompanionSite T F h γ K) :
    companionPieceComponent T F h γ star K = pieceComponent T F h γ (sitePiece T F h γ x.val) :=
  ((Classical.choose_spec (companion_component_unique T F h γ star K)).2 _ ⟨x,rfl⟩).symm

noncomputable def baseToPieceComponent (O : CurrentIntervalOrbitClass T F h (selfConfiguration T F h γ)) : PieceComponent T F h γ :=
  match selfOrbitClassify T F h γ O with
  | .inl P => pieceComponent T F h γ P
  | .inr K => companionPieceComponent T F h γ star K

theorem base_piece_component_gamma (P : GammaPiece T F h γ) :
    baseToPieceComponent T F h γ star (gammaPieceInSelf T F h γ P) = pieceComponent T F h γ P := by
  unfold baseToPieceComponent
  rw [self_classify_piece]

theorem base_piece_component_companion (K : Companion T F h γ) :
    baseToPieceComponent T F h γ star (companionInSelf T F h γ K) = companionPieceComponent T F h γ star K := by
  unfold baseToPieceComponent
  rw [self_classify_companion]

theorem base_site_component_equal (x : SelectedSite (singleSelection T F h γ)) :
    baseToPieceComponent T F h γ star (siteVertexOf T F h (selfConfiguration T F h γ) (singleSelection T F h γ) (x,false)) =
      baseToPieceComponent T F h γ star (siteVertexOf T F h (selfConfiguration T F h γ) (singleSelection T F h γ) (x,true)) := by
  let y := selectedSingle T F h γ x
  change baseToPieceComponent T F h γ star (currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h y.val false)) =
    baseToPieceComponent T F h γ star (currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h y.val true))
  rcases single_site_base_pair T F h γ y with hf | hz
  · rw [hf.1,hf.2,base_piece_component_gamma,base_piece_component_companion]
    exact (companion_component_at_site T F h γ star (companionOf T F h γ y) ⟨y,rfl⟩).symm
  · rw [hz.2,hz.1,base_piece_component_companion,base_piece_component_gamma]
    exact companion_component_at_site T F h γ star (companionOf T F h γ y) ⟨y,rfl⟩

theorem base_piece_component_adjacent {O P : CurrentIntervalOrbitClass T F h (selfConfiguration T F h γ)}
    (adjacent : SiteAdjacent T F h (selfConfiguration T F h γ) (singleSelection T F h γ) O P) :
    baseToPieceComponent T F h γ star O = baseToPieceComponent T F h γ star P := by
  rcases adjacent with ⟨x,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact base_site_component_equal T F h γ star x
  · exact (base_site_component_equal T F h γ star x).symm

/-- Contraction of the physical bipartite walk to its uniquely determined piece component. -/
theorem base_piece_component_connected {O P : CurrentIntervalOrbitClass T F h (selfConfiguration T F h γ)}
    (connected : SiteConnected T F h (selfConfiguration T F h γ) (singleSelection T F h γ) O P) :
    baseToPieceComponent T F h γ star O = baseToPieceComponent T F h γ star P := by
  induction connected with
  | refl => rfl
  | step _ hadj ih => exact ih.trans (base_piece_component_adjacent T F h γ star hadj)

theorem piece_adjacent_site_connected (P Q : GammaPiece T F h γ) (adjacent : PieceAdjacent T F h γ P Q) :
    SiteConnected T F h (selfConfiguration T F h γ) (singleSelection T F h γ)
      (gammaPieceInSelf T F h γ P) (gammaPieceInSelf T F h γ Q) := by
  rcases adjacent with ⟨K,x,y,hx,hy⟩
  have first := single_site_base_adjacent T F h γ x.val
  have second := single_site_base_adjacent T F h γ y.val
  rw [x.property,hx] at first
  rw [y.property,hy] at second
  exact .step (.step (.refl _) first) (site_adjacent_symm _ _ _ _ _ second)

/-- Expansion replaces each hyperedge step by its two actual site incidences. -/
theorem piece_connected_site_connected {P Q : GammaPiece T F h γ} (connected : PieceConnected T F h γ P Q) :
    SiteConnected T F h (selfConfiguration T F h γ) (singleSelection T F h γ)
      (gammaPieceInSelf T F h γ P) (gammaPieceInSelf T F h γ Q) := by
  induction connected with
  | refl => exact .refl _
  | step _ hadj ih => exact site_connected_trans _ _ _ _ _ ih (piece_adjacent_site_connected T F h γ _ _ hadj)

theorem site_connected_piece_iff (star : Star T F h γ) (P Q : GammaPiece T F h γ) :
    SiteConnected T F h (selfConfiguration T F h γ) (singleSelection T F h γ)
      (gammaPieceInSelf T F h γ P) (gammaPieceInSelf T F h γ Q) ↔ PieceConnected T F h γ P Q := by
  constructor
  · intro hs
    have he := base_piece_component_connected T F h γ star hs
    rw [base_piece_component_gamma,base_piece_component_gamma] at he
    exact (piece_component_eq_iff T F h γ P Q).mp he
  · exact piece_connected_site_connected T F h γ

noncomputable def interactionToPieceComponent : InteractionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ) →
    PieceComponent T F h γ :=
  Quotient.lift (baseToPieceComponent T F h γ star) (fun _ _ hc => base_piece_component_connected T F h γ star hc)

noncomputable def pieceToInteractionComponent : PieceComponent T F h γ →
    InteractionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ) :=
  Quotient.lift (fun P => interactionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ) (gammaPieceInSelf T F h γ P))
    (fun _ _ hp => Quotient.sound (s := interactionSetoid T F h (selfConfiguration T F h γ) (singleSelection T F h γ))
      (piece_connected_site_connected T F h γ hp))

theorem piece_component_roundtrip (C : PieceComponent T F h γ) :
    interactionToPieceComponent T F h γ star (pieceToInteractionComponent T F h γ C) = C := by
  induction C using Quotient.inductionOn with
  | h P => exact base_piece_component_gamma T F h γ star P

theorem every_interaction_component_has_piece (star : Star T F h γ)
    (C : InteractionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ)) :
    ∃ P : GammaPiece T F h γ,
      interactionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ) (gammaPieceInSelf T F h γ P) = C := by
  induction C using Quotient.inductionOn with
  | h O =>
    let e := attachmentVertexBijection T F h γ
    have cover : attachmentVertexInSelf T F h γ (selfOrbitClassify T F h γ O) = O := e.right_inv O
    cases he : selfOrbitClassify T F h γ O with
    | inl P =>
      rw [he] at cover
      exact ⟨P,congrArg (interactionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ)) cover⟩
    | inr K =>
      rw [he] at cover
      obtain ⟨x,_⟩ := companion_site_nonempty T F h γ star K
      have edge := single_site_base_adjacent T F h γ x.val
      rw [x.property] at edge
      refine ⟨sitePiece T F h γ x.val,?_⟩
      exact (Quotient.sound (s := interactionSetoid T F h (selfConfiguration T F h γ) (singleSelection T F h γ))
        (.step (.refl _) edge)).trans
        (congrArg (interactionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ)) cover)

theorem interaction_component_roundtrip
    (C : InteractionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ)) :
    pieceToInteractionComponent T F h γ (interactionToPieceComponent T F h γ star C) = C := by
  obtain ⟨P,hP⟩ := every_interaction_component_has_piece T F h γ star C
  rw [← hP]
  change pieceToInteractionComponent T F h γ (baseToPieceComponent T F h γ star (gammaPieceInSelf T F h γ P)) = _
  rw [base_piece_component_gamma]
  rfl

noncomputable def pieceSiteComponentBijection :
    Bijection (InteractionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ)) (PieceComponent T F h γ) where
  toFun := interactionToPieceComponent T F h γ star
  invFun := pieceToInteractionComponent T F h γ
  left_inv := interaction_component_roundtrip T F h γ star
  right_inv := piece_component_roundtrip T F h γ star

theorem piece_site_component_at_piece (P : GammaPiece T F h γ) :
    (pieceSiteComponentBijection T F h γ star).toFun
      (interactionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ) (gammaPieceInSelf T F h γ P)) =
        pieceComponent T F h γ P := base_piece_component_gamma T F h γ star P

theorem piece_site_component_at_companion (K : Companion T F h γ) (x : CompanionSite T F h γ K) :
    (pieceSiteComponentBijection T F h γ star).toFun
      (interactionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ) (companionInSelf T F h γ K)) =
        pieceComponent T F h γ (sitePiece T F h γ x.val) :=
  (base_piece_component_companion T F h γ star K).trans (companion_component_at_site T F h γ star K x)

/-- Pointwise physical singleton toggle, kept in the new declaration family. -/
theorem attachment_toggle_value (V : Configuration) (x c : Cell) :
    toggle V x c = if c = x then (V c).switch else V c := by
  change (if c ∈ [x] then (V c).switch else V c) = _
  simp only [List.mem_cons, List.not_mem_nil, or_false]

theorem attachment_toggles_value (V : Configuration) (xs : List F.CellIn) (nd : xs.Nodup) (c : Cell) :
    toggleSites V xs c = if ∃ x ∈ xs, x.val = c then (V c).switch else V c := by
  classical
  induction xs generalizing V with
  | nil => simp only [toggleSites, List.not_mem_nil, false_and, exists_false, ite_false]
  | cons x xs ih =>
    have tail := (List.nodup_cons.mp nd).2
    have hit : (∃ y ∈ x :: xs, y.val = c) ↔ c = x.val ∨ ∃ y ∈ xs, y.val = c := by
      constructor
      · rintro ⟨y,hy,he⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl he.symm
        · exact Or.inr ⟨y,hy,he⟩
      · rintro (he | ⟨y,hy,he⟩)
        · exact ⟨x,List.mem_cons_self,he.symm⟩
        · exact ⟨y,List.mem_cons_of_mem x hy,he⟩
    rw [toggleSites, ih (toggle V x.val) tail, attachment_toggle_value]
    simp only [hit]
    by_cases hc : c = x.val
    · have hn : ¬ ∃ y ∈ xs, y.val = c := by
        rintro ⟨y,hy,he⟩
        have yx : y = x := Subtype.ext (he.trans hc)
        exact (List.nodup_cons.mp nd).1 (yx ▸ hy)
      simp only [hn, ite_false]
      simp only [hc, ite_true, true_or]
    · by_cases ht : ∃ y ∈ xs, y.val = c
      · simp only [hc, ht, ite_false, ite_true, or_true]
      · simp only [hc, ht, ite_false, or_self]

/-- STAR supplies an exhaustive disjoint partition; each physical tile is switched once. -/
theorem self_then_single_configuration (star : Star T F h γ) :
    selectedConfiguration (selfConfiguration T F h γ) (singleSelection T F h γ) = F.switchConfiguration T := by
  classical
  funext c
  rw [selectedConfiguration, attachment_toggles_value F _ _ (singleSelection T F h γ).nodup]
  change (if ∃ x ∈ (singleSelection T F h γ).sites, x.val = c then
      (toggleSites T (selfSelection T F h γ).sites c).switch else toggleSites T (selfSelection T F h γ).sites c) = _
  rw [attachment_toggles_value F _ _ (selfSelection T F h γ).nodup]
  by_cases hc : F.Contains c
  · let x : F.CellIn := ⟨c,hc⟩
    have selfHit : (∃ y ∈ (selfSelection T F h γ).sites, y.val = c) ↔ SelfPredicate T F h γ x := by
      constructor
      · rintro ⟨y,hy,he⟩
        have yx : y = x := Subtype.ext he
        exact yx ▸ (self_selection_mem T F h γ y).mp hy
      · intro hy
        exact ⟨x,(self_selection_mem T F h γ x).mpr hy,rfl⟩
    have singleHit : (∃ y ∈ (singleSelection T F h γ).sites, y.val = c) ↔ SinglePredicate T F h γ x := by
      constructor
      · rintro ⟨y,hy,he⟩
        have yx : y = x := Subtype.ext he
        exact yx ▸ (single_selection_mem T F h γ y).mp hy
      · intro hy
        exact ⟨x,(single_selection_mem T F h γ x).mpr hy,rfl⟩
    simp only [selfHit,singleHit]
    rw [F.switched_on_set T c hc]
    rcases (star_site_classification T F h γ star x).1 with hs | hx
    · have hn := self_not_single T F h γ x hs
      simp only [hs,hn,ite_true,ite_false]
    · have hn : ¬ SelfPredicate T F h γ x := fun hs => self_not_single T F h γ x hs hx
      simp only [hx,hn,ite_true,ite_false]
  · have off (xs : List F.CellIn) : ¬ ∃ x ∈ xs, x.val = c := by
      rintro ⟨x,_,rfl⟩
      exact hc x.property
    rw [F.unchanged_off_set T c hc]
    simp only [off,ite_false]

noncomputable def pieceBlock (J : Interval T F h) : PieceComponent T F h γ :=
  (pieceSiteComponentBijection T F h γ star).toFun
    (blockOf T F h (selfConfiguration T F h γ) (singleSelection T F h γ) J)

theorem piece_block_successor (J : Interval T F h) :
    pieceBlock T F h γ star (currentSuccessor T F h (F.switchConfiguration T) J) = pieceBlock T F h γ star J := by
  rw [← self_then_single_configuration T F h γ star]
  exact congrArg (pieceSiteComponentBijection T F h γ star).toFun
    (interaction_final_invariant T F h (selfConfiguration T F h γ) (singleSelection T F h γ) J)

theorem piece_block_predecessor (J : Interval T F h) :
    pieceBlock T F h γ star (currentPredecessor T F h (F.switchConfiguration T) J) = pieceBlock T F h γ star J := by
  rw [← self_then_single_configuration T F h γ star]
  exact congrArg (pieceSiteComponentBijection T F h γ star).toFun
    (interaction_inverse_invariant T F h (selfConfiguration T F h γ) (singleSelection T F h γ) J)

theorem piece_block_power (n : Nat) (J : Interval T F h) :
    pieceBlock T F h γ star (currentIntervalPower T F h (F.switchConfiguration T) n J) = pieceBlock T F h γ star J := by
  rw [← self_then_single_configuration T F h γ star]
  exact congrArg (pieceSiteComponentBijection T F h γ star).toFun
    (interaction_power_invariant T F h (selfConfiguration T F h γ) (singleSelection T F h γ) n J)

theorem piece_block_native {J K : Interval T F h}
    (native : CurrentIntervalOrbit T F h (F.switchConfiguration T) J K) :
    pieceBlock T F h γ star J = pieceBlock T F h γ star K := by
  rw [← self_then_single_configuration T F h γ star] at native
  exact congrArg (pieceSiteComponentBijection T F h γ star).toFun
    (interaction_native_containment T F h (selfConfiguration T F h γ) (singleSelection T F h γ) native)

theorem piece_block_representative (C : PieceComponent T F h γ) :
    ∃ J : Interval T F h, pieceBlock T F h γ star J = C := by
  obtain ⟨J,hJ⟩ := interaction_block_representative T F h (selfConfiguration T F h γ)
    (singleSelection T F h γ) ((pieceSiteComponentBijection T F h γ star).invFun C)
  exact ⟨J,(congrArg (pieceSiteComponentBijection T F h γ star).toFun hJ).trans
    ((pieceSiteComponentBijection T F h γ star).right_inv C)⟩

noncomputable def finalToPieceComponent : CurrentIntervalOrbitClass T F h (F.switchConfiguration T) → PieceComponent T F h γ :=
  Quotient.lift (pieceBlock T F h γ star) (fun _ _ hn => piece_block_native T F h γ star hn)

theorem final_to_piece_class (J : Interval T F h) :
    finalToPieceComponent T F h γ star (currentIntervalOrbitClass T F h (F.switchConfiguration T) J) =
      pieceBlock T F h γ star J := rfl

theorem final_to_piece_surjective (C : PieceComponent T F h γ) :
    ∃ O : CurrentIntervalOrbitClass T F h (F.switchConfiguration T), finalToPieceComponent T F h γ star O = C := by
  obtain ⟨J,hJ⟩ := piece_block_representative T F h γ star C
  exact ⟨currentIntervalOrbitClass T F h (F.switchConfiguration T) J,hJ⟩

/-- Exactly the transferred D5b.3 block fibre; no orbit is defined by incidence. -/
abbrev PieceFibre (C : PieceComponent T F h γ) := {J : Interval T F h // pieceBlock T F h γ star J = C}

theorem piece_fibre_iff (C : PieceComponent T F h γ) (J : Interval T F h) :
    pieceBlock T F h γ star J = C ↔
      blockOf T F h (selfConfiguration T F h γ) (singleSelection T F h γ) J =
        (pieceSiteComponentBijection T F h γ star).invFun C := by
  constructor
  · intro he
    have hh := congrArg (pieceSiteComponentBijection T F h γ star).invFun he
    exact ((pieceSiteComponentBijection T F h γ star).left_inv _).symm.trans hh
  · intro he
    exact (congrArg (pieceSiteComponentBijection T F h γ star).toFun he).trans
      ((pieceSiteComponentBijection T F h γ star).right_inv C)

noncomputable def pieceInteractionFibreBijection (C : PieceComponent T F h γ) :
    Bijection (PieceFibre T F h γ star C)
      (InteractionFibre T F h (selfConfiguration T F h γ) (singleSelection T F h γ)
        ((pieceSiteComponentBijection T F h γ star).invFun C)) where
  toFun J := ⟨J.val,(piece_fibre_iff T F h γ star C J.val).mp J.property⟩
  invFun J := ⟨J.val,(piece_fibre_iff T F h γ star C J.val).mpr J.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def pieceRestriction (C : PieceComponent T F h γ) :
    Bijection (PieceFibre T F h γ star C) (PieceFibre T F h γ star C) where
  toFun J := ⟨currentSuccessor T F h (F.switchConfiguration T) J.val,
    (piece_block_successor T F h γ star J.val).trans J.property⟩
  invFun J := ⟨currentPredecessor T F h (F.switchConfiguration T) J.val,
    (piece_block_predecessor T F h γ star J.val).trans J.property⟩
  left_inv J := Subtype.ext (current_left_inv T F h (F.switchConfiguration T) J.val)
  right_inv J := Subtype.ext (current_right_inv T F h (F.switchConfiguration T) J.val)

theorem piece_restriction_left_inv (C : PieceComponent T F h γ) (J : PieceFibre T F h γ star C) :
    (pieceRestriction T F h γ star C).invFun ((pieceRestriction T F h γ star C).toFun J) = J :=
  (pieceRestriction T F h γ star C).left_inv J

theorem piece_restriction_right_inv (C : PieceComponent T F h γ) (J : PieceFibre T F h γ star C) :
    (pieceRestriction T F h γ star C).toFun ((pieceRestriction T F h γ star C).invFun J) = J :=
  (pieceRestriction T F h γ star C).right_inv J

noncomputable def pieceRestrictedPower (C : PieceComponent T F h γ) : Nat → PieceFibre T F h γ star C → PieceFibre T F h γ star C
  | 0,J => J
  | n+1,J => (pieceRestriction T F h γ star C).toFun (pieceRestrictedPower C n J)

theorem piece_restricted_power_val (C : PieceComponent T F h γ) (n : Nat) (J : PieceFibre T F h γ star C) :
    (pieceRestrictedPower T F h γ star C n J).val = currentIntervalPower T F h (F.switchConfiguration T) n J.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change currentSuccessor T F h (F.switchConfiguration T) (pieceRestrictedPower T F h γ star C n J).val = _
    rw [ih]
    rfl

def PieceRestrictedOrbit (C : PieceComponent T F h γ) (J K : PieceFibre T F h γ star C) : Prop :=
  ∃ m n, pieceRestrictedPower T F h γ star C m J = pieceRestrictedPower T F h γ star C n K

theorem piece_restricted_orbit_iff_native (C : PieceComponent T F h γ) (J K : PieceFibre T F h γ star C) :
    PieceRestrictedOrbit T F h γ star C J K ↔ CurrentIntervalOrbit T F h (F.switchConfiguration T) J.val K.val := by
  constructor
  · rintro ⟨m,n,he⟩
    exact ⟨m,n,(piece_restricted_power_val T F h γ star C m J).symm.trans
      ((congrArg Subtype.val he).trans (piece_restricted_power_val T F h γ star C n K))⟩
  · rintro ⟨m,n,he⟩
    refine ⟨m,n,Subtype.ext ?_⟩
    rw [piece_restricted_power_val,piece_restricted_power_val,he]

def pieceRestrictedSetoid (C : PieceComponent T F h γ) : Setoid (PieceFibre T F h γ star C) where
  r := PieceRestrictedOrbit T F h γ star C
  iseqv := ⟨fun J => (piece_restricted_orbit_iff_native T F h γ star C J J).mpr
      (current_interval_orbit_refl T F h (F.switchConfiguration T) J.val),
    fun hn => (piece_restricted_orbit_iff_native T F h γ star C _ _).mpr
      (current_interval_orbit_symm T F h (F.switchConfiguration T)
        ((piece_restricted_orbit_iff_native T F h γ star C _ _).mp hn)),
    fun hn hm => (piece_restricted_orbit_iff_native T F h γ star C _ _).mpr
      (current_interval_orbit_trans T F h (F.switchConfiguration T)
        ((piece_restricted_orbit_iff_native T F h γ star C _ _).mp hn)
        ((piece_restricted_orbit_iff_native T F h γ star C _ _).mp hm))⟩

def PieceRestrictedOrbitClass (C : PieceComponent T F h γ) := Quotient (pieceRestrictedSetoid T F h γ star C)
def pieceRestrictedClass (C : PieceComponent T F h γ) (J : PieceFibre T F h γ star C) : PieceRestrictedOrbitClass T F h γ star C := Quotient.mk _ J
def PieceOrbitSum := Sigma (fun C : PieceComponent T F h γ => PieceRestrictedOrbitClass T F h γ star C)

noncomputable def pieceOrbitRepresentative (J : Interval T F h) : PieceOrbitSum T F h γ star :=
  ⟨pieceBlock T F h γ star J,pieceRestrictedClass T F h γ star _ ⟨J,rfl⟩⟩

theorem piece_orbit_rep_at (C : PieceComponent T F h γ) (J : Interval T F h) (member : pieceBlock T F h γ star J = C) :
    (⟨C,pieceRestrictedClass T F h γ star C ⟨J,member⟩⟩ : PieceOrbitSum T F h γ star) = pieceOrbitRepresentative T F h γ star J := by
  cases member
  rfl

theorem piece_orbit_rep_well_defined {J K : Interval T F h} (native : CurrentIntervalOrbit T F h (F.switchConfiguration T) J K) :
    pieceOrbitRepresentative T F h γ star J = pieceOrbitRepresentative T F h γ star K := by
  let C := pieceBlock T F h γ star J
  have hk : pieceBlock T F h γ star K = C := (piece_block_native T F h γ star native).symm
  have hr : pieceRestrictedClass T F h γ star C ⟨J,rfl⟩ = pieceRestrictedClass T F h γ star C ⟨K,hk⟩ :=
    Quotient.sound (s := pieceRestrictedSetoid T F h γ star C) ((piece_restricted_orbit_iff_native T F h γ star C _ _).mpr native)
  exact (congrArg (fun O : PieceRestrictedOrbitClass T F h γ star C => (⟨C,O⟩ : PieceOrbitSum T F h γ star)) hr).trans
    (piece_orbit_rep_at T F h γ star C K hk)

noncomputable def pieceOrbitDecompose : CurrentIntervalOrbitClass T F h (F.switchConfiguration T) → PieceOrbitSum T F h γ star :=
  Quotient.lift (pieceOrbitRepresentative T F h γ star) (fun _ _ hn => piece_orbit_rep_well_defined T F h γ star hn)

noncomputable def pieceOrbitReassemble : PieceOrbitSum T F h γ star → CurrentIntervalOrbitClass T F h (F.switchConfiguration T)
  | ⟨C,O⟩ => Quotient.lift (fun J : PieceFibre T F h γ star C => currentIntervalOrbitClass T F h (F.switchConfiguration T) J.val)
      (fun J K hn => (currentIntervalOrbitClass_eq_iff T F h (F.switchConfiguration T) J.val K.val).mpr
        ((piece_restricted_orbit_iff_native T F h γ star C J K).mp hn)) O

theorem piece_decomposition_left_inv (O : CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) :
    pieceOrbitReassemble T F h γ star (pieceOrbitDecompose T F h γ star O) = O := by
  induction O using Quotient.inductionOn with | h J => rfl

theorem piece_decomposition_right_inv (S : PieceOrbitSum T F h γ star) :
    pieceOrbitDecompose T F h γ star (pieceOrbitReassemble T F h γ star S) = S := by
  rcases S with ⟨C,O⟩
  induction O using Quotient.inductionOn with
  | h J => exact (piece_orbit_rep_at T F h γ star C J.val J.property).symm

noncomputable def pieceOrbitDecomposition : Bijection (CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) (PieceOrbitSum T F h γ star) where
  toFun := pieceOrbitDecompose T F h γ star
  invFun := pieceOrbitReassemble T F h γ star
  left_inv := piece_decomposition_left_inv T F h γ star
  right_inv := piece_decomposition_right_inv T F h γ star

theorem piece_decomposition_representative (J : Interval T F h) :
    (pieceOrbitDecomposition T F h γ star).toFun (currentIntervalOrbitClass T F h (F.switchConfiguration T) J) =
      pieceOrbitRepresentative T F h γ star J := rfl

noncomputable def affectedCurveToPieceComponent (C : F.AffectedComponents (F.switchConfiguration T)) : PieceComponent T F h γ :=
  finalToPieceComponent T F h γ star
    ((currentIntervalOrbitReconstructionBijection T F h (F.switchConfiguration T) (F.unchanged_off_set T)).invFun C)

theorem affected_curve_piece_representative (J : Interval T F h) :
    affectedCurveToPieceComponent T F h γ star
      ((currentIntervalOrbitReconstructionBijection T F h (F.switchConfiguration T) (F.unchanged_off_set T)).toFun
        (currentIntervalOrbitClass T F h (F.switchConfiguration T) J)) = pieceBlock T F h γ star J := by
  unfold affectedCurveToPieceComponent
  rw [Bijection.left_inv]
  rfl

theorem affected_curve_to_piece_surjective (C : PieceComponent T F h γ) :
    ∃ A : F.AffectedComponents (F.switchConfiguration T), affectedCurveToPieceComponent T F h γ star A = C := by
  obtain ⟨O,hO⟩ := final_to_piece_surjective T F h γ star C
  refine ⟨(currentIntervalOrbitReconstructionBijection T F h (F.switchConfiguration T) (F.unchanged_off_set T)).toFun O,?_⟩
  unfold affectedCurveToPieceComponent
  rw [Bijection.left_inv]
  exact hO

noncomputable def pieceAffectedCurveDecomposition : Bijection (F.AffectedComponents (F.switchConfiguration T)) (PieceOrbitSum T F h γ star) :=
  (currentIntervalOrbitReconstructionBijection T F h (F.switchConfiguration T) (F.unchanged_off_set T)).symm.trans
    (pieceOrbitDecomposition T F h γ star)

theorem piece_restriction_transfer (C : PieceComponent T F h γ) (J : PieceFibre T F h γ star C) :
    (pieceInteractionFibreBijection T F h γ star C).toFun ((pieceRestriction T F h γ star C).toFun J) =
      (interactionRestriction T F h (selfConfiguration T F h γ) (singleSelection T F h γ)
        ((pieceSiteComponentBijection T F h γ star).invFun C)).toFun
          ((pieceInteractionFibreBijection T F h γ star C).toFun J) := by
  apply Subtype.ext
  change currentSuccessor T F h (F.switchConfiguration T) J.val =
    currentSuccessor T F h (selectedConfiguration (selfConfiguration T F h γ) (singleSelection T F h γ)) J.val
  rw [self_then_single_configuration T F h γ star]

theorem piece_restriction_inverse_transfer (C : PieceComponent T F h γ) (J : PieceFibre T F h γ star C) :
    (pieceInteractionFibreBijection T F h γ star C).toFun ((pieceRestriction T F h γ star C).invFun J) =
      (interactionRestriction T F h (selfConfiguration T F h γ) (singleSelection T F h γ)
        ((pieceSiteComponentBijection T F h γ star).invFun C)).invFun
          ((pieceInteractionFibreBijection T F h γ star C).toFun J) := by
  apply Subtype.ext
  change currentPredecessor T F h (F.switchConfiguration T) J.val =
    currentPredecessor T F h (selectedConfiguration (selfConfiguration T F h γ) (singleSelection T F h γ)) J.val
  rw [self_then_single_configuration T F h γ star]

/-- An isolated piece has no physical Single-site endpoint in the base graph. -/
theorem isolated_piece_no_site_endpoint (P : GammaPiece T F h γ)
    (isolated : ∀ x : SingleSite T F h γ, sitePiece T F h γ x ≠ P)
    (x : SelectedSite (singleSelection T F h γ)) (b : Bool) :
    currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h x.val b) ≠ gammaPieceInSelf T F h γ P := by
  let y := selectedSingle T F h γ x
  cases b
  · change currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h y.val false) ≠ _
    rcases single_site_base_pair T F h γ y with hf | hz
    · rw [hf.1]
      exact fun eq => isolated y (self_piece_injective T F h γ eq)
    · rw [hz.2]
      exact Ne.symm (self_piece_companion_distinct T F h γ P _)
  · change currentIntervalOrbitClass T F h (selfConfiguration T F h γ) (siteInterval T F h y.val true) ≠ _
    rcases single_site_base_pair T F h γ y with hf | hz
    · rw [hf.2]
      exact Ne.symm (self_piece_companion_distinct T F h γ P _)
    · rw [hz.1]
      exact fun eq => isolated y (self_piece_injective T F h γ eq)

/-- A base native vertex disjoint from every selected site has a singleton incidence component. -/
theorem attachment_isolated_connected (U : Configuration) (A : SiteSelection F)
    (O : CurrentIntervalOrbitClass T F h U)
    (off : ∀ x : SelectedSite A, ∀ b, siteVertexOf T F h U A (x,b) ≠ O)
    (Q : CurrentIntervalOrbitClass T F h U) : SiteConnected T F h U A O Q ↔ Q = O := by
  constructor
  · intro hc
    induction hc with
    | refl => rfl
    | step _ hadj ih =>
      rcases hadj with ⟨x,⟨hp,_⟩ | ⟨hp,_⟩⟩
      · exact False.elim (off x false (hp.symm.trans ih))
      · exact False.elim (off x true (hp.symm.trans ih))
  · rintro rfl
    exact .refl _

theorem attachment_isolated_factor (U : Configuration) (A : SiteSelection F)
    (O : CurrentIntervalOrbitClass T F h U)
    (off : ∀ x : SelectedSite A, ∀ b, siteVertexOf T F h U A (x,b) ≠ O)
    (J : Interval T F h) (member : currentIntervalOrbitClass T F h U J = O) (x : SelectedSite A) :
    intervalEndSwitch T F h x.val J = J := by
  classical
  by_cases eq : intervalEndSwitch T F h x.val J = J
  · exact eq
  apply False.elim
  rcases (site_factor_support T F h x.val J).mp eq with he | he
  · exact off x false ((congrArg (currentIntervalOrbitClass T F h U) he).symm.trans member)
  · exact off x true ((congrArg (currentIntervalOrbitClass T F h U) he).symm.trans member)

theorem attachment_isolated_product (U : Configuration) (A : SiteSelection F)
    (O : CurrentIntervalOrbitClass T F h U)
    (off : ∀ x : SelectedSite A, ∀ b, siteVertexOf T F h U A (x,b) ≠ O)
    (J : Interval T F h) (member : currentIntervalOrbitClass T F h U J = O)
    (xs : List F.CellIn) (selected : ∀ x ∈ xs, x ∈ A.sites) :
    endSwitchProduct T F h (xs.map Subtype.val) J = J := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change endSwitchAt T F h x.val (endSwitchProduct T F h (xs.map Subtype.val) J) = J
    rw [ih (fun y hy => selected y (List.mem_cons_of_mem x hy)),end_switch_at_selected_cell]
    exact attachment_isolated_factor T F h U A O off J member ⟨x,selected x List.mem_cons_self⟩

theorem attachment_isolated_successor (U : Configuration) (A : SiteSelection F)
    (O : CurrentIntervalOrbitClass T F h U)
    (off : ∀ x : SelectedSite A, ∀ b, siteVertexOf T F h U A (x,b) ≠ O)
    (J : Interval T F h) (member : currentIntervalOrbitClass T F h U J = O) :
    currentSuccessor T F h (selectedConfiguration U A) J = currentSuccessor T F h U J := by
  rw [selectedConfiguration,selected_successor_factorisation,
    attachment_isolated_product T F h U A O off J member A.sites (fun _ hx => hx)]

theorem attachment_isolated_power (U : Configuration) (A : SiteSelection F)
    (O : CurrentIntervalOrbitClass T F h U)
    (off : ∀ x : SelectedSite A, ∀ b, siteVertexOf T F h U A (x,b) ≠ O)
    (J : Interval T F h) (member : currentIntervalOrbitClass T F h U J = O) (n : Nat) :
    currentIntervalPower T F h (selectedConfiguration U A) n J = currentIntervalPower T F h U n J := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [current_interval_power_succ,ih]
    apply attachment_isolated_successor T F h U A O off
    exact ((currentIntervalOrbitClass_eq_iff T F h U _ _).mpr ⟨0,n,rfl⟩).trans member

theorem attachment_isolated_native (U : Configuration) (A : SiteSelection F)
    (O : CurrentIntervalOrbitClass T F h U)
    (off : ∀ x : SelectedSite A, ∀ b, siteVertexOf T F h U A (x,b) ≠ O)
    (J K : Interval T F h) (member : currentIntervalOrbitClass T F h U J = O) :
    CurrentIntervalOrbit T F h (selectedConfiguration U A) J K ↔ currentIntervalOrbitClass T F h U K = O := by
  constructor
  · intro hn
    have blocks := interaction_native_containment T F h U A hn
    rw [block_eq_iff] at blocks
    rw [member] at blocks
    exact (attachment_isolated_connected T F h U A O off _).mp blocks
  · intro hk
    obtain ⟨m,n,he⟩ := (currentIntervalOrbitClass_eq_iff T F h U J K).mp (member.trans hk.symm)
    exact ⟨m,n,(attachment_isolated_power T F h U A O off J member m).trans
      (he.trans (attachment_isolated_power T F h U A O off K hk n).symm)⟩

theorem isolated_piece_successor (star : Star T F h γ) (P : GammaPiece T F h γ)
    (isolated : ∀ x : SingleSite T F h γ, sitePiece T F h γ x ≠ P)
    (J : Interval T F h) (member : currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J = gammaPieceInSelf T F h γ P) :
    currentSuccessor T F h (F.switchConfiguration T) J = currentSuccessor T F h (selfConfiguration T F h γ) J := by
  rw [← self_then_single_configuration T F h γ star]
  exact attachment_isolated_successor T F h (selfConfiguration T F h γ) (singleSelection T F h γ) _
    (isolated_piece_no_site_endpoint T F h γ P isolated) J member

/-- Exact membership, ruling out incoming mergers as well as splitting. -/
theorem isolated_piece_final_native (star : Star T F h γ) (P : GammaPiece T F h γ)
    (isolated : ∀ x : SingleSite T F h γ, sitePiece T F h γ x ≠ P)
    (J K : Interval T F h) (member : currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J = gammaPieceInSelf T F h γ P) :
    CurrentIntervalOrbit T F h (F.switchConfiguration T) J K ↔
      currentIntervalOrbitClass T F h (selfConfiguration T F h γ) K = gammaPieceInSelf T F h γ P := by
  rw [← self_then_single_configuration T F h γ star]
  exact attachment_isolated_native T F h (selfConfiguration T F h γ) (singleSelection T F h γ) _
    (isolated_piece_no_site_endpoint T F h γ P isolated) J K member

theorem isolated_piece_one_final_orbit (star : Star T F h γ) (P : GammaPiece T F h γ)
    (isolated : ∀ x : SingleSite T F h γ, sitePiece T F h γ x ≠ P) :
    ∃ O : CurrentIntervalOrbitClass T F h (F.switchConfiguration T),
      ∀ J : Interval T F h,
        currentIntervalOrbitClass T F h (F.switchConfiguration T) J = O ↔
          currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J = gammaPieceInSelf T F h γ P := by
  have represented : ∃ J : Interval T F h, currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J = gammaPieceInSelf T F h γ P := by
    induction gammaPieceInSelf T F h γ P using Quotient.inductionOn with | h J => exact ⟨J,rfl⟩
  obtain ⟨J,hJ⟩ := represented
  refine ⟨currentIntervalOrbitClass T F h (F.switchConfiguration T) J,fun K => ?_⟩
  rw [currentIntervalOrbitClass_eq_iff]
  constructor
  · intro hn
    exact (isolated_piece_final_native T F h γ star P isolated J K hJ).mp
      (current_interval_orbit_symm T F h (F.switchConfiguration T) hn)
  · intro hk
    exact current_interval_orbit_symm T F h (F.switchConfiguration T)
      ((isolated_piece_final_native T F h γ star P isolated J K hJ).mpr hk)

theorem isolated_piece_one_affected_curve (star : Star T F h γ) (P : GammaPiece T F h γ)
    (isolated : ∀ x : SingleSite T F h γ, sitePiece T F h γ x ≠ P) :
    ∃ C : F.AffectedComponents (F.switchConfiguration T), ∀ J : Interval T F h,
      (F.switchConfiguration T).curveComponent (F.global (intervalEnd T F h J).val) = C.val ↔
        currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J = gammaPieceInSelf T F h γ P := by
  obtain ⟨O,hO⟩ := isolated_piece_one_final_orbit T F h γ star P isolated
  let e := currentIntervalOrbitReconstructionBijection T F h (F.switchConfiguration T) (F.unchanged_off_set T)
  refine ⟨e.toFun O,fun J => ?_⟩
  rw [← current_reconstruction_class T F h (F.switchConfiguration T) (F.unchanged_off_set T) J]
  constructor
  · intro he
    exact (hO J).mp (bijection_injective e (Subtype.ext he))
  · intro hm
    exact congrArg (fun A : F.AffectedComponents (F.switchConfiguration T) => A.val) (congrArg e.toFun ((hO J).mpr hm))

theorem piece_block_isolated_iff (P : GammaPiece T F h γ)
    (isolated : ∀ x : SingleSite T F h γ, sitePiece T F h γ x ≠ P) (J : Interval T F h) :
    pieceBlock T F h γ star J = pieceComponent T F h γ P ↔
      currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J = gammaPieceInSelf T F h γ P := by
  have mapped := piece_site_component_at_piece T F h γ star P
  constructor
  · intro he
    have hb := bijection_injective (pieceSiteComponentBijection T F h γ star) (he.trans mapped.symm)
    have path : SiteConnected T F h (selfConfiguration T F h γ) (singleSelection T F h γ)
        (currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J) (gammaPieceInSelf T F h γ P) := Quotient.exact hb
    exact (attachment_isolated_connected T F h (selfConfiguration T F h γ) (singleSelection T F h γ) _
      (isolated_piece_no_site_endpoint T F h γ P isolated) _).mp (site_connected_symm _ _ _ _ _ path)
  · intro he
    change (pieceSiteComponentBijection T F h γ star).toFun
      (interactionComponent T F h (selfConfiguration T F h γ) (singleSelection T F h γ)
        (currentIntervalOrbitClass T F h (selfConfiguration T F h γ) J)) = _
    rw [he]
    exact mapped

/-- The entire isolated component fibre, not only a chosen label, has one final orbit. -/
theorem isolated_piece_unique_final_fibre (P : GammaPiece T F h γ)
    (isolated : ∀ x : SingleSite T F h γ, sitePiece T F h γ x ≠ P) :
    ∃ O : CurrentIntervalOrbitClass T F h (F.switchConfiguration T),
      finalToPieceComponent T F h γ star O = pieceComponent T F h γ P ∧
      ∀ Q, finalToPieceComponent T F h γ star Q = pieceComponent T F h γ P ↔ Q = O := by
  obtain ⟨O,hO⟩ := isolated_piece_one_final_orbit T F h γ star P isolated
  have iffQ : ∀ Q, finalToPieceComponent T F h γ star Q = pieceComponent T F h γ P ↔ Q = O := by
    intro Q
    induction Q using Quotient.inductionOn with
    | h J => exact (piece_block_isolated_iff T F h γ star P isolated J).trans (hO J).symm
  exact ⟨O,(iffQ O).mpr rfl,iffQ⟩

theorem isolated_piece_unique_affected_fibre (P : GammaPiece T F h γ)
    (isolated : ∀ x : SingleSite T F h γ, sitePiece T F h γ x ≠ P) :
    ∃ C : F.AffectedComponents (F.switchConfiguration T),
      affectedCurveToPieceComponent T F h γ star C = pieceComponent T F h γ P ∧
      ∀ A, affectedCurveToPieceComponent T F h γ star A = pieceComponent T F h γ P ↔ A = C := by
  obtain ⟨O,_,hO⟩ := isolated_piece_unique_final_fibre T F h γ star P isolated
  let e := currentIntervalOrbitReconstructionBijection T F h (F.switchConfiguration T) (F.unchanged_off_set T)
  have iffC : ∀ A, affectedCurveToPieceComponent T F h γ star A = pieceComponent T F h γ P ↔ A = e.toFun O := by
    intro A
    change finalToPieceComponent T F h γ star (e.invFun A) = _ ↔ _
    rw [hO]
    constructor
    · intro he
      exact (e.right_inv A).symm.trans (congrArg e.toFun he)
    · rintro rfl
      exact e.left_inv O
  exact ⟨e.toFun O,(iffC _).mpr rfl,iffC⟩

/-- Identity on interval representatives, transported only along a proved configuration equality. -/
def attachmentOrbitTransport (U V : Configuration) (equal : U = V) :
    Bijection (CurrentIntervalOrbitClass T F h U) (CurrentIntervalOrbitClass T F h V) := by
  cases equal
  exact ⟨id,id,fun _ => rfl,fun _ => rfl⟩

theorem attachment_orbit_transport_class (U V : Configuration) (equal : U = V) (J : Interval T F h) :
    (attachmentOrbitTransport T F h U V equal).toFun (currentIntervalOrbitClass T F h U J) =
      currentIntervalOrbitClass T F h V J := by cases equal; rfl

noncomputable def interactionPieceOrbitSumForward :
    InteractionOrbitSum T F h (selfConfiguration T F h γ) (singleSelection T F h γ) → PieceOrbitSum T F h γ star
  | ⟨C,O⟩ => Quotient.lift (fun J : InteractionFibre T F h (selfConfiguration T F h γ) (singleSelection T F h γ) C =>
        pieceOrbitRepresentative T F h γ star J.val)
      (fun J K hn => piece_orbit_rep_well_defined T F h γ star (by
        have native := (restricted_orbit_iff_native T F h (selfConfiguration T F h γ) (singleSelection T F h γ) C J K).mp hn
        rw [self_then_single_configuration T F h γ star] at native
        exact native)) O

noncomputable def interactionPieceOrbitSumBackward :
    PieceOrbitSum T F h γ star → InteractionOrbitSum T F h (selfConfiguration T F h γ) (singleSelection T F h γ)
  | ⟨C,O⟩ => Quotient.lift (fun J : PieceFibre T F h γ star C =>
        interactionOrbitRepresentative T F h (selfConfiguration T F h γ) (singleSelection T F h γ) J.val)
      (fun J K hn => interaction_orbit_rep_well_defined T F h (selfConfiguration T F h γ) (singleSelection T F h γ) (by
        have native := (piece_restricted_orbit_iff_native T F h γ star C J K).mp hn
        rw [← self_then_single_configuration T F h γ star] at native
        exact native)) O

theorem interaction_piece_sum_left_inv (S : InteractionOrbitSum T F h (selfConfiguration T F h γ) (singleSelection T F h γ)) :
    interactionPieceOrbitSumBackward T F h γ star (interactionPieceOrbitSumForward T F h γ star S) = S := by
  rcases S with ⟨C,O⟩
  induction O using Quotient.inductionOn with
  | h J => exact (interaction_orbit_rep_at T F h (selfConfiguration T F h γ) (singleSelection T F h γ) C J.val J.property).symm

theorem interaction_piece_sum_right_inv (S : PieceOrbitSum T F h γ star) :
    interactionPieceOrbitSumForward T F h γ star (interactionPieceOrbitSumBackward T F h γ star S) = S := by
  rcases S with ⟨C,O⟩
  induction O using Quotient.inductionOn with
  | h J => exact (piece_orbit_rep_at T F h γ star C J.val J.property).symm

noncomputable def interactionPieceOrbitSumBijection :
    Bijection (InteractionOrbitSum T F h (selfConfiguration T F h γ) (singleSelection T F h γ)) (PieceOrbitSum T F h γ star) where
  toFun := interactionPieceOrbitSumForward T F h γ star
  invFun := interactionPieceOrbitSumBackward T F h γ star
  left_inv := interaction_piece_sum_left_inv T F h γ star
  right_inv := interaction_piece_sum_right_inv T F h γ star

/-- The new decomposition agrees on every native class with the accepted D5b.3 decomposition. -/
theorem piece_decomposition_transfer
    (O : CurrentIntervalOrbitClass T F h (selectedConfiguration (selfConfiguration T F h γ) (singleSelection T F h γ))) :
    (pieceOrbitDecomposition T F h γ star).toFun
      ((attachmentOrbitTransport T F h _ _ (self_then_single_configuration T F h γ star)).toFun O) =
    (interactionPieceOrbitSumBijection T F h γ star).toFun
      ((interactionOrbitDecomposition T F h (selfConfiguration T F h γ) (singleSelection T F h γ)).toFun O) := by
  induction O using Quotient.inductionOn with
  | h J =>
    exact congrArg (pieceOrbitDecomposition T F h γ star).toFun
      (attachment_orbit_transport_class T F h _ _ (self_then_single_configuration T F h γ star) J)

end TurmiteLean.Phase3
