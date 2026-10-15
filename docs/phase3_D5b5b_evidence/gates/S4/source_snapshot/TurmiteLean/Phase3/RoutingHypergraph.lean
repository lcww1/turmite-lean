import TurmiteLean.Phase3.LocalIncidence

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing

abbrev RouteVertex (T : Configuration) (F : ExchangedCells) (h : Terminates T F) := Interval T F h
abbrev RouteEdge (U : Configuration) (F : ExchangedCells) := (localMatching U F).Edge
abbrev RouteDart (F : ExchangedCells) := F.Port

noncomputable def routeVertexOf (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (p : RouteDart F) : RouteVertex T F h := (matching T F h).edge p

def routeEdgeOf (U : Configuration) (F : ExchangedCells) (p : RouteDart F) : RouteEdge U F :=
  (localMatching U F).edge p

/-- A physical dart retains both of its incidence labels. -/
def RouteIncidence (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (J : RouteVertex T F h) (a : RouteEdge U F) : Prop :=
  ∃ p : RouteDart F, routeVertexOf T F h p = J ∧ routeEdgeOf U F p = a

/-- Normalize a physical local edge by its entry flag, independently of interval routing. -/
def routeNormalize (U : Configuration) (F : ExchangedCells) (p : F.Port) : F.Port :=
  if entryFlag F p = true then p else (localMatching U F).mate p

theorem route_normalize_entry (U : Configuration) (F : ExchangedCells) (p : F.Port) :
    IsEntry F (routeNormalize U F p) := by
  cases he : entryFlag F p <;> simp [IsEntry, routeNormalize, he, old_pairing_flip]

theorem route_normalize_mate (U : Configuration) (F : ExchangedCells) (p : F.Port) :
    routeNormalize U F ((localMatching U F).mate p) = routeNormalize U F p := by
  cases he : entryFlag F p <;>
    simp [routeNormalize, he, old_pairing_flip, (localMatching U F).involutive]

def routeEdgeEntry (U : Configuration) (F : ExchangedCells) : RouteEdge U F → EntryPort F :=
  Quotient.lift (fun p => (⟨routeNormalize U F p, route_normalize_entry U F p⟩ : EntryPort F)) (by
    intro p q hpq
    apply Subtype.ext
    rcases hpq with he | he
    · exact congrArg (routeNormalize U F) he
    · subst q
      exact (route_normalize_mate U F p).symm)

def routeEdgeExit (U : Configuration) (F : ExchangedCells) (a : RouteEdge U F) : ExitPort F :=
  currentEntryToExit U F (routeEdgeEntry U F a)

theorem route_edge_entry_at_entry (U : Configuration) (F : ExchangedCells) (p : EntryPort F) :
    routeEdgeEntry U F (routeEdgeOf U F p.val) = p := by
  apply Subtype.ext
  change routeNormalize U F p.val = p.val
  simp [routeNormalize, show entryFlag F p.val = true from p.property]

theorem route_edge_entry_edge (U : Configuration) (F : ExchangedCells) (a : RouteEdge U F) :
    routeEdgeOf U F (routeEdgeEntry U F a).val = a := by
  induction a using Quotient.inductionOn with
  | h p =>
    change (localMatching U F).edge (routeNormalize U F p) = (localMatching U F).edge p
    cases he : entryFlag F p <;> simp [routeNormalize, he, (localMatching U F).edge_mate]

def routeEdgeEntryBijection (U : Configuration) (F : ExchangedCells) :
    Bijection (RouteEdge U F) (EntryPort F) where
  toFun := routeEdgeEntry U F
  invFun p := routeEdgeOf U F p.val
  left_inv := route_edge_entry_edge U F
  right_inv := route_edge_entry_at_entry U F

theorem route_edge_exit_edge (U : Configuration) (F : ExchangedCells) (a : RouteEdge U F) :
    routeEdgeOf U F (routeEdgeExit U F a).val = a :=
  ((localMatching U F).edge_mate _).trans (route_edge_entry_edge U F a)

theorem route_edge_darts_distinct (U : Configuration) (F : ExchangedCells) (a : RouteEdge U F) :
    (routeEdgeExit U F a).val ≠ (routeEdgeEntry U F a).val :=
  (localMatching U F).fixedPointFree _

theorem route_edge_darts_exact (U : Configuration) (F : ExchangedCells)
    (a : RouteEdge U F) (p : F.Port) : routeEdgeOf U F p = a ↔
      p = (routeEdgeEntry U F a).val ∨ p = (routeEdgeExit U F a).val := by
  constructor
  · intro he
    have hp := ((localMatching U F).edge_eq_iff _ _).mp ((route_edge_entry_edge U F a).trans he.symm)
    exact hp.elim (fun hp => Or.inl hp.symm) (fun hp => Or.inr hp.symm)
  · rintro (rfl | rfl)
    · exact route_edge_entry_edge U F a
    · exact route_edge_exit_edge U F a

theorem route_edge_entry_unique (U : Configuration) (F : ExchangedCells)
    (a : RouteEdge U F) (p : EntryPort F) (hp : routeEdgeOf U F p.val = a) :
    p = routeEdgeEntry U F a :=
  (route_edge_entry_at_entry U F p).symm.trans (congrArg (routeEdgeEntry U F) hp)

theorem route_edge_exit_unique (U : Configuration) (F : ExchangedCells)
    (a : RouteEdge U F) (p : ExitPort F) (hp : routeEdgeOf U F p.val = a) :
    p = routeEdgeExit U F a := by
  rcases (route_edge_darts_exact U F a p.val).mp hp with he | he
  · have bad := p.property
    change entryFlag F p.val = false at bad
    rw [he, show entryFlag F (routeEdgeEntry U F a).val = true from (routeEdgeEntry U F a).property] at bad
    cases bad
  · exact Subtype.ext he

theorem route_edge_cardinality (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) : HasCardinality (RouteEdge U F) (2 * F.size) := by
  obtain ⟨e⟩ := entry_port_cardinality T F h
  exact ⟨(routeEdgeEntryBijection U F).trans e⟩

theorem route_vertex_cardinality (T : Configuration) (F : ExchangedCells) (h : Terminates T F) :
    HasCardinality (RouteVertex T F h) (2 * F.size) := segment_edge_cardinality T F h

theorem route_dart_cardinality (F : ExchangedCells) : HasCardinality (RouteDart F) (4 * F.size) :=
  F.port_cardinality

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (U : Configuration)

theorem route_vertex_endpoints (J : RouteVertex T F h) :
    routeVertexOf T F h (intervalEnd T F h J).val = J ∧
      routeVertexOf T F h (intervalStart T F h J).val = J ∧
      (intervalStart T F h J).val ≠ (intervalEnd T F h J).val :=
  ⟨interval_end_edge T F h J, interval_start_edge T F h J, interval_endpoints_distinct T F h J⟩

theorem route_edge_incidences (a : RouteEdge U F) :
    RouteIncidence T F h U (routeVertexOf T F h (routeEdgeEntry U F a).val) a ∧
      RouteIncidence T F h U (routeVertexOf T F h (routeEdgeExit U F a).val) a :=
  ⟨⟨_, rfl, route_edge_entry_edge U F a⟩, ⟨_, rfl, route_edge_exit_edge U F a⟩⟩

/-- Physical adjacency uses only a local matching edge and its two darts. -/
def RouteAdjacent (A B : RouteVertex T F h) : Prop :=
  ∃ p : RouteDart F, routeVertexOf T F h p = A ∧
    routeVertexOf T F h ((localMatching U F).mate p) = B

theorem route_adjacent_symm {A B : RouteVertex T F h} :
    RouteAdjacent T F h U A B → RouteAdjacent T F h U B A := by
  rintro ⟨p,ha,hb⟩
  exact ⟨(localMatching U F).mate p, hb, by rw [(localMatching U F).involutive]; exact ha⟩

theorem route_adjacent_iff_physical_edge (A B : RouteVertex T F h) :
    RouteAdjacent T F h U A B ↔ ∃ a : RouteEdge U F, ∃ p q : RouteDart F,
      p ≠ q ∧ routeEdgeOf U F p = a ∧ routeEdgeOf U F q = a ∧
      routeVertexOf T F h p = A ∧ routeVertexOf T F h q = B := by
  constructor
  · rintro ⟨p,ha,hb⟩
    exact ⟨routeEdgeOf U F p, p, (localMatching U F).mate p,
      Ne.symm ((localMatching U F).fixedPointFree p), rfl, (localMatching U F).edge_mate p, ha, hb⟩
  · rintro ⟨a,p,q,hd,hp,hq,ha,hb⟩
    rcases ((localMatching U F).edge_eq_iff p q).mp (hp.trans hq.symm) with he | he
    · exact False.elim (hd he)
    · exact ⟨p,ha,by rw [he]; exact hb⟩

/-- Independent finite-walk closure: no successor, iterate or orbit occurs here. -/
inductive RouteConnected : RouteVertex T F h → RouteVertex T F h → Prop where
  | refl (A) : RouteConnected A A
  | step {A B C} : RouteConnected A B → RouteAdjacent T F h U B C → RouteConnected A C

theorem route_connected_refl (A : RouteVertex T F h) : RouteConnected T F h U A A := .refl A

theorem route_connected_trans {A B C : RouteVertex T F h} :
    RouteConnected T F h U A B → RouteConnected T F h U B C → RouteConnected T F h U A C := by
  intro hab hbc
  induction hbc with
  | refl => exact hab
  | step _ hadj ih => exact .step ih hadj

theorem route_connected_symm {A B : RouteVertex T F h} :
    RouteConnected T F h U A B → RouteConnected T F h U B A := by
  intro hab
  induction hab with
  | refl => exact .refl _
  | step _ hadj ih =>
    exact route_connected_trans T F h U (.step (.refl _) (route_adjacent_symm T F h U hadj)) ih

def routeSetoid : Setoid (RouteVertex T F h) where
  r := RouteConnected T F h U
  iseqv := ⟨route_connected_refl T F h U, route_connected_symm T F h U, route_connected_trans T F h U⟩

def RouteComponent := Quotient (routeSetoid T F h U)
def routeComponent (J : RouteVertex T F h) : RouteComponent T F h U := Quotient.mk _ J

theorem route_component_eq_iff (A B : RouteVertex T F h) :
    routeComponent T F h U A = routeComponent T F h U B ↔ RouteConnected T F h U A B :=
  ⟨Quotient.exact, fun hc => Quotient.sound (s := routeSetoid T F h U) hc⟩

/-- The unique entry orients an actual local edge in the physical successor direction. -/
theorem route_entry_edge_successor (p : EntryPort F) :
    currentSuccessor T F h U (routeVertexOf T F h p.val) =
      routeVertexOf T F h ((localMatching U F).mate p.val) := by
  rw [current_successor_formula]
  change (matching T F h).edge ((localMatching U F).mate
    (intervalEntry T F h (intervalOfEntry T F h p)).val) = _
  rw [intervalEntry_of_entry]
  rfl

theorem route_physical_edge_native (p : RouteDart F) :
    CurrentIntervalOrbit T F h U (routeVertexOf T F h p)
      (routeVertexOf T F h ((localMatching U F).mate p)) := by
  rcases entry_or_exit F p with hp | hp
  · exact ⟨1,0,route_entry_edge_successor T F h U ⟨p,hp⟩⟩
  · have he : IsEntry F ((localMatching U F).mate p) := by
      change entryFlag F ((localMatching U F).mate p) = true
      rw [old_pairing_flip, hp]; rfl
    have ho : CurrentIntervalOrbit T F h U (routeVertexOf T F h ((localMatching U F).mate p))
        (routeVertexOf T F h p) := by
      have hr := route_entry_edge_successor T F h U ⟨(localMatching U F).mate p,he⟩
      rw [(localMatching U F).involutive] at hr
      exact ⟨1,0,hr⟩
    exact current_interval_orbit_symm T F h U ho

theorem route_adjacent_native {A B : RouteVertex T F h} :
    RouteAdjacent T F h U A B → CurrentIntervalOrbit T F h U A B := by
  rintro ⟨p,rfl,rfl⟩
  exact route_physical_edge_native T F h U p

theorem route_connected_native {A B : RouteVertex T F h} :
    RouteConnected T F h U A B → CurrentIntervalOrbit T F h U A B := by
  intro hc
  induction hc with
  | refl => exact current_interval_orbit_refl T F h U _
  | step _ hadj ih => exact current_interval_orbit_trans T F h U ih (route_adjacent_native T F h U hadj)

/-- Every successor step has the actual local edge at the interval's entry as witness. -/
theorem route_successor_adjacent (J : RouteVertex T F h) :
    RouteAdjacent T F h U J (currentSuccessor T F h U J) :=
  ⟨(intervalEnd T F h J).val, interval_end_edge T F h J, (current_successor_formula T F h U J).symm⟩

theorem route_power_connected (n : Nat) (J : RouteVertex T F h) :
    RouteConnected T F h U J (currentIntervalPower T F h U n J) := by
  induction n with
  | zero => exact .refl J
  | succ n ih => exact .step ih (route_successor_adjacent T F h U _)

theorem route_native_connected {A B : RouteVertex T F h} :
    CurrentIntervalOrbit T F h U A B → RouteConnected T F h U A B := by
  rintro ⟨m,n,he⟩
  have ha := route_power_connected T F h U m A
  have hb := route_power_connected T F h U n B
  rw [he] at ha
  exact route_connected_trans T F h U ha (route_connected_symm T F h U hb)

theorem route_connected_iff_native (A B : RouteVertex T F h) :
    RouteConnected T F h U A B ↔ CurrentIntervalOrbit T F h U A B :=
  ⟨route_connected_native T F h U, route_native_connected T F h U⟩

noncomputable def routeToOrbit : RouteComponent T F h U → CurrentIntervalOrbitClass T F h U :=
  Quotient.lift (currentIntervalOrbitClass T F h U) (fun A B hc =>
    (currentIntervalOrbitClass_eq_iff T F h U A B).mpr (route_connected_native T F h U hc))

noncomputable def orbitToRoute : CurrentIntervalOrbitClass T F h U → RouteComponent T F h U :=
  Quotient.lift (routeComponent T F h U) (fun A B ho =>
    (route_component_eq_iff T F h U A B).mpr (route_native_connected T F h U ho))

theorem route_to_orbit_class (J : RouteVertex T F h) :
    routeToOrbit T F h U (routeComponent T F h U J) = currentIntervalOrbitClass T F h U J := rfl

theorem orbit_to_route_class (J : RouteVertex T F h) :
    orbitToRoute T F h U (currentIntervalOrbitClass T F h U J) = routeComponent T F h U J := rfl

theorem route_orbit_left_inv (C : RouteComponent T F h U) :
    orbitToRoute T F h U (routeToOrbit T F h U C) = C := by
  induction C using Quotient.inductionOn with
  | h J => rfl

theorem route_orbit_right_inv (O : CurrentIntervalOrbitClass T F h U) :
    routeToOrbit T F h U (orbitToRoute T F h U O) = O := by
  induction O using Quotient.inductionOn with
  | h J => rfl

noncomputable def routeOrbitBijection :
    Bijection (RouteComponent T F h U) (CurrentIntervalOrbitClass T F h U) where
  toFun := routeToOrbit T F h U
  invFun := orbitToRoute T F h U
  left_inv := route_orbit_left_inv T F h U
  right_inv := route_orbit_right_inv T F h U

theorem route_orbit_representative (J : RouteVertex T F h) :
    (routeOrbitBijection T F h U).toFun (routeComponent T F h U J) =
      currentIntervalOrbitClass T F h U J := rfl

/-- Only this physical curve bridge needs outside-F agreement. -/
noncomputable def routeAffectedBijection (agree : AgreeOutside T U F) :
    Bijection (RouteComponent T F h U) (F.AffectedComponents U) :=
  (routeOrbitBijection T F h U).trans (currentIntervalOrbitReconstructionBijection T F h U agree)

theorem route_affected_native_class (agree : AgreeOutside T U F) (J : RouteVertex T F h) :
    (routeAffectedBijection T F h U agree).toFun (routeComponent T F h U J) =
      (currentIntervalOrbitReconstructionBijection T F h U agree).toFun (currentIntervalOrbitClass T F h U J) := rfl

theorem route_affected_representative (agree : AgreeOutside T U F) (J : RouteVertex T F h) :
    ((routeAffectedBijection T F h U agree).toFun (routeComponent T F h U J)).val =
      U.curveComponent (F.global (intervalEnd T F h J).val) := current_reconstruction_class T F h U agree J

end TurmiteLean.Phase3
