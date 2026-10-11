import TurmiteLean.FiniteCycles

namespace TurmiteLean.Examples

theorem finite_fin (n : Nat) : FinitePorts (Fin n) :=
  ⟨List.finRange n, by intro p; simp⟩

def sharedMatching : PerfectMatching (Fin 2) where
  mate p := if p = 0 then 1 else 0
  involutive := by decide
  fixedPointFree := by decide

def shared : AlternatingGraph (Fin 2) := ⟨sharedMatching, sharedMatching⟩

/-- Two parallel edges, one component, and two singleton Q-orbits. -/
theorem shared_edge_test :
    shared.edgeAt 0 .segment ≠ shared.edgeAt 0 .repairing ∧
    (∀ p q, shared.Connected p q) ∧
    (∀ p q, shared.Orbit p q ↔ p = q) := by
  refine ⟨shared.parallel_edges_distinct 0, ?_, ?_⟩
  · intro p q
    apply ((shared.shared_edge_two_singletons p rfl).2.2.1 q).mpr
    have h : ∀ p q : Fin 2, q = p ∨ q = shared.segment.mate p := by decide
    exact h p q
  · intro p q
    simpa [eq_comm] using (shared.shared_edge_two_singletons p rfl).2.2.2 q

def fourS : PerfectMatching (Fin 4) where
  mate p := if p = 0 then 1 else if p = 1 then 0 else if p = 2 then 3 else 2
  involutive := by decide
  fixedPointFree := by decide
def fourR : PerfectMatching (Fin 4) where
  mate p := if p = 0 then 3 else if p = 3 then 0 else if p = 1 then 2 else 1
  involutive := by decide
  fixedPointFree := by decide
def four : AlternatingGraph (Fin 4) := ⟨fourS, fourR⟩

theorem four_orbit_partition (p q : Fin 4) :
    four.Orbit p q ↔ p.val % 2 = q.val % 2 := by
  have periods : ∀ p : Fin 4, four.power 2 p = p := by decide
  have members : ∀ p q : Fin 4,
      (∃ i : Fin 2, four.power i.val p = q) ↔ p.val % 2 = q.val % 2 := by decide
  exact (four.orbit_iff_period_representatives (by decide) (periods p) q).trans (members p q)

/-- One four-port cycle; both Q-orbits have exact period two. -/
theorem four_cycle_test :
    (∀ p q, four.Connected p q) ∧
    (∀ p, four.power 2 p = p ∧ four.Q p ≠ p) ∧
    four.orbitClass 0 ≠ four.orbitClass 1 := by
  have cover : ∀ p q : Fin 4,
      p.val % 2 = q.val % 2 ∨ (four.segment.mate p).val % 2 = q.val % 2 := by decide
  refine ⟨?_, by decide, ?_⟩
  · intro p q
    rw [four.connected_iff_two_orbits, four_orbit_partition, four_orbit_partition]
    exact cover p q
  · intro h
    have h := (four_orbit_partition 0 1).mp ((four.orbitClass_eq_iff _ _).mp h)
    contradiction

def sixS : PerfectMatching (Fin 6) where
  mate p := if p = 0 then 1 else if p = 1 then 0 else if p = 2 then 3
    else if p = 3 then 2 else if p = 4 then 5 else 4
  involutive := by decide
  fixedPointFree := by decide
def sixR : PerfectMatching (Fin 6) where
  mate p := if p = 0 then 5 else if p = 5 then 0 else if p = 1 then 2
    else if p = 2 then 1 else if p = 3 then 4 else 3
  involutive := by decide
  fixedPointFree := by decide
def six : AlternatingGraph (Fin 6) := ⟨sixS, sixR⟩

theorem six_orbit_partition (p q : Fin 6) :
    six.Orbit p q ↔ p.val % 2 = q.val % 2 := by
  have periods : ∀ p : Fin 6, six.power 3 p = p := by decide
  have members : ∀ p q : Fin 6,
      (∃ i : Fin 3, six.power i.val p = q) ↔ p.val % 2 = q.val % 2 := by decide
  exact (six.orbit_iff_period_representatives (by decide) (periods p) q).trans (members p q)

/-- One six-port cycle; both Q-orbits have exact period three. -/
theorem six_cycle_test :
    (∀ p q, six.Connected p q) ∧
    (∀ p, six.power 3 p = p ∧ six.Q p ≠ p ∧ six.power 2 p ≠ p) ∧
    six.orbitClass 0 ≠ six.orbitClass 1 := by
  have cover : ∀ p q : Fin 6,
      p.val % 2 = q.val % 2 ∨ (six.segment.mate p).val % 2 = q.val % 2 := by decide
  refine ⟨?_, by decide, ?_⟩
  · intro p q
    rw [six.connected_iff_two_orbits, six_orbit_partition, six_orbit_partition]
    exact cover p q
  · intro h
    have h := (six_orbit_partition 0 1).mp ((six.orbitClass_eq_iff _ _).mp h)
    contradiction

def disconnectedR : PerfectMatching (Fin 6) where
  mate p := if p = 0 then 1 else if p = 1 then 0 else if p = 2 then 5
    else if p = 5 then 2 else if p = 3 then 4 else 3
  involutive := by decide
  fixedPointFree := by decide
def disconnected : AlternatingGraph (Fin 6) := ⟨sixS, disconnectedR⟩

def disconnectedOrbitLabel (p : Fin 6) : Fin 4 :=
  if p = 0 then 0 else if p = 1 then 1 else if p.val % 2 = 0 then 2 else 3
def disconnectedComponentLabel (p : Fin 6) : Fin 2 := if p.val < 2 then 0 else 1

theorem disconnected_orbit_partition (p q : Fin 6) :
    disconnected.Orbit p q ↔ disconnectedOrbitLabel p = disconnectedOrbitLabel q := by
  have periods : ∀ p : Fin 6, disconnected.power 2 p = p := by decide
  have members : ∀ p q : Fin 6, (∃ i : Fin 2, disconnected.power i.val p = q) ↔
      disconnectedOrbitLabel p = disconnectedOrbitLabel q := by decide
  exact (disconnected.orbit_iff_period_representatives (by decide) (periods p) q).trans
    (members p q)

theorem disconnected_component_partition (p q : Fin 6) :
    disconnected.Connected p q ↔ disconnectedComponentLabel p = disconnectedComponentLabel q := by
  have cover : ∀ p q : Fin 6,
      (disconnectedOrbitLabel p = disconnectedOrbitLabel q ∨
        disconnectedOrbitLabel (disconnected.segment.mate p) = disconnectedOrbitLabel q) ↔
      disconnectedComponentLabel p = disconnectedComponentLabel q := by decide
  rw [disconnected.connected_iff_two_orbits, disconnected_orbit_partition,
    disconnected_orbit_partition]
  exact cover p q

/-- The disconnected union has precisely {0,1} and {2,3,4,5} as components. -/
theorem disconnected_test :
    ¬ disconnected.Connected 0 2 ∧
    disconnected.Connected 2 5 ∧
    (∀ q, disconnected.Connected 0 q ↔ q = 0 ∨ q = 1) ∧
    (∀ q, disconnected.Connected 2 q ↔ 2 ≤ q.val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [disconnected_component_partition]; decide
  · rw [disconnected_component_partition]; decide
  · have h : ∀ q : Fin 6, disconnectedComponentLabel 0 = disconnectedComponentLabel q ↔
        q = 0 ∨ q = 1 := by decide
    intro q
    exact (disconnected_component_partition 0 q).trans (h q)
  · have h : ∀ q : Fin 6, disconnectedComponentLabel 2 = disconnectedComponentLabel q ↔
        2 ≤ q.val := by decide
    intro q
    exact (disconnected_component_partition 2 q).trans (h q)

/-- Turn a verified finite classification into an exact quotient bijection. -/
def quotientClassification {P : Type u} (s : Setoid P) (label : P → Fin n)
    (representative : Fin n → P)
    (classification : ∀ p q, s.r p q ↔ label p = label q)
    (repLabel : ∀ i, label (representative i) = i) : Bijection (Quotient s) (Fin n) where
  toFun := Quotient.lift label (fun p q h => (classification p q).mp h)
  invFun i := Quotient.mk _ (representative i)
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      apply (classification _ _).mpr
      exact repLabel (label p)
  right_inv := repLabel

/-- Exact component count 2, expressed as a bijection to Fin 2. -/
def disconnectedComponentBijection : Bijection disconnected.Component (Fin 2) :=
  quotientClassification disconnected.componentSetoid disconnectedComponentLabel
    (fun i => if i = 0 then 0 else 2) disconnected_component_partition (by decide)

/-- Exact orbit count 4, expressed as a bijection to Fin 4. -/
def disconnectedOrbitBijection : Bijection disconnected.OrbitClass (Fin 4) :=
  quotientClassification disconnected.orbitSetoid disconnectedOrbitLabel
    (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 3)
    disconnected_orbit_partition (by decide)

/-- Exact counts in the shared-edge example: one component, two orbits. -/
def sharedComponentBijection : Bijection shared.Component (Fin 1) :=
  quotientClassification shared.componentSetoid (fun _ => 0) (fun _ => 0)
    (fun p q => ⟨fun _ => rfl, fun _ => shared_edge_test.2.1 p q⟩) (by decide)

def sharedOrbitBijection : Bijection shared.OrbitClass (Fin 2) :=
  quotientClassification shared.orbitSetoid id id shared_edge_test.2.2 (by decide)

def parityLabel {n : Nat} (p : Fin n) : Fin 2 := ⟨p.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Exact counts in the four-cycle example: one component, two orbits. -/
def fourComponentBijection : Bijection four.Component (Fin 1) :=
  quotientClassification four.componentSetoid (fun _ => 0) (fun _ => 0)
    (fun p q => ⟨fun _ => rfl, fun _ => four_cycle_test.1 p q⟩) (by decide)

def fourOrbitBijection : Bijection four.OrbitClass (Fin 2) :=
  quotientClassification four.orbitSetoid parityLabel (fun i => if i = 0 then 0 else 1)
    (fun p q => (four_orbit_partition p q).trans
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩) (by decide)

/-- Exact counts in the six-cycle example: one component, two orbits. -/
def sixComponentBijection : Bijection six.Component (Fin 1) :=
  quotientClassification six.componentSetoid (fun _ => 0) (fun _ => 0)
    (fun p q => ⟨fun _ => rfl, fun _ => six_cycle_test.1 p q⟩) (by decide)

def sixOrbitBijection : Bijection six.OrbitClass (Fin 2) :=
  quotientClassification six.orbitSetoid parityLabel (fun i => if i = 0 then 0 else 1)
    (fun p q => (six_orbit_partition p q).trans
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩) (by decide)

/-- Explicit finite-cycle existence for all four requested examples. -/
theorem finite_cycle_examples :
    Nonempty (shared.AlternatingCycle 0) ∧
    Nonempty (four.AlternatingCycle 0) ∧
    Nonempty (six.AlternatingCycle 0) ∧
    Nonempty (disconnected.AlternatingCycle 2) :=
  ⟨shared.component_alternating_cycle (finite_fin 2) 0,
   four.component_alternating_cycle (finite_fin 4) 0,
   six.component_alternating_cycle (finite_fin 6) 0,
   disconnected.component_alternating_cycle (finite_fin 6) 2⟩

end TurmiteLean.Examples
