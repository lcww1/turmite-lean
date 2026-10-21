import TurmiteLean.Parity.Returns
import TurmiteLean.Parity.LapPreservation

/-!
# The directed period of an arbitrary curve

`Lap σ` (Itinerary.lean) is the minimal positive period of the directed Q-orbit of the AXIS EDGE. A traced
curve is generally not the origin curve, so the same construction is made here for an arbitrary base
half-edge `e₀` of an arbitrary tiling: `CurvePeriod T e₀` records a minimal positive period of
`T.curveGraph.power · e₀`; `exists_curvePeriod` derives one from the finiteness of the component of `e₀`
(`FinitePorts {q // T.CurveConnected e₀ q}`), and `exists_curvePeriod_at_return` from
`component_finite_of_finiteRotorSupport` at every actual return of a block-aligned start (finite rotor
support persists through the laps, `finiteRotorSupport_iter`). `FiniteOrigin` alone — finiteness of the
origin component — says nothing about another component, which is why the finite-support result is used.

Four objects stay distinct: half-edge representatives, physical edges (`cross` pairs), tile arcs (`internal`
pairs) and the directed entry-side states `T.curveGraph.power n e₀`. For an entry base half-edge the directed
states are entry half-edges (`TruchetOrientation.power_entry`), pairwise distinct within one period
(`CurvePeriod.injective`: no premature repetition), and they reach every entry half-edge of the component
within one period (`entry_iff`). The component splits into two Q-orbits (`connected_iff_two_orbits`): the
entry orbit, which is the traversal, and the exit orbit, which consists of the in-cell mates of the entry
half-edges — so every tile arc of the undirected curve is traversed through its entry side
(`halfEdge_covered`) and every cell of the curve is entered (`cell_covered`), each cell once per arc of the
curve it carries.
-/

namespace TurmiteLean.Parity
open Classical

/-- A minimal positive period of the directed Q-orbit of `e₀` in the tiling `T`. -/
structure CurvePeriod (T : Configuration) (e₀ : LatticeHalfEdge) where
  length : Nat
  positive : 0 < length
  period : T.curveGraph.power length e₀ = e₀
  minimal : ∀ m, m < length → ¬ (0 < m ∧ T.curveGraph.power m e₀ = e₀)

/-- A finite component has a minimal positive period. -/
theorem exists_curvePeriod (T : Configuration) (e₀ : LatticeHalfEdge)
    (hfin : FinitePorts {q : LatticeHalfEdge // T.CurveConnected e₀ q}) : Nonempty (CurvePeriod T e₀) := by
  obtain ⟨i, j, hij, he⟩ := finite_sequence_repeats hfin
    (fun n => ⟨T.curveGraph.power n e₀, T.curveGraph.connected_power e₀ n⟩)
  have he' : T.curveGraph.power i e₀ = T.curveGraph.power j e₀ := congrArg Subtype.val he
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hij)
  have hper : T.curveGraph.power k e₀ = e₀ := by
    apply T.curveGraph.power_injective i
    rw [hk, T.curveGraph.power_add] at he'
    exact he'.symm
  obtain ⟨l, ⟨hl, hp⟩, hmin⟩ :=
    exists_least_nat (fun n => 0 < n ∧ T.curveGraph.power n e₀ = e₀) ⟨k, by omega, hper⟩
  exact ⟨⟨l, hl, hp, hmin⟩⟩

/-- Every component is finite at every actual return of a block-aligned start. -/
theorem component_finite_at_return (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat)
    (p : LatticeHalfEdge) :
    FinitePorts {q : LatticeHalfEdge // (tiling (lapIter i σ₀)).CurveConnected p q} :=
  component_finite_of_finiteRotorSupport (finiteRotorSupport_iter i σ₀ hb.finiteRotorSupport) p

/-- Every base half-edge has a minimal positive period at every actual return. -/
theorem exists_curvePeriod_at_return (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat)
    (e₀ : LatticeHalfEdge) : Nonempty (CurvePeriod (tiling (lapIter i σ₀)) e₀) :=
  exists_curvePeriod _ e₀ (component_finite_at_return σ₀ hb i e₀)

namespace CurvePeriod
variable {T : Configuration} {e₀ : LatticeHalfEdge} (L : CurvePeriod T e₀)

theorem power_mod (n : Nat) : T.curveGraph.power n e₀ = T.curveGraph.power (n % L.length) e₀ :=
  T.curveGraph.power_mod_period L.period n

/-- No premature repetition: the directed states of one period are pairwise distinct. -/
theorem injective (i j : Nat) (hi : i < L.length) (hj : j < L.length)
    (h : T.curveGraph.power i e₀ = T.curveGraph.power j e₀) : i = j := by
  have := T.curveGraph.period_representatives_injective L.minimal (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) h
  exact congrArg Fin.val this

/-- The base recurs exactly at the multiples of the period. -/
theorem base_iff (n : Nat) : T.curveGraph.power n e₀ = e₀ ↔ n % L.length = 0 := by
  rw [L.power_mod n]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    exact L.minimal (n % L.length) (Nat.mod_lt _ L.positive) ⟨Nat.pos_of_ne_zero hne, h⟩
  · intro h
    rw [h]
    rfl

theorem not_base_of_lt (n : Nat) (h0 : 0 < n) (hn : n < L.length) : T.curveGraph.power n e₀ ≠ e₀ :=
  fun h => L.minimal n hn ⟨h0, h⟩

/-- Any positive period is at least the minimal one. -/
theorem length_le (m : Nat) (hm : 0 < m) (h : T.curveGraph.power m e₀ = e₀) : L.length ≤ m := by
  apply Classical.byContradiction
  intro hlt
  exact L.minimal m (by omega) ⟨hm, h⟩

/-- Entry-side coverage: for an entry base, an entry half-edge lies on the curve iff the directed traversal
reaches it within one period (the other Q-orbit consists of exit half-edges). -/
theorem entry_iff (he : TruchetOrientation.isEntry e₀ = true) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true) :
    T.CurveConnected e₀ q ↔ ∃ n, n < L.length ∧ T.curveGraph.power n e₀ = q := by
  constructor
  · intro h
    rcases (T.curveGraph.connected_iff_two_orbits e₀ q).mp h with ho | ho
    · obtain ⟨i, hi⟩ := (T.curveGraph.orbit_iff_period_representatives L.positive L.period q).mp ho
      exact ⟨i.val, i.isLt, hi⟩
    · exfalso
      obtain ⟨m, n, hmn⟩ := ho
      have hA : TruchetOrientation.isEntry (cross e₀) = false := by
        rw [TruchetOrientation.cross_entry, he]
        rfl
      have h1 : TruchetOrientation.isEntry (T.curveGraph.power m (cross e₀)) = false := by
        rw [TruchetOrientation.power_entry]
        exact hA
      have h2 : TruchetOrientation.isEntry (T.curveGraph.power n q) = true := by
        rw [TruchetOrientation.power_entry]
        exact hq
      have hmn' : T.curveGraph.power m (cross e₀) = T.curveGraph.power n q := hmn
      rw [hmn', h2] at h1
      cases h1
  · rintro ⟨n, _, rfl⟩
    exact T.curveGraph.connected_power e₀ n

/-- Every half-edge of the curve is a directed state (entry) or the in-cell mate of one (exit): the exit
orbit is covered through the tile arcs. -/
theorem halfEdge_covered (he : TruchetOrientation.isEntry e₀ = true) (q : LatticeHalfEdge)
    (h : T.CurveConnected e₀ q) :
    ∃ n, n < L.length ∧ (T.curveGraph.power n e₀ = q ∨ T.curveGraph.power n e₀ = T.internal q) := by
  by_cases hq : TruchetOrientation.isEntry q = true
  · obtain ⟨n, hn, hnq⟩ := (L.entry_iff he q hq).mp h
    exact ⟨n, hn, Or.inl hnq⟩
  · have hq' : TruchetOrientation.isEntry (T.internal q) = true := by
      rw [TruchetOrientation.internal_entry]
      cases hh : TruchetOrientation.isEntry q
      · rfl
      · exact absurd hh hq
    obtain ⟨n, hn, hnq⟩ := (L.entry_iff he (T.internal q) hq').mp h.repairing
    exact ⟨n, hn, Or.inr hnq⟩

/-- Every cell of the curve is entered by the directed traversal within one period. -/
theorem cell_covered (he : TruchetOrientation.isEntry e₀ = true) (w : Cell) (s : Side)
    (h : T.CurveConnected e₀ ⟨w, s⟩) : ∃ n, n < L.length ∧ (T.curveGraph.power n e₀).cell = w := by
  obtain ⟨n, hn, hq | hq⟩ := L.halfEdge_covered he ⟨w, s⟩ h
  · exact ⟨n, hn, by rw [hq]⟩
  · exact ⟨n, hn, by rw [hq]; rfl⟩

/-- The directed states are entry half-edges of the curve. -/
theorem power_entry_onCurve (he : TruchetOrientation.isEntry e₀ = true) (n : Nat) :
    TruchetOrientation.isEntry (T.curveGraph.power n e₀) = true ∧
      T.CurveConnected e₀ (T.curveGraph.power n e₀) :=
  ⟨by rw [TruchetOrientation.power_entry]; exact he, T.curveGraph.connected_power e₀ n⟩

end CurvePeriod

end TurmiteLean.Parity
