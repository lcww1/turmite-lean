import TurmiteLean.Parity.AxisHistory
import TurmiteLean.Parity.CurvePeriod

/-!
# Axis incidence, the finite-curve crossing lemma, and the geometric bridge

**Incidence.** `MeetsLine T p` says the curve component of p in the configuration T meets the mirror line:
some half-edge q curve-connected to p has its midpoint on the line (`OnMirrorLine q`). It is a statement
about the frozen tiling alone — no history and no parity — and it depends only on the component
(`meetsLine_iff_of_connected`). This is THEOREM-ADDENDUM-3-DRAFT.md §3.1's "K meets ℓ" in the discrete
model: a frozen curve meets ℓ exactly when one of its arcs has an endpoint — an edge midpoint, here the
midpoint of one of the component's half-edges — on ℓ; the arcs of a frozen curve are the local tile arcs of
the cells it passes, and ℓ meets a closed cell only along its north or south edge (Step 1), so an arc of a
cell in row −1 or 0 whose endpoints avoid that edge does not meet ℓ: lying in such a row is insufficient,
the arc must END on the line. The four notions stay apart: a half-edge representative, the physical edge
(its `cross`-pair), the local arc (its `internal`-pair) and the entry representative. When an axis half-edge
is normalised its PHYSICAL-EDGE entry representative is used (`physEntry`, which is p or `cross p`;
`physEntry_axisHalfEdge`), never the other endpoint of its local arc.

**The finite-curve crossing lemma** (`meetsLine_northward`): for an arbitrary configuration and a finite
directed curve period with an entry base, a component meeting the line contains a NORTHWARD axis crossing —
an itinerary element `axisHalfEdge k` with k even. Proof, discrete and finite: the on-line half-edge's
physical-edge entry representative is on the component, hence an itinerary element `power n e₀` within one
period (`CurvePeriod.entry_iff`, coverage — this handles an exit representative). If its column is even it
is the witness. Otherwise it is the partner of an odd-column axis edge: a landing in row −1 from row 0
(`above_before_south_landing`, from `aboveLine_step`), i.e. a southward crossing at an index m ∈ [1, L]
(index L standing in for index 0, the period closing at e₀). A closed traversal returns to its starting
side: if the base is above the line the walk is below at m and above at L, if below it is below at 0 and
above at m − 1; either way a step from below to above occurs (`exists_northward_landing`, a discrete
intermediate-value induction), and `step_northward` identifies its landing half-edge as the south half-edge
of a row-0 cell — `axisHalfEdge k` — whose column is even because an itinerary element is an entry half-edge.
No northward witness, alternation certificate or planar/Jordan theorem is assumed, and no
exactly-two-crossings statement for an arbitrary component is used.

**Column zero.** On a component not containing the axis edge, a northward witness has nonzero column
(`axis_witness_nonzero`): `axisHalfEdge 0 = axisEdge`, and sharing the distinguished physical edge would put
the component on the origin curve. **The bridge** (`nonorigin_bridge`): a finite non-origin component
meeting the mirror line contains `axisHalfEdge k` for some even k ≠ 0 — a static geometric statement about
a tiling with a period witness, distinct from the actual-history theorem of `AxisZero.lean`.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Incidence -/

/-- The component of p meets the mirror line: some curve-connected half-edge has its midpoint on the line. -/
def MeetsLine (T : Configuration) (p : LatticeHalfEdge) : Prop :=
  ∃ q, T.CurveConnected p q ∧ OnMirrorLine q

/-- Independence from the representative. -/
theorem meetsLine_iff_of_connected (T : Configuration) {p p' : LatticeHalfEdge} (h : T.CurveConnected p p') :
    MeetsLine T p ↔ MeetsLine T p' := by
  constructor
  · rintro ⟨q, hq, hl⟩
    exact ⟨q, T.curveGraph.connected_trans (T.curveGraph.connected_symm h) hq, hl⟩
  · rintro ⟨q, hq, hl⟩
    exact ⟨q, T.curveGraph.connected_trans h hq, hl⟩

theorem meetsLine_of_onLine (T : Configuration) (p : LatticeHalfEdge) (h : OnMirrorLine p) : MeetsLine T p :=
  ⟨p, .refl _, h⟩

theorem meetsLine_of_mem (T : Configuration) {p q : LatticeHalfEdge} (h : T.CurveConnected p q)
    (hq : OnMirrorLine q) : MeetsLine T p :=
  ⟨q, h, hq⟩

/-- The origin component meets the line (the axis edge is on it). -/
theorem origin_meetsLine (σ : SymbolField) : MeetsLine (tiling σ) axisEdge :=
  meetsLine_of_onLine _ _ onMirrorLine_axisEdge

/-! ## The physical-edge entry representative -/

/-- The entry representative of p's physical edge: p itself, or its cross-partner. -/
def physEntry (p : LatticeHalfEdge) : LatticeHalfEdge :=
  if TruchetOrientation.isEntry p = true then p else cross p

theorem physEntry_of_entry (p : LatticeHalfEdge) (h : TruchetOrientation.isEntry p = true) : physEntry p = p := by
  simp only [physEntry, h, ↓reduceIte]

theorem physEntry_of_exit (p : LatticeHalfEdge) (h : TruchetOrientation.isEntry p = false) : physEntry p = cross p := by
  simp only [physEntry, h, Bool.false_eq_true, ↓reduceIte]

theorem isEntry_physEntry (p : LatticeHalfEdge) : TruchetOrientation.isEntry (physEntry p) = true := by
  cases h : TruchetOrientation.isEntry p
  · rw [physEntry_of_exit p h, TruchetOrientation.cross_entry, h]
    rfl
  · rw [physEntry_of_entry p h]
    exact h

/-- The entry representative lies on the same curve (the external matching). -/
theorem connected_physEntry (T : Configuration) (p : LatticeHalfEdge) : T.CurveConnected p (physEntry p) := by
  cases h : TruchetOrientation.isEntry p
  · rw [physEntry_of_exit p h]
    exact (AlternatingGraph.Connected.refl (G := T.curveGraph) _).segment
  · rw [physEntry_of_entry p h]
    exact .refl _

theorem midpoint_physEntry (p : LatticeHalfEdge) : midpoint (physEntry p) = midpoint p := by
  cases h : TruchetOrientation.isEntry p
  · rw [physEntry_of_exit p h, cross_midpoint]
  · rw [physEntry_of_entry p h]

theorem onMirrorLine_physEntry (p : LatticeHalfEdge) : OnMirrorLine (physEntry p) ↔ OnMirrorLine p := by
  unfold OnMirrorLine
  rw [midpoint_physEntry]

/-- Normalising an axis half-edge gives the axis entry representative — the other representative of the SAME
physical edge, never another endpoint of its local arc. -/
theorem physEntry_axisHalfEdge (k : Int) : physEntry (axisHalfEdge k) = axisEntry k := by
  by_cases hk : k % 2 = 0
  · rw [axisEntry_even k hk, physEntry_of_entry _ ((isEntry_axisHalfEdge_iff k).mpr hk)]
  · have h : TruchetOrientation.isEntry (axisHalfEdge k) = false := by
      cases hh : TruchetOrientation.isEntry (axisHalfEdge k)
      · rfl
      · exact absurd ((isEntry_axisHalfEdge_iff k).mp hh) hk
    rw [axisEntry_odd k (by omega), physEntry_of_exit _ h]

theorem physEntry_cross_axisHalfEdge (k : Int) : physEntry (cross (axisHalfEdge k)) = axisEntry k := by
  by_cases hk : k % 2 = 0
  · have h : TruchetOrientation.isEntry (cross (axisHalfEdge k)) = false := by
      cases hh : TruchetOrientation.isEntry (cross (axisHalfEdge k))
      · rfl
      · exact absurd ((isEntry_cross_axisHalfEdge_iff k).mp hh) (by omega)
    rw [axisEntry_even k hk, physEntry_of_exit _ h, cross_involutive]
  · rw [axisEntry_odd k (by omega), physEntry_of_entry _ ((isEntry_cross_axisHalfEdge_iff k).mpr (by omega))]

/-! ## Landings on the line -/

/-- A landing on the partner of an axis edge (row −1, side north) came from above the line. -/
theorem above_before_south_landing (T : Configuration) (p : LatticeHalfEdge) (k : Int)
    (h : T.curveGraph.Q p = cross (axisHalfEdge k)) : AboveLine p := by
  have hs := aboveLine_step T p
  rw [h] at hs
  have h1 : ¬ AboveLine (cross (axisHalfEdge k)) := by
    rw [cross_axisHalfEdge]
    show ¬ (0 ≤ (-1 : Int))
    omega
  have h2 : OnMirrorLine (cross (axisHalfEdge k)) := onMirrorLine_cross_axisHalfEdge k
  apply Classical.byContradiction
  intro hp
  exact h1 (hs.mpr ⟨fun hpp => absurd hpp hp, fun hn => absurd h2 hn⟩)

/-- **Discrete intermediate value**: a traversal that is below the line at index a and above it at index
a + d makes a step from below to above in between. -/
theorem exists_northward_landing (T : Configuration) (e₀ : LatticeHalfEdge) : ∀ (a d : Nat),
    ¬ AboveLine (T.curveGraph.power a e₀) → AboveLine (T.curveGraph.power (a + d) e₀) →
    ∃ j, a ≤ j ∧ j + 1 ≤ a + d ∧ ¬ AboveLine (T.curveGraph.power j e₀) ∧ AboveLine (T.curveGraph.power (j + 1) e₀)
  | _, 0, hb, ha => absurd ha hb
  | a, d + 1, hb, ha => by
    by_cases h : AboveLine (T.curveGraph.power (a + d) e₀)
    · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := exists_northward_landing T e₀ a d hb h
      exact ⟨j, hj1, by omega, hj3, hj4⟩
    · exact ⟨a + d, by omega, by omega, h, ha⟩

/-- A step from below to above lands on an axis edge of even column. -/
theorem northward_landing_axis (T : Configuration) (e₀ : LatticeHalfEdge)
    (he : TruchetOrientation.isEntry e₀ = true) (j : Nat) (hb : ¬ AboveLine (T.curveGraph.power j e₀))
    (ha : AboveLine (T.curveGraph.power (j + 1) e₀)) :
    ∃ k, k % 2 = 0 ∧ T.curveGraph.power (j + 1) e₀ = axisHalfEdge k := by
  obtain ⟨_, hrow, hside, _⟩ := step_northward T (T.curveGraph.power j e₀) hb ha
  have heq : T.curveGraph.power (j + 1) e₀ = axisHalfEdge (T.curveGraph.power (j + 1) e₀).cell.1 := by
    apply halfEdge_eq_of
    · apply Prod.ext
      · rfl
      · exact hrow
    · exact hside
  refine ⟨_, ?_, heq⟩
  have hent := TruchetOrientation.power_entry T (j + 1) e₀
  rw [he, heq] at hent
  exact (isEntry_axisHalfEdge_iff _).mp hent

/-! ## The finite-curve crossing lemma -/

/-- **A finite component meeting the line contains a northward axis crossing**: an itinerary element
`axisHalfEdge k` with k even, within one period. -/
theorem meetsLine_northward (T : Configuration) (e₀ : LatticeHalfEdge)
    (he : TruchetOrientation.isEntry e₀ = true) (L : CurvePeriod T e₀) (hmeet : MeetsLine T e₀) :
    ∃ k, k % 2 = 0 ∧ ∃ n, n ≤ L.length ∧ T.curveGraph.power n e₀ = axisHalfEdge k := by
  obtain ⟨q, hq, hl⟩ := hmeet
  obtain ⟨k₀, hk⟩ := (onMirrorLine_iff q).mp hl
  -- the physical edge's entry representative is on the component
  have hconnE : T.CurveConnected e₀ (physEntry q) :=
    T.curveGraph.connected_trans hq (connected_physEntry T q)
  have hpe : physEntry q = axisEntry k₀ := by
    rcases hk with h | h
    · rw [h, physEntry_axisHalfEdge]
    · rw [h, physEntry_cross_axisHalfEdge]
  rw [hpe] at hconnE
  by_cases hk0 : k₀ % 2 = 0
  · -- the entry representative is itself a northward crossing
    rw [axisEntry_even k₀ hk0] at hconnE
    obtain ⟨n, hn, hpow⟩ := (L.entry_iff he _ ((isEntry_axisHalfEdge_iff k₀).mpr hk0)).mp hconnE
    exact ⟨k₀, hk0, n, Nat.le_of_lt hn, hpow⟩
  · -- the entry representative is a southward landing; a northward one exists elsewhere in the period
    rw [axisEntry_odd k₀ (by omega)] at hconnE
    obtain ⟨n, hn, hpow⟩ := (L.entry_iff he _ ((isEntry_cross_axisHalfEdge_iff k₀).mpr (by omega))).mp hconnE
    -- the landing index m ∈ [1, L] with power m e₀ = cross (axisHalfEdge k₀)
    obtain ⟨m', hm', hpowm⟩ : ∃ m', m' + 1 ≤ L.length ∧ T.curveGraph.power (m' + 1) e₀ = cross (axisHalfEdge k₀) := by
      cases n with
      | zero =>
        refine ⟨L.length - 1, by have := L.positive; omega, ?_⟩
        rw [Nat.sub_add_cancel L.positive, L.period]
        exact hpow
      | succ n => exact ⟨n, Nat.le_of_lt hn, hpow⟩
    have hbelow : ¬ AboveLine (T.curveGraph.power (m' + 1) e₀) := by
      rw [hpowm, cross_axisHalfEdge]
      show ¬ (0 ≤ (-1 : Int))
      omega
    have habove : AboveLine (T.curveGraph.power m' e₀) :=
      above_before_south_landing T _ k₀ hpowm
    by_cases h0 : AboveLine e₀
    · -- above at the base: below at m' + 1, above again at L
      have hL : AboveLine (T.curveGraph.power ((m' + 1) + (L.length - (m' + 1))) e₀) := by
        rw [Nat.add_sub_cancel' hm', L.period]
        exact h0
      obtain ⟨j, _, hj2, hj3, hj4⟩ := exists_northward_landing T e₀ (m' + 1) (L.length - (m' + 1)) hbelow hL
      obtain ⟨k, hk, hpk⟩ := northward_landing_axis T e₀ he j hj3 hj4
      exact ⟨k, hk, j + 1, by omega, hpk⟩
    · -- below at the base: below at 0, above at m'
      have h0' : ¬ AboveLine (T.curveGraph.power 0 e₀) := h0
      have hm : AboveLine (T.curveGraph.power (0 + m') e₀) := by
        rw [Nat.zero_add]
        exact habove
      obtain ⟨j, _, hj2, hj3, hj4⟩ := exists_northward_landing T e₀ 0 m' h0' hm
      obtain ⟨k, hk, hpk⟩ := northward_landing_axis T e₀ he j hj3 hj4
      exact ⟨k, hk, j + 1, by omega, hpk⟩

/-- The northward crossing lies on the component. -/
theorem meetsLine_northward_connected (T : Configuration) (e₀ : LatticeHalfEdge)
    (he : TruchetOrientation.isEntry e₀ = true) (L : CurvePeriod T e₀) (hmeet : MeetsLine T e₀) :
    ∃ k, k % 2 = 0 ∧ T.CurveConnected e₀ (axisHalfEdge k) := by
  obtain ⟨k, hk, n, _, hpow⟩ := meetsLine_northward T e₀ he L hmeet
  refine ⟨k, hk, ?_⟩
  rw [← hpow]
  exact T.curveGraph.connected_power e₀ n

/-! ## Column zero and the bridge -/

/-- On a component not containing the axis edge, a northward witness has nonzero column. -/
theorem axis_witness_nonzero (σ : SymbolField) (p : LatticeHalfEdge) (hp : ¬ OnGamma σ p) (k : Int)
    (h : (tiling σ).CurveConnected p (axisHalfEdge k)) : k ≠ 0 := by
  intro hk0
  subst hk0
  apply hp
  exact (tiling σ).curveGraph.connected_symm h

/-- **The geometric bridge.** A finite non-origin component meeting the mirror line contains `axisHalfEdge k`
for some even k ≠ 0. -/
theorem nonorigin_bridge (σ : SymbolField) (p : LatticeHalfEdge) (hp : ¬ OnGamma σ p)
    (L : CurvePeriod (tiling σ) (physEntry p)) (hmeet : MeetsLine (tiling σ) p) :
    ∃ k, k % 2 = 0 ∧ k ≠ 0 ∧ (tiling σ).CurveConnected p (axisHalfEdge k) := by
  have hmeet' : MeetsLine (tiling σ) (physEntry p) :=
    (meetsLine_iff_of_connected _ (connected_physEntry _ p)).mp hmeet
  obtain ⟨k, hk, hconn⟩ := meetsLine_northward_connected (tiling σ) _ (isEntry_physEntry p) L hmeet'
  have hconn' : (tiling σ).CurveConnected p (axisHalfEdge k) :=
    (tiling σ).curveGraph.connected_trans (connected_physEntry _ p) hconn
  exact ⟨k, hk, axis_witness_nonzero σ p hp k hconn', hconn'⟩

end TurmiteLean.Parity
