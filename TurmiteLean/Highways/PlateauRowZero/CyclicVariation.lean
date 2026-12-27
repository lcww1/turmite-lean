import TurmiteLean.Parity.CurvePeriod

/-!
# Cyclic variation along a finite curve and avoidance of a prescribed cell

`T` is an arbitrary lattice configuration, `q` an arbitrary half-edge and `K` the curve component of `q`
in `T`, that is the half-edges `a` with `T.CurveConnected q a`. The only finiteness hypothesis is that of `K`.

Conventions.

* A tile arc is an unordered pair `{a, T.internal a}` of half-edges of one cell. Exactly one of the two is
  an entry half-edge (`TruchetOrientation.internal_entry`), so the arcs of `K` are represented without
  repetition by the entries of `K` (`ComponentEntry`). A cell has two entry sides, so two distinct arcs of
  `K` may lie in one cell.
* A predicate `P` on half-edges is assumed invariant under `cross` on `K` only. It may change along a tile
  arc; `ChangingEntry` says that it does, in terms of the arc's entry representative.
* Neither the base `q` nor the witness of variation has to be an entry. Both are normalised by `cross`, which
  preserves `P` on `K`, and not by `T.internal`, which need not.

Results. If `P` takes both truth values on `K`, it changes across at least two distinct tile arcs of `K`
(`two_changing_arcs`), because the traversal is cyclic: one change occurs before the witness is reached and
another between the witness and the return to the base, the closing step included. Hence some change lies
outside any cell carrying at most one arc of `K` (`changing_arc_avoiding_cell`), and a cell with one side
outside `K` is such a cell (`at_most_one_component_arc_of_missing_side`).
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity
open Classical

/-- `a` is the entry representative of a tile arc of the curve component of `q`. -/
def ComponentEntry (T : Configuration) (q a : LatticeHalfEdge) : Prop :=
  T.CurveConnected q a ∧ TruchetOrientation.isEntry a = true

/-- `a` is the entry representative of a tile arc of the component of `q` across which `P` changes. -/
def ChangingEntry (T : Configuration) (q : LatticeHalfEdge)
    (P : LatticeHalfEdge → Prop) (a : LatticeHalfEdge) : Prop :=
  ComponentEntry T q a ∧ ¬ (P a ↔ P (T.internal a))

/-- The cell `x` carries at most one tile arc of the component of `q` (possibly none). -/
def AtMostOneComponentArc (T : Configuration) (q : LatticeHalfEdge) (x : Cell) : Prop :=
  ∀ a b : LatticeHalfEdge, ComponentEntry T q a → ComponentEntry T q b →
    a.cell = x → b.cell = x → a = b

/-- A sequence of propositions with different endpoint truth values changes at some step in between. -/
private theorem exists_adjacent_change (f : Nat → Prop) (lo d : Nat) (h : ¬ (f lo ↔ f (lo + d))) :
    ∃ k, lo ≤ k ∧ k < lo + d ∧ ¬ (f k ↔ f (k + 1)) := by
  induction d with
  | zero => exact absurd Iff.rfl h
  | succ d ih =>
    by_cases hd : f lo ↔ f (lo + d)
    · exact ⟨lo + d, by omega, by omega, fun hs => h (hd.trans hs)⟩
    · obtain ⟨k, h1, h2, h3⟩ := ih hd
      exact ⟨k, h1, by omega, h3⟩

/-- Every half-edge of the component has an entry representative of its physical edge in the component,
with the same value of `P`. -/
private theorem exists_entry_representative (T : Configuration) (q : LatticeHalfEdge)
    (P : LatticeHalfEdge → Prop)
    (hcross : ∀ a : LatticeHalfEdge, T.CurveConnected q a → (P (cross a) ↔ P a))
    (h : LatticeHalfEdge) (hh : T.CurveConnected q h) :
    ∃ e : LatticeHalfEdge, ComponentEntry T q e ∧ (P e ↔ P h) := by
  cases he : TruchetOrientation.isEntry h
  · refine ⟨cross h, ⟨hh.segment, ?_⟩, hcross h hh⟩
    rw [TruchetOrientation.cross_entry, he]
    rfl
  · exact ⟨h, ⟨hh, he⟩, Iff.rfl⟩

/-- A cross-invariant predicate taking both truth values on a finite curve component changes across at
least two distinct tile arcs of that component. -/
theorem two_changing_arcs (T : Configuration) (q : LatticeHalfEdge)
    (hfin : FinitePorts {a : LatticeHalfEdge // T.CurveConnected q a})
    (P : LatticeHalfEdge → Prop)
    (hcross : ∀ a : LatticeHalfEdge, T.CurveConnected q a → (P (cross a) ↔ P a))
    (hvar : ∃ h : LatticeHalfEdge, T.CurveConnected q h ∧ ¬ (P h ↔ P q)) :
    ∃ a b : LatticeHalfEdge, ChangingEntry T q P a ∧ ChangingEntry T q P b ∧ a ≠ b := by
  obtain ⟨h, hqh, hne⟩ := hvar
  obtain ⟨e, ⟨hqe, hee⟩, hPe⟩ :=
    exists_entry_representative T q P hcross q (T.curve_equivalence.refl q)
  obtain ⟨g, ⟨hqg, hge⟩, hPg⟩ := exists_entry_representative T q P hcross h hqh
  have heq : T.CurveConnected e q := T.curve_equivalence.symm hqe
  obtain ⟨L⟩ := exists_curvePeriod T e (finitePorts_component_transport T heq hfin)
  obtain ⟨m, hm, hmg⟩ := (L.entry_iff hee g hge).mp (T.curve_equivalence.trans heq hqg)
  -- the directed states are entries of the component of `q`
  have hstate : ∀ k, ComponentEntry T q (T.curveGraph.power k e) := fun k =>
    ⟨T.curve_equivalence.trans hqe (CurvePeriod.power_entry_onCurve hee k).2, (CurvePeriod.power_entry_onCurve hee k).1⟩
  -- a change between consecutive states is a change across the tile arc of the first
  have hchange : ∀ k, ¬ (P (T.curveGraph.power k e) ↔ P (T.curveGraph.power (k + 1) e)) →
      ChangingEntry T q P (T.curveGraph.power k e) := by
    intro k hk
    refine ⟨hstate k, fun hi => hk (hi.trans ?_)⟩
    exact (hcross (T.internal (T.curveGraph.power k e)) (hstate k).1.repairing).symm
  have hdiff : ¬ (P e ↔ P g) := fun hi => hne (hPg.symm.trans (hi.symm.trans hPe))
  -- one change before the witness
  obtain ⟨i, _, hi, hci⟩ := exists_adjacent_change (fun k => P (T.curveGraph.power k e)) 0 m (by
    rw [Nat.zero_add]
    show ¬ (P e ↔ P (T.curveGraph.power m e))
    rw [hmg]
    exact hdiff)
  -- one change from the witness back to the base, the closing step included
  obtain ⟨j, hj, hjN, hcj⟩ :=
    exists_adjacent_change (fun k => P (T.curveGraph.power k e)) m (L.length - m) (by
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hm)]
      show ¬ (P (T.curveGraph.power m e) ↔ P (T.curveGraph.power L.length e))
      rw [hmg, L.period]
      exact fun hi => hdiff hi.symm)
  refine ⟨_, _, hchange i hci, hchange j hcj, fun hij => ?_⟩
  have := L.injective i j (by omega) (by omega) hij
  omega

/-- Some change lies outside any prescribed cell carrying at most one arc of the component. The cell is
not assumed to meet the component. -/
theorem changing_arc_avoiding_cell (T : Configuration) (q : LatticeHalfEdge)
    (hfin : FinitePorts {a : LatticeHalfEdge // T.CurveConnected q a})
    (P : LatticeHalfEdge → Prop)
    (hcross : ∀ a : LatticeHalfEdge, T.CurveConnected q a → (P (cross a) ↔ P a))
    (hvar : ∃ h : LatticeHalfEdge, T.CurveConnected q h ∧ ¬ (P h ↔ P q))
    (x : Cell) (hx : AtMostOneComponentArc T q x) :
    ∃ a : LatticeHalfEdge, ChangingEntry T q P a ∧ a.cell ≠ x := by
  obtain ⟨a, b, ha, hb, hab⟩ := two_changing_arcs T q hfin P hcross hvar
  by_cases hax : a.cell = x
  · exact ⟨b, hb, fun hbx => hab (hx a b ha.1 hb.1 hax hbx)⟩
  · exact ⟨a, ha, hax⟩

/-- Two distinct entry sides and their mates exhaust the four sides of a cell. -/
private theorem side_exhausted (odd : Bool) (t : Tile) (s u v : Side) (hs : entryB odd s = true)
    (hu : entryB odd u = true) (hsu : s ≠ u) : v = s ∨ v = t.mate s ∨ v = u ∨ v = t.mate u := by
  cases odd <;> cases t <;> cases s <;> cases u <;> cases v <;> revert hs hu hsu <;> decide

/-- A cell with one side outside the component carries at most one arc of it. -/
theorem at_most_one_component_arc_of_missing_side (T : Configuration)
    (q : LatticeHalfEdge) (x : Cell)
    (hout : ∃ s : Side, ¬ T.CurveConnected q ⟨x, s⟩) :
    AtMostOneComponentArc T q x := by
  obtain ⟨v, hv⟩ := hout
  rintro ⟨c, s⟩ ⟨c', u⟩ ⟨has, hes⟩ ⟨hbu, heu⟩ hc hc'
  change c = x at hc
  change c' = x at hc'
  subst hc
  subst hc'
  rw [isEntry_eq] at hes heu
  apply Classical.byContradiction
  intro hne
  have hsu : s ≠ u := fun h => hne (by rw [h])
  rcases side_exhausted _ (T c') s u v hes heu hsu with h | h | h | h
  · exact hv (h ▸ has)
  · exact hv (h ▸ has.repairing)
  · exact hv (h ▸ hbu)
  · exact hv (h ▸ hbu.repairing)

end TurmiteLean.Highways.PlateauRowZero
