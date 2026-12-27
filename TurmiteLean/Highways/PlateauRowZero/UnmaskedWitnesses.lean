import TurmiteLean.Highways.PlateauRowZero.MaskedWitnesses

/-!
# Two unmasked witnesses at gap eight

For odd returns `u < v` of the blank LLRR start with equal return data (`BlankReturnDataEq u v`) and first single-pass
offset `ρ`, put `r = u + ρ`, `s = r + 1` and `L = v − 1`. Write `T_t` for the tiling at `t`, `Γ_t` for `OnGamma` at `t`,
`V_t` for `visitCount` at `t`, `q = ⟨(i, 0), p⟩` and `K` for the `T_u`-component of `q`. A *change* (`FinalLapChange`) is
an entry of `K` across whose `T_u`-arc membership of `Γ_L` changes.

* `final_lap_change_exchange`: the cell of every change is exchanged and passed once at `L`. No β, gap or row hypothesis.
* `beta_unmasked_profile`: under the β schedule with `v ≤ r + 8`, every off-mask `BetaExchangeWitness` lies in a
  strictly positive row, has label difference one on every side, and has the `IntermediaryProfile`: it is unvisited on
  `[u, r]`, both ends included, and its visit total over `[u, v)`, counted with multiplicity, is at least four and
  divisible by four.
* `final_lap_change_avoiding_departure`: if `q` is on `Γ_L` and `K` is not contained in `Γ_L`, then for any prescribed
  `BetaDeparture` there is a change in a different cell.
* `beta_unmasked_companion`: under the β schedule with `v = r + 8`, if no return-mask cell is a `BetaExchangeWitness` and
  some half-edge of `K` is on `Γ_s`, then every `BetaDeparture` `d` has a change `a` in a different cell, both cells are
  `UnmaskedWitness` cells, and `V_L = 1` at the cell of `a`.
* `beta_two_unmasked_witnesses`: the same with `d` supplied by `beta_first_departure`.

**Route.** The far end of the `T_L`-arc of `d` is outside `K`, so the cell of `d` carries at most one arc of `K`, and one
of the two changes given by cyclic variation avoids that cell. The variation of `Γ_L` on `K` comes from `q`, on `Γ_L` by
the β schedule, and from a masked cell unvisited at `L`.

**Not claimed**: that the change `a` is a second departure, since a change along a `T_u`-arc need not be an exit along a
`T_L`-arc; that `V_L = 1` at the cell of `d`, which may be passed twice; that the four cells, masked and unmasked, are
assembled here or bound the visits; that a configuration satisfying the hypotheses exists or that any total is attained;
or that the β schedule, or a masked `BetaExchangeWitness`, is possible or impossible. The hypothesis on `Γ_s` is assumed,
not derived, and has no clause on `Γ_L`. The difference `v − u` is arbitrary.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## Definitions -/

/-- `a` is an entry of the `T_u`-component of `q` across whose `T_u`-arc membership of `Γ` at `v − 1` changes. -/
def FinalLapChange (u v : Nat) (q a : LatticeHalfEdge) : Prop :=
  ChangingEntry (tiling (lapIter u Parity.blank)) q
    (OnGamma (lapIter (v - 1) Parity.blank)) a

/-- `x` is an off-mask `BetaExchangeWitness` in a strictly positive row, with label difference one on every side and the
intermediary profile. -/
def UnmaskedWitness (u v ρ : Nat) (i : Int) (p : Side) (x : Cell) : Prop :=
  1 ≤ x.2 ∧ BetaExchangeWitness u v i p x ∧ ¬ returnMask u v x ∧
  (∀ d : Side, labelDifference u v ⟨x,d⟩ = 1) ∧ IntermediaryProfile u v ρ x

/-! ## Changes on the final lap -/

/-- **The cell of a change** is exchanged and passed once at `v − 1`. -/
theorem final_lap_change_exchange (u v : Nat) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (q a : LatticeHalfEdge) (hc : FinalLapChange u v q a) :
    Exchanged (lapIter (v - 1) Parity.blank) a.cell ∧
    visitCount (lapIter (v - 1) Parity.blank) a.cell = 1 := by
  constructor
  · apply Classical.byContradiction
    intro hnx
    have hvs : lapIter v Parity.blank = lapSymbols (lapIter (v - 1) Parity.blank) := by
      rw [← lapIter_succ']; congr 1; omega
    have hT : tiling (lapIter (v - 1) Parity.blank) a.cell = tiling (lapIter u Parity.blank) a.cell := by
      rw [← tiling_lap_of_not _ _ hnx, ← hvs, tiling_eq_of_rotor h.2.1]
    have hi : (tiling (lapIter u Parity.blank)).internal a = (tiling (lapIter (v - 1) Parity.blank)).internal a := by
      show (⟨a.cell, (tiling (lapIter u Parity.blank) a.cell).mate a.side⟩ : LatticeHalfEdge) =
        ⟨a.cell, (tiling (lapIter (v - 1) Parity.blank) a.cell).mate a.side⟩
      rw [hT]
    apply hc.2
    rw [hi]
    exact (onGamma_internal _ a).symm
  · rcases visitCount_cases (lapIter (v - 1) Parity.blank) a.cell with e | e | e
    · have z := (visitCount_zero_iff _ _).mp e
      exact absurd ⟨fun g => absurd g (z a.side),
        fun g => absurd g (z ((tiling (lapIter u Parity.blank) a.cell).mate a.side))⟩ hc.2
    · exact e
    · have z := (visitCount_two_iff _ _).mp e
      exact absurd ⟨fun _ => z ((tiling (lapIter u Parity.blank) a.cell).mate a.side), fun _ => z a.side⟩ hc.2

/-! ## The profile of an off-mask witness -/

/-- **The profile of an off-mask β exchange witness**: positive row, label difference one on every side, and the
intermediary profile. -/
theorem beta_unmasked_profile (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p)
    (x : Cell) (hw : BetaExchangeWitness u v i p x) (hm : ¬ returnMask u v x) :
    UnmaskedWitness u v ρ i p x := by
  have hδ := labelDifference_admissible u v hu hv h
  obtain ⟨s₀, hc⟩ := hw.1
  have h1 : labelDifference u v ⟨x, s₀⟩ = 1 := (hδ.constant_on_connected hc).symm.trans hd
  have hall : ∀ s : Side, labelDifference u v ⟨x, s⟩ = 1 := by
    intro s
    apply Classical.byContradiction
    intro hs
    exact hm (betaExchange_changeMask_of_sides_ne hδ x s₀ s (by rw [h1]; exact fun e => hs e.symm))
  exact ⟨(beta_exchange_profile u v hu hv huv h ρ hρ hg i hX p hp hd hβ x hw).1, hw, hm, hall,
    intermediary_profile u v hu hv huv h ρ hρ x hm hw.2 hall⟩

/-! ## A change away from a prescribed departure -/

/-- **A change in another cell**: if `⟨(i, 0), p⟩` is on `Γ` at `v − 1` and its `T_u`-component is not contained in that
`Γ`, some change avoids the cell of the prescribed departure. -/
theorem final_lap_change_avoiding_departure (u v : Nat) (i : Int) (p : Side)
    (d : LatticeHalfEdge) (hD : BetaDeparture u v i p d)
    (hon : OnGamma (lapIter (v - 1) Parity.blank) ⟨(i,0),p⟩)
    (hoff : ∃ b : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ b ∧
      ¬ OnGamma (lapIter (v - 1) Parity.blank) b) :
    ∃ a : LatticeHalfEdge, a.cell ≠ d.cell ∧ FinalLapChange u v ⟨(i,0),p⟩ a := by
  obtain ⟨b, hqb, hb⟩ := hoff
  -- the far end of the departing arc is a side of `d.cell` outside the component
  have hout : ∃ s : Side, ¬ (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i, 0), p⟩ ⟨d.cell, s⟩ :=
    ⟨(tiling (lapIter (v - 1) Parity.blank) d.cell).mate d.side, hD.2.2.1⟩
  obtain ⟨a, hca, hne⟩ := changing_arc_avoiding_cell (tiling (lapIter u Parity.blank)) ⟨(i, 0), p⟩
    (component_finite_at_return Parity.blank blank_blockAligned u ⟨(i, 0), p⟩)
    (OnGamma (lapIter (v - 1) Parity.blank)) (fun c _ => onGamma_cross _ c)
    ⟨b, hqb, fun hi => hb (hi.mpr hon)⟩ d.cell
    (at_most_one_component_arc_of_missing_side _ _ d.cell hout)
  exact ⟨a, hne, hca⟩

/-! ## The β schedule -/

/-- **The companion of a prescribed departure**: under the β schedule at gap eight, if no return-mask cell is a
`BetaExchangeWitness` and the `T_u`-component of `⟨(i, 0), p⟩` meets `Γ` at `u + ρ + 1`, every departure has a change in
a different cell, both cells are unmasked witnesses, and the cell of the change is passed once at `v − 1`. -/
theorem beta_unmasked_companion (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p)
    (hNA : ¬ (∃ x : Cell, BetaExchangeWitness u v i p x ∧ returnMask u v x))
    (hH : ∃ b : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ b ∧
      OnGamma (lapIter (u + ρ + 1) Parity.blank) b)
    (d : LatticeHalfEdge) (hD : BetaDeparture u v i p d) :
    ∃ a : LatticeHalfEdge, a.cell ≠ d.cell ∧
      UnmaskedWitness u v ρ i p d.cell ∧
      FinalLapChange u v ⟨(i,0),p⟩ a ∧
      UnmaskedWitness u v ρ i p a.cell ∧
      visitCount (lapIter (v - 1) Parity.blank) a.cell = 1 := by
  have hon : OnGamma (lapIter (v - 1) Parity.blank) ⟨(i, 0), p⟩ :=
    ((hβ (v - 1) (by omega) (by omega)).1).mpr (by omega)
  -- a masked witness on the component is unvisited at `v − 1`
  obtain ⟨m, _, _, hm, _⟩ := beta_two_masked_witnesses u v hu hv huv h ρ hρ hg i hX p hp hd hβ hNA hH
  have hoff : ¬ OnGamma (lapIter (v - 1) Parity.blank) m :=
    (visitCount_zero_iff _ _).mp hm.2.2.1.2.2 m.side
  obtain ⟨a, hne, hca⟩ := final_lap_change_avoiding_departure u v i p d hD hon ⟨m, hm.1.1.1, hoff⟩
  obtain ⟨hE, hV⟩ := final_lap_change_exchange u v hv h _ a hca
  have hW : BetaExchangeWitness u v i p a.cell := ⟨⟨a.side, hca.1.1⟩, hE⟩
  obtain ⟨_, _, _, _, _, hWd, hmd, _⟩ := hD
  have prof := beta_unmasked_profile u v hu hv huv h ρ hρ (Nat.le_of_eq hg) i hX p hp hd hβ
  exact ⟨a, hne, prof d.cell hWd hmd, hca, prof a.cell hW (fun hma => hNA ⟨a.cell, hW, hma⟩), hV⟩

/-- **Two unmasked witnesses**: under the same hypotheses there are a departure and a change in distinct cells, both
unmasked witnesses, the cell of the change being passed once at `v − 1`. -/
theorem beta_two_unmasked_witnesses (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p)
    (hNA : ¬ (∃ x : Cell, BetaExchangeWitness u v i p x ∧ returnMask u v x))
    (hH : ∃ b : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ b ∧
      OnGamma (lapIter (u + ρ + 1) Parity.blank) b) :
    ∃ d a : LatticeHalfEdge, a.cell ≠ d.cell ∧
      BetaDeparture u v i p d ∧ UnmaskedWitness u v ρ i p d.cell ∧
      FinalLapChange u v ⟨(i,0),p⟩ a ∧ UnmaskedWitness u v ρ i p a.cell ∧
      visitCount (lapIter (v - 1) Parity.blank) a.cell = 1 := by
  obtain ⟨d, hD⟩ := beta_first_departure u v hu hv huv h ρ hρ (Nat.le_of_eq hg) i hX p hp hd hβ hNA
  obtain ⟨a, hne, hUd, hca, hUa, hV⟩ := beta_unmasked_companion u v hu hv huv h ρ hρ hg i hX p hp hd hβ hNA hH d hD
  exact ⟨d, a, hne, hD, hUd, hca, hUa, hV⟩

end TurmiteLean.Highways.PlateauRowZero
