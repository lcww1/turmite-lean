import TurmiteLean.Highways.PlateauRowZero.ModuloEight

/-!
# Counter parity on Γ, mirror pairing of axis crossings and the odd first-contact gap

For the actual blank LLRR history:

* `countAt_mod_two_on_gamma`: at every return `t`, every half-edge on Γ of the lap at `t` has cumulative counter of
  parity `t` (no return-pair premise);
* `mirror_pairing`: at every even `t` (including `t = 0`), an axis half-edge `axisHalfEdge i` is on Γ at `t` exactly
  when it is on Γ at `t + 1` (no return-pair premise);
* `row_first_contact_odd_gap`: under the common return-pair binders, a row-zero first contact forces the gap
  `v − (u + ρ)` to be odd (no upper bound on the gap).

**Route.** The counter parity is constant along each curve (`history_constant_on_curve`) and is `t` on the origin
curve (`history_origin_label`). Off Γ an axis half-edge has history bit zero (`blank_anchorD_arc`). At an even `t` the
axis bit is therefore zero on and off Γ; at the odd `t + 1` it is one exactly on Γ; the single-step update
(`countAt_offset`) adds the Γ indicator of the lap at `t`. For the gap: a row-zero mask cell passed at `ρ` uses south
there (north is off, `north_off_at_rho`), its south counter is unchanged since `u` (`zero_below`) and has history zero
at `u` (`history_south_zero_u`), so `u + ρ` is even. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## The single-step counter update -/

theorem countAt_step (t : Nat) (p : LatticeHalfEdge) : countAt (t + 1) p = countAt t p + ind t 0 p := by
  have e := countAt_offset t p 1
  have e2 : indSum t p 1 = ind t 0 p := by
    show indSum t p 0 + ind t 0 p = ind t 0 p
    show 0 + ind t 0 p = ind t 0 p
    omega
  omega

/-! ## Target 1 -/

/-- **On Γ the cumulative counter has the parity of the return index.** -/
theorem countAt_mod_two_on_gamma :
    ∀ (t : Nat) (q : LatticeHalfEdge), OnGamma (lapIter t Parity.blank) q → countAt t q % 2 = t % 2 := by
  intro t q hq
  have c := history_constant_on_curve Parity.blank blank_blockAligned t (p := axisEdge) (q := q) hq
  have o := history_origin_label Parity.blank blank_blockAligned t
  unfold countAt
  rw [← c]
  exact o

/-! ## Axis bits -/

/-- Off Γ an axis half-edge has even counter. -/
theorem axis_bit_off (t : Nat) (i : Int) (hng : ¬ OnGamma (lapIter t Parity.blank) (axisHalfEdge i)) :
    countAt t (axisHalfEdge i) % 2 = 0 := by
  have e := blank_anchorD_arc t (i, 0) Side.south hng (Or.inl (onMirrorLine_axisHalfEdge i))
  have := congrArg Fin.val e
  rw [history_val] at this
  exact this

/-- At an even return the axis bit is zero. -/
theorem axis_bit_even (t : Nat) (ht : t % 2 = 0) (i : Int) : countAt t (axisHalfEdge i) % 2 = 0 := by
  by_cases hg : OnGamma (lapIter t Parity.blank) (axisHalfEdge i)
  · rw [countAt_mod_two_on_gamma t _ hg]; exact ht
  · exact axis_bit_off t i hg

/-- At an odd return the axis bit is one exactly on Γ. -/
theorem axis_bit_odd (t : Nat) (ht : t % 2 = 1) (i : Int) :
    countAt t (axisHalfEdge i) % 2 = 1 ↔ OnGamma (lapIter t Parity.blank) (axisHalfEdge i) := by
  constructor
  · intro h1
    exact Classical.byContradiction (fun hg => by have := axis_bit_off t i hg; omega)
  · intro hg
    rw [countAt_mod_two_on_gamma t _ hg]; exact ht

/-! ## Target 2 -/

/-- **Mirror pairing.** At every even `t`, an axis half-edge is on Γ at `t` exactly when it is on Γ at `t + 1`. -/
theorem mirror_pairing :
    ∀ t : Nat, t % 2 = 0 → ∀ i : Int,
      OnGamma (lapIter t Parity.blank) (axisHalfEdge i) ↔ OnGamma (lapIter (t + 1) Parity.blank) (axisHalfEdge i) := by
  intro t ht i
  have e0 := axis_bit_even t ht i
  have e1 := axis_bit_odd (t + 1) (by omega) i
  have st := countAt_step t (axisHalfEdge i)
  have l1 := ind_le_one t 0 (axisHalfEdge i)
  have i1 := ind_one_iff t 0 (axisHalfEdge i)
  rw [Nat.add_zero] at i1
  constructor
  · intro hg
    have := i1.mpr hg
    exact e1.mp (by omega)
  · intro hg
    have := e1.mpr hg
    exact i1.mp (by omega)

/-! ## Target 3 -/

/-- A row-zero mask cell visited at the first single-pass offset forces `u + ρ` even. -/
theorem mask_visit_at_rho_even (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (i : Int) (hx : returnMask u v (i, 0))
    (hpos : 0 < vis u ρ (i, 0)) : (u + ρ) % 2 = 0 := by
  have hN := north_off_at_rho u v hu hv h ρ hρ i hx
  have ns := ind_ns u ρ (i, 0)
  have l := ind_le_one u ρ ⟨(i, 0), Side.south⟩
  have hS : ind u ρ ⟨(i, 0), Side.south⟩ = 1 := by omega
  have hg := (ind_one_iff u ρ _).mp hS
  have c := countAt_mod_two_on_gamma (u + ρ) _ hg
  have hoff := countAt_offset u ⟨(i, 0), Side.south⟩ ρ
  have z : indSum u ⟨(i, 0), Side.south⟩ ρ = 0 := by
    apply indSum_zero
    intro k hk
    have a := zero_below u v ρ hu hv h hρ k hk _ hx
    have b := ind_ns u k (i, 0)
    have c' : vis u k (i, 0) = 0 := a
    omega
  have s0 := history_south_zero_u u v hu hv h i hx
  omega

/-- **A row-zero first contact has odd gap** `v − (u + ρ)`. -/
theorem row_first_contact_odd_gap (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) :
    ∀ i : Int, SinglePass u v ρ (i, 0) → (v - (u + ρ)) % 2 = 1 := by
  intro i ⟨hx, h1⟩
  have hv1 : vis u ρ (i, 0) = 1 := h1
  have e := mask_visit_at_rho_even u v hu hv h ρ hρ i hx (by omega)
  have gb := gap_bound u v ρ hu hv huv h hρ
  omega

end TurmiteLean.Highways.PlateauRowZero
