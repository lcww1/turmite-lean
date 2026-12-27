import TurmiteLean.Highways.PlateauRowZero.Rigidity

/-!
# Row-zero counter identities, the third bit and the residues modulo eight

On an even row-zero column `(i, 0)` (`i % 2 = 0`, `i ≠ 0`) of the actual blank LLRR history:

* Part I, at every blank return `t` (including `t = 0`): the visit total equals the north counter
  (`even_column_total_eq_north`); the west counter is `2 ⌊N/4⌋ + [N ≡ 3 mod 4]` (`west_count_exact`); hence
  `⌊W/2⌋ = ⌊N/4⌋` (`west_half_eq_north_quarter`).
* Part II, for odd returns `u < v` with equal return data and no other premise: the third bit `⌊N/4⌋ mod 2` is
  preserved (`north_third_bit_preserved`); off the return mask the visit increment is divisible by eight
  (`off_mask_eight_dvd`); on the mask it is `1` mod eight for an even symbol at `u` and `7` (that is, `−1`) for an
  odd one (`mask_even_visit_mod_eight`, `mask_odd_visit_mod_eight`).

**Route.** The south side of an even nonzero row-zero cell is never on Γ (`even_south_zero`), so each lap visits it at
most once, through north, and the visit total is the north counter. A visit's horizontal side is fixed by the rotor of
the pre-visit symbol (`side_rotor` at the even colour): east on the block {0, 1}, west on {2, 3}; the pre-visit symbol
is the visit total mod 4 (`blank_symbol_val_eq_visitTotal_mod_four`). Induction over laps gives the exact west count.
For Part II the west second bit (`second_bit_preserved`) is the north third bit; the low two bits of the visit totals
come from the symbol field at `v`, which is the field at `u` toggled on the mask (`field_eq_toggle`). No stage is
evaluated.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## Local facts -/

private theorem countAt_zero (p : LatticeHalfEdge) : countAt 0 p = 0 := by
  rw [countAt_eq]; rfl

private theorem countAt_succ (t : Nat) (p : LatticeHalfEdge) : countAt (t + 1) p = countAt t p + ind t 0 p := by
  have e := countAt_offset t p 1
  have e2 : indSum t p 1 = ind t 0 p := by
    show indSum t p 0 + ind t 0 p = ind t 0 p
    show 0 + ind t 0 p = ind t 0 p
    omega
  omega

private theorem oddColour_even (i : Int) (hi : i % 2 = 0) : oddColour (i, 0) = false := by
  unfold oddColour
  simp [hi]

private theorem rN_west : rN false Side.west = Rotor.right := by decide

private theorem rN_east : rN false Side.east = Rotor.left := by decide

private theorem rotor_right_val : ∀ a : Symbol, rotorOf a = Rotor.right → 2 ≤ a.val := by decide

private theorem rotor_left_val : ∀ a : Symbol, rotorOf a = Rotor.left → a.val < 2 := by decide

private theorem flip0_val : ∀ a : Symbol,
    (flip0 a).val = if a.val % 2 = 0 then a.val + 1 else a.val - 1 := by decide

private theorem south_count_zero (t : Nat) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    countAt t ⟨(i, 0), Side.south⟩ = 0 := by
  induction t with
  | zero => exact countAt_zero _
  | succ t ih =>
    rw [countAt_succ, ih, even_south_zero t 0 i hi hne]

/-! ## Part I — cumulative identities -/

/-- **On an even nonzero row-zero column the visit total is the north counter**, at every blank return. -/
theorem even_column_total_eq_north (t : Nat) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    blankVisitTotal t (i, 0) = countAt t ⟨(i, 0), Side.north⟩ := by
  have e := blankVisitTotal_eq_north_add_south t (i, 0)
  rw [← countAt_eq, ← countAt_eq, south_count_zero t i hi hne] at e
  omega

private theorem symbol_val_north (t : Nat) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (lapIter (t + 0) Parity.blank (i, 0)).val = countAt t ⟨(i, 0), Side.north⟩ % 4 := by
  show (lapIter t Parity.blank (i, 0)).val = _
  rw [blank_symbol_val_eq_visitTotal_mod_four t (i, 0), even_column_total_eq_north t i hi hne]

/-- **The exact west counter**: from blank, the visits of an even nonzero row-zero cell leave by east, east, west,
west, repeating, so the west counter is `2 ⌊N/4⌋ + [N ≡ 3 mod 4]`. -/
theorem west_count_exact (t : Nat) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    countAt t ⟨(i, 0), Side.west⟩ =
      2 * (countAt t ⟨(i, 0), Side.north⟩ / 4) + (if countAt t ⟨(i, 0), Side.north⟩ % 4 = 3 then 1 else 0) := by
  induction t with
  | zero => rw [countAt_zero, countAt_zero]; rfl
  | succ t ih =>
    have eN := countAt_succ t ⟨(i, 0), Side.north⟩
    have eW := countAt_succ t ⟨(i, 0), Side.west⟩
    have hS := even_south_zero t 0 i hi hne
    have hns := ind_ns t 0 (i, 0)
    have hew := ind_ew t 0 (i, 0)
    have hN1 := ind_le_one t 0 ⟨(i, 0), Side.north⟩
    have hW1 := ind_le_one t 0 ⟨(i, 0), Side.west⟩
    have hE1 := ind_le_one t 0 ⟨(i, 0), Side.east⟩
    have hval := symbol_val_north t i hi hne
    rw [eN, eW, ih]
    by_cases hw : ind t 0 ⟨(i, 0), Side.west⟩ = 1
    · have r := (side_rotor t 0 (i, 0) hS Side.west (Or.inr rfl) hw).2
      rw [oddColour_even i hi, rN_west] at r
      have := rotor_right_val _ r
      split <;> split <;> omega
    · by_cases he : ind t 0 ⟨(i, 0), Side.east⟩ = 1
      · have r := (side_rotor t 0 (i, 0) hS Side.east (Or.inl rfl) he).2
        rw [oddColour_even i hi, rN_east] at r
        have := rotor_left_val _ r
        split <;> split <;> omega
      · split <;> split <;> omega

/-- **The quotient identity** `⌊W/2⌋ = ⌊N/4⌋` on an even nonzero row-zero column. -/
theorem west_half_eq_north_quarter (t : Nat) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    countAt t ⟨(i, 0), Side.west⟩ / 2 = countAt t ⟨(i, 0), Side.north⟩ / 4 := by
  rw [west_count_exact t i hi hne]
  split <;> omega

/-! ## Part II — arbitrary separations -/

/-- **The north third bit is preserved** between odd returns with equal data, at every even nonzero row-zero
column. -/
theorem north_third_bit_preserved (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (countAt u ⟨(i, 0), Side.north⟩ / 4) % 2 = (countAt v ⟨(i, 0), Side.north⟩ / 4) % 2 := by
  have b := second_bit_preserved u v hu hv huv h i Side.west (Or.inr rfl)
  rw [west_half_eq_north_quarter u i hi hne, west_half_eq_north_quarter v i hi hne] at b
  exact b

/-- The common data of the residue theorems: the update identity, the preserved third bit and the low two bits. -/
private theorem residue_data (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    blankVisitTotal u (i, 0) + visitTotal u v (i, 0) = blankVisitTotal v (i, 0) ∧
    (blankVisitTotal u (i, 0) / 4) % 2 = (blankVisitTotal v (i, 0) / 4) % 2 ∧
    (lapIter u Parity.blank (i, 0)).val = blankVisitTotal u (i, 0) % 4 ∧
    (lapIter v Parity.blank (i, 0)).val = blankVisitTotal v (i, 0) % 4 := by
  refine ⟨blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) (i, 0), ?_,
    blank_symbol_val_eq_visitTotal_mod_four u (i, 0), blank_symbol_val_eq_visitTotal_mod_four v (i, 0)⟩
  rw [even_column_total_eq_north u i hi hne, even_column_total_eq_north v i hi hne]
  exact north_third_bit_preserved u v hu hv huv h i hi hne

/-- **Off the return mask, the visit increment of an even nonzero row-zero cell is divisible by eight.** -/
theorem off_mask_eight_dvd (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    ¬ returnMask u v (i, 0) → 8 ∣ visitTotal u v (i, 0) := by
  intro hm
  obtain ⟨e, b3, su, sv⟩ := residue_data u v hu hv huv h i hi hne
  have hf := congrFun (field_eq_toggle u v hu hv h) (i, 0)
  rw [toggleOn_of_not _ hm] at hf
  rw [hf] at sv
  omega

/-- **On the mask with an even symbol at `u`, the visit increment is `1` modulo eight.** -/
theorem mask_even_visit_mod_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    returnMask u v (i, 0) → (lapIter u Parity.blank (i, 0)).val % 2 = 0 → visitTotal u v (i, 0) % 8 = 1 := by
  intro hm ha
  obtain ⟨e, b3, su, sv⟩ := residue_data u v hu hv huv h i hi hne
  have hf := congrFun (field_eq_toggle u v hu hv h) (i, 0)
  rw [toggleOn_of _ hm] at hf
  rw [hf, flip0_val] at sv
  have := (lapIter u Parity.blank (i, 0)).isLt
  split at sv <;> omega

/-- **On the mask with an odd symbol at `u`, the visit increment is `7` (that is, `−1`) modulo eight.** -/
theorem mask_odd_visit_mod_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    returnMask u v (i, 0) → (lapIter u Parity.blank (i, 0)).val % 2 = 1 → visitTotal u v (i, 0) % 8 = 7 := by
  intro hm ha
  obtain ⟨e, b3, su, sv⟩ := residue_data u v hu hv huv h i hi hne
  have hf := congrFun (field_eq_toggle u v hu hv h) (i, 0)
  rw [toggleOn_of _ hm] at hf
  rw [hf, flip0_val] at sv
  have := (lapIter u Parity.blank (i, 0)).isLt
  split at sv <;> omega

end TurmiteLean.Highways.PlateauRowZero
