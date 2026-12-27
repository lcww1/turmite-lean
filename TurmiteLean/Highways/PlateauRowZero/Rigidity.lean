import TurmiteLean.Highways.PlateauRowZero.Bits
import TurmiteLean.Highways.PlateauSixLap.Corner

/-!
# Row-zero rigidity for gaps g ≤ 6 (Part II)

Under the common hypotheses plus a first single-pass offset ρ with `v ≤ u + ρ + 6` (so, by `gap_bound`,
`2 ≤ v − (u + ρ) ≤ 6`; no bound on `v − u`), every row-zero mask cell has weights S = 0, N = 1 and one of E, W equal
to 1, the other 0; it is visited once over `[u, v)` and has even symbol at `u`; and no row-zero cell is a first
contact. Only the per-lap Γ indicators `ind` and visit counts `vis` of `PlateauSixLap` are used (never `Hyp` and
never the six-lap weights).
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## Sums of per-lap indicators -/

noncomputable def indSum (u : Nat) (p : LatticeHalfEdge) : Nat → Nat
  | 0 => 0
  | n + 1 => indSum u p n + ind u n p

theorem countAt_offset (u : Nat) (p : LatticeHalfEdge) : ∀ n, countAt (u + n) p = countAt u p + indSum u p n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : countAt (u + n + 1) p = countAt (u + n) p + ind u n p := by
      rw [countAt_eq, countAt_eq, countersIter_succ']; rfl
    rw [← Nat.add_assoc, e, ih]
    show countAt u p + indSum u p n + ind u n p = countAt u p + (indSum u p n + ind u n p)
    omega

theorem edgeWeight_eq (u v : Nat) (huv : u ≤ v) (p : LatticeHalfEdge) : edgeWeight u v p = indSum u p (v - u) := by
  unfold edgeWeight
  have := countAt_offset u p (v - u)
  rw [Nat.add_sub_of_le huv] at this
  omega

theorem indSum_zero (u : Nat) (p : LatticeHalfEdge) : ∀ m, (∀ k, k < m → ind u k p = 0) → indSum u p m = 0 := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hz
    show indSum u p m + ind u m p = 0
    rw [ih (fun k hk => hz k (by omega)), hz m (by omega)]

theorem ind_shift (u m t : Nat) (p : LatticeHalfEdge) : ind u (m + t) p = ind (u + m) t p := by
  unfold ind; rw [Nat.add_assoc]

theorem vis_shift (u m t : Nat) (x : Cell) : vis u (m + t) x = vis (u + m) t x := by
  unfold vis; rw [Nat.add_assoc]

theorem indSum_window (u m : Nat) (p : LatticeHalfEdge) :
    indSum u p (m + 5) = indSum u p m + ind (u + m) 0 p + ind (u + m) 1 p + ind (u + m) 2 p + ind (u + m) 3 p +
      ind (u + m) 4 p := by
  rw [← ind_shift u m 0 p, ← ind_shift u m 1 p, ← ind_shift u m 2 p, ← ind_shift u m 3 p, ← ind_shift u m 4 p]
  rfl

theorem indSum_ns_ew (u : Nat) (x : Cell) : ∀ n,
    indSum u ⟨x, Side.north⟩ n + indSum u ⟨x, Side.south⟩ n = indSum u ⟨x, Side.east⟩ n + indSum u ⟨x, Side.west⟩ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show indSum u ⟨x, Side.north⟩ n + ind u n ⟨x, Side.north⟩ + (indSum u ⟨x, Side.south⟩ n + ind u n ⟨x, Side.south⟩) =
      indSum u ⟨x, Side.east⟩ n + ind u n ⟨x, Side.east⟩ + (indSum u ⟨x, Side.west⟩ n + ind u n ⟨x, Side.west⟩)
    have a := ind_ns u n x
    have b := ind_ew u n x
    omega

theorem ind_one_iff (u k : Nat) (p : LatticeHalfEdge) : ind u k p = 1 ↔ OnGamma (lapIter (u + k) Parity.blank) p := by
  rw [ind_eq_toNat]
  by_cases h : OnGamma (lapIter (u + k) Parity.blank) p <;> simp [h]

theorem ind_zero_iff (u k : Nat) (p : LatticeHalfEdge) : ind u k p = 0 ↔ ¬ OnGamma (lapIter (u + k) Parity.blank) p := by
  rw [ind_eq_toNat]
  by_cases h : OnGamma (lapIter (u + k) Parity.blank) p <;> simp [h]

/-! ## The LLRR cycle of pre-visit symbols -/

theorem cycle_three : ∀ (r : Rotor) (a : Symbol) (c0 c1 c2 c3 c4 : Bool),
    (c0 && decide (rotorOf a = r)).toNat + (c1 && decide (rotorOf (a + bump c0) = r)).toNat +
    (c2 && decide (rotorOf (a + bump c0 + bump c1) = r)).toNat +
    (c3 && decide (rotorOf (a + bump c0 + bump c1 + bump c2) = r)).toNat +
    (c4 && decide (rotorOf (a + bump c0 + bump c1 + bump c2 + bump c3) = r)).toNat ≤ 3 := by
  intro r a c0 c1 c2 c3 c4
  revert a
  cases r <;> cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide

theorem cycle_two : ∀ (r : Rotor) (a : Symbol) (c0 c1 c2 c3 c4 : Bool),
    (c0 = true → rotorOf a = r) → (c1 = true → rotorOf (a + bump c0) = r) →
    (c2 = true → rotorOf (a + bump c0 + bump c1) = r) →
    (c3 = true → rotorOf (a + bump c0 + bump c1 + bump c2) = r) →
    (c4 = true → rotorOf (a + bump c0 + bump c1 + bump c2 + bump c3) = r) →
    c0.toNat + c1.toNat + c2.toNat + c3.toNat + c4.toNat ≤ 2 := by
  intro r a c0 c1 c2 c3 c4
  revert a
  cases r <;> cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide

theorem cycle_origin : ∀ (r : Rotor) (a : Symbol), rotorOf a = r → rotorOf (a + 1) = r → rotorOf (a + 1 + 1) = r → False := by
  intro r; cases r <;> decide

theorem cycle_three_fn (r : Rotor) (σ : Nat → Symbol) (c : Nat → Bool) (hσ : ∀ t, σ (t + 1) = σ t + bump (c t)) :
    (c 0 && decide (rotorOf (σ 0) = r)).toNat + (c 1 && decide (rotorOf (σ 1) = r)).toNat +
    (c 2 && decide (rotorOf (σ 2) = r)).toNat + (c 3 && decide (rotorOf (σ 3) = r)).toNat +
    (c 4 && decide (rotorOf (σ 4) = r)).toNat ≤ 3 := by
  have h1 : σ 1 = σ 0 + bump (c 0) := hσ 0
  have h2 : σ 2 = σ 1 + bump (c 1) := hσ 1
  have h3 : σ 3 = σ 2 + bump (c 2) := hσ 2
  have h4 : σ 4 = σ 3 + bump (c 3) := hσ 3
  rw [h4, h3, h2, h1]
  exact cycle_three r (σ 0) (c 0) (c 1) (c 2) (c 3) (c 4)

theorem cycle_two_fn (r : Rotor) (σ : Nat → Symbol) (c : Nat → Bool) (hσ : ∀ t, σ (t + 1) = σ t + bump (c t))
    (hr : ∀ t, t < 5 → c t = true → rotorOf (σ t) = r) :
    (c 0).toNat + (c 1).toNat + (c 2).toNat + (c 3).toNat + (c 4).toNat ≤ 2 := by
  have h1 : σ 1 = σ 0 + bump (c 0) := hσ 0
  have h2 : σ 2 = σ 1 + bump (c 1) := hσ 1
  have h3 : σ 3 = σ 2 + bump (c 2) := hσ 2
  have h4 : σ 4 = σ 3 + bump (c 3) := hσ 3
  have r0 := hr 0 (by omega); have r1 := hr 1 (by omega); have r2 := hr 2 (by omega)
  have r3 := hr 3 (by omega); have r4 := hr 4 (by omega)
  rw [h1] at r1; rw [h2, h1] at r2; rw [h3, h2, h1] at r3; rw [h4, h3, h2, h1] at r4
  exact cycle_two r (σ 0) (c 0) (c 1) (c 2) (c 3) (c 4) r0 r1 r2 r3 r4

theorem increment_bump (n : Nat) (hn : n ≤ 1) : increment n = bump (decide (n = 1)) := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> rfl

/-! ## Local tile facts -/

/-- The rotor whose tile at colour `col` pairs north with `s`. -/
def rN (col : Bool) (s : Side) : Rotor := if (Tile.ofRotor col .left).mate .north = s then .left else .right

/-- The rotor whose tile at colour `col` pairs south with `s`. -/
def rS (col : Bool) (s : Side) : Rotor := if (Tile.ofRotor col .left).mate .south = s then .left else .right

theorem tile_fact (col : Bool) (r : Rotor) (s : Side) (hs : s = Side.east ∨ s = Side.west) :
    ((Tile.ofRotor col r).mate s = Side.south ∧ r = rS col s) ∨
      ((Tile.ofRotor col r).mate s = Side.north ∧ r = rN col s) := by
  rcases hs with rfl | rfl <;> cases col <;> cases r <;> decide

/-- A used east/west side at a lap whose south side is unused: a single visit, through north, with rotor `rN`. -/
theorem side_rotor (w t : Nat) (y : Cell) (hS : ind w t ⟨y, Side.south⟩ = 0) (s : Side)
    (hs : s = Side.east ∨ s = Side.west) (h1 : ind w t ⟨y, s⟩ = 1) :
    vis w t y = 1 ∧ rotorOf (lapIter (w + t) Parity.blank y) = rN (oddColour y) s := by
  have hg := (ind_one_iff w t _).mp h1
  have hm := (onGamma_mate (lapIter (w + t) Parity.blank) y s).mpr hg
  rw [tiling_apply] at hm
  have hS' := (ind_zero_iff w t _).mp hS
  rcases tile_fact (oddColour y) (rotorOf (lapIter (w + t) Parity.blank y)) s hs with ⟨e, _⟩ | ⟨e, hr⟩
  · rw [e] at hm; exact absurd hm hS'
  · rw [e] at hm
    have hN := (ind_one_iff w t _).mpr hm
    have := ind_ns w t y
    exact ⟨by omega, hr⟩

/-- The same with north unused and south used: the side is paired with south, with rotor `rS`. -/
theorem side_rotor_south (w t : Nat) (y : Cell) (hN : ind w t ⟨y, Side.north⟩ = 0) (s : Side)
    (hs : s = Side.east ∨ s = Side.west) (h1 : ind w t ⟨y, s⟩ = 1) :
    rotorOf (lapIter (w + t) Parity.blank y) = rS (oddColour y) s := by
  have hg := (ind_one_iff w t _).mp h1
  have hm := (onGamma_mate (lapIter (w + t) Parity.blank) y s).mpr hg
  rw [tiling_apply] at hm
  have hN' := (ind_zero_iff w t _).mp hN
  rcases tile_fact (oddColour y) (rotorOf (lapIter (w + t) Parity.blank y)) s hs with ⟨_, hr⟩ | ⟨e, _⟩
  · exact hr
  · rw [e] at hm; exact absurd hm hN'

/-! ## Mirror crossings on row zero -/

theorem even_south_zero (w t : Nat) (j : Int) (hj : j % 2 = 0) (hj0 : j ≠ 0) : ind w t ⟨(j, 0), Side.south⟩ = 0 := by
  obtain ⟨a, ha, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant (w + t)
  apply (ind_zero_iff w t _).mpr
  intro hg
  rcases (hiff j).mp hg with e | e
  · exact hj0 e
  · subst e; omega

theorem origin_south_one (w t : Nat) : ind w t ⟨(0, 0), Side.south⟩ = 1 := by
  obtain ⟨a, _, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant (w + t)
  exact (ind_one_iff w t _).mpr ((hiff 0).mpr (Or.inl rfl))

theorem symbol_chain (w : Nat) (y : Cell) (hv : ∀ t, vis w t y ≤ 1) :
    ∀ t, lapIter (w + (t + 1)) Parity.blank y = lapIter (w + t) Parity.blank y + bump (decide (vis w t y = 1)) := by
  intro t
  rw [symbol_step w t y, increment_bump _ (hv t)]

/-! ## Mask cells -/

section MaskFacts
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 6)
include hu hv h

theorem mask_north_one (i : Int) (hx : returnMask u v (i, 0)) :
    (labelDifference u v ⟨(i, 0), Side.north⟩).val = 1 := by
  obtain ⟨e1, _⟩ := row_delta u v hu hv h i
  have m := (mask_sum' u v (i, 0)).1 hx
  omega

theorem mask_vis_low (x : Cell) (hx : returnMask u v x) (k : Nat) (hk : k ≤ 2) : vis u k x = 0 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact returnMask_visitCount_zero u v hu hv h x hx
  · exact returnMask_visitCount_one_zero u v hu hv h x hx
  · exact returnMask_visitCount_two_zero u v hu hv h x hx

theorem history_south_zero_u (i : Int) (hx : returnMask u v (i, 0)) : countAt u ⟨(i, 0), Side.south⟩ % 2 = 0 := by
  have hz := returnMask_visitCount_zero u v hu hv h _ hx
  have hng : ¬ OnGamma (lapIter u Parity.blank) ⟨(i, 0), Side.south⟩ := by
    intro hg'
    have := (gammaCell_iff _ _).mp ⟨_, hg'⟩
    omega
  have e := anchorD_arc Parity.blank blank_blockAligned blank_reflInvariant u (i, 0) Side.south hng
    (Or.inl (onMirrorLine_axisHalfEdge i))
  have := congrArg Fin.val e
  rw [history_val] at this
  exact this

theorem not_mask_origin : ¬ returnMask u v (0, 0) := by
  intro hx
  have z := mask_vis_low u v hu hv h _ hx 0 (by omega)
  have a := origin_south_one u 0
  have b := ind_ns u 0 (0, 0)
  omega

omit hu hv h in
/-- A row neighbour of the origin is not in the mask: one origin side would be unused for three laps. -/
theorem not_mask_origin_side (s s' : Side) (hs' : s' = Side.east ∨ s' = Side.west)
    (hsum : ∀ k, ind u k ⟨(0, 0), s⟩ + ind u k ⟨(0, 0), s'⟩ = vis u k (0, 0))
    (hside : ∀ k, k ≤ 2 → ind u k ⟨(0, 0), s⟩ = 0) : False := by
  have step : ∀ k, k ≤ 2 → vis u k (0, 0) = 1 ∧ ind u k ⟨(0, 0), Side.north⟩ = 0 ∧ ind u k ⟨(0, 0), s'⟩ = 1 := by
    intro k hk
    have a := hside k hk
    have b := hsum k
    have c := origin_south_one u k
    have d := ind_ns u k (0, 0)
    have e := ind_le_one u k ⟨(0, 0), s'⟩
    omega
  have rot : ∀ k, k ≤ 2 → rotorOf (lapIter (u + k) Parity.blank (0, 0)) = rS (oddColour (0, 0)) s' := by
    intro k hk
    obtain ⟨_, hN, h1⟩ := step k hk
    exact side_rotor_south u k (0, 0) hN s' hs' h1
  have st : ∀ k, k ≤ 1 → lapIter (u + (k + 1)) Parity.blank (0, 0) = lapIter (u + k) Parity.blank (0, 0) + 1 := by
    intro k hk
    rw [symbol_step u k (0, 0), (step k (by omega)).1]
    rfl
  have r0 := rot 0 (by omega)
  have r1 := rot 1 (by omega)
  have r2 := rot 2 (by omega)
  have s0 : lapIter (u + 1) Parity.blank (0, 0) = lapIter (u + 0) Parity.blank (0, 0) + 1 := st 0 (by omega)
  have s1 : lapIter (u + 2) Parity.blank (0, 0) = lapIter (u + 1) Parity.blank (0, 0) + 1 := st 1 (by omega)
  rw [s1, s0] at r2
  rw [s0] at r1
  exact cycle_origin _ _ r0 r1 r2

theorem not_mask_one : ¬ returnMask u v (1, 0) := by
  intro hx
  apply not_mask_origin_side u Side.east Side.west (Or.inr rfl) (fun k => ind_ew u k (0, 0))
  intro k hk
  have z := mask_vis_low u v hu hv h _ hx k hk
  have c : ind u k (cross ⟨(0, 0), Side.east⟩) = ind u k ⟨(0, 0), Side.east⟩ := ind_cross u k _
  have b := ind_ew u k (1, 0)
  have : ind u k (cross ⟨(0, 0), Side.east⟩) = ind u k ⟨(1, 0), Side.west⟩ := rfl
  omega

theorem not_mask_neg_one : ¬ returnMask u v (-1, 0) := by
  intro hx
  apply not_mask_origin_side u Side.west Side.east (Or.inl rfl)
    (fun k => by have := ind_ew u k (0, 0); omega)
  intro k hk
  have z := mask_vis_low u v hu hv h _ hx k hk
  have c : ind u k (cross ⟨(0, 0), Side.west⟩) = ind u k ⟨(0, 0), Side.west⟩ := ind_cross u k _
  have b := ind_ew u k (-1, 0)
  have : ind u k (cross ⟨(0, 0), Side.west⟩) = ind u k ⟨(-1, 0), Side.east⟩ := rfl
  omega

end MaskFacts

/-! ## The window of the last five laps -/

theorem indSum_zero_terms (u : Nat) (p : LatticeHalfEdge) : ∀ n, indSum u p n = 0 → ∀ k, k < n → ind u k p = 0 := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro hz k hk
    have hz' : indSum u p n + ind u n p = 0 := hz
    rcases (show k < n ∨ k = n by omega) with hk' | rfl
    · exact ih (by omega) k hk'
    · omega

theorem north_off_at_rho (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (i : Int) (hx : returnMask u v (i, 0)) :
    ind u ρ ⟨(i, 0), Side.north⟩ = 0 := by
  apply (ind_zero_iff u ρ _).mpr
  intro hgm
  have z := labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl _) _ hgm
  have one := mask_north_one u v hu hv h i hx
  rw [z] at one
  exact absurd one (by decide)

theorem g6_zero (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hv6 : v = u + ρ + 6) (i : Int) (hx : returnMask u v (i, 0)) :
    vis u ρ (i, 0) = 0 := by
  have hN := north_off_at_rho u v hu hv h ρ hρ i hx
  have hS : ind u ρ ⟨(i, 0), Side.south⟩ = 0 := by
    apply (ind_zero_iff u ρ _).mpr
    intro hgm
    have hc := (stageCertificate Parity.blank blank_blockAligned (u + ρ)).constant_on_connected hgm
    rw [stageCertificate_eq_history, stageCertificate_eq_history] at hc
    have hcv : countAt (u + ρ) axisEdge % 2 = countAt (u + ρ) ⟨(i, 0), Side.south⟩ % 2 := congrArg Fin.val hc
    have ol := congrArg Fin.val (origin_label Parity.blank blank_blockAligned (u + ρ))
    rw [history_val] at ol
    have hoff := countAt_offset u ⟨(i, 0), Side.south⟩ ρ
    have z : indSum u ⟨(i, 0), Side.south⟩ ρ = 0 := by
      apply indSum_zero
      intro k hk
      have a := zero_below u v ρ hu hv h hρ k hk _ hx
      have b := ind_ns u k (i, 0)
      have c : vis u k (i, 0) = 0 := a
      omega
    have s0 := history_south_zero_u u v hu hv h i hx
    have np : (natParity (u + ρ)).val = (u + ρ) % 2 := rfl
    omega
  have := ind_ns u ρ (i, 0)
  omega

theorem window_zero (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 6) (i : Int) (hx : returnMask u v (i, 0)) :
    ∀ k, k < v - u - 5 → vis u k (i, 0) = 0 := by
  intro k hk
  have h3 := firstSinglePass_three_le u v ρ hu hv h hρ
  have hgap := gap_bound u v ρ hu hv huv h hρ
  by_cases hkρ : k < ρ
  · exact zero_below u v ρ hu hv h hρ k hkρ _ hx
  · have hk' : k = ρ := by omega
    have hv6 : v = u + ρ + 6 := by omega
    subst hk'
    exact g6_zero u v hu hv h k hρ hv6 i hx

/-- **An east/west edge with a nonzero even endpoint, incident to a row-zero mask cell, has weight at most 3.** -/
theorem edge_le_three (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 6) (i : Int) (hx : returnMask u v (i, 0))
    (j : Int) (hj : j % 2 = 0) (hj0 : j ≠ 0) (s : Side) (hs : s = Side.east ∨ s = Side.west)
    (hinc : ∀ k, ind u k ⟨(j, 0), s⟩ ≤ vis u k (i, 0)) : edgeWeight u v ⟨(j, 0), s⟩ ≤ 3 := by
  have h3 := firstSinglePass_three_le u v ρ hu hv h hρ
  have hgap := gap_bound u v ρ hu hv huv h hρ
  have hn : v - u = (v - u - 5) + 5 := by omega
  rw [edgeWeight_eq u v (by omega), hn, indSum_window]
  have z : indSum u ⟨(j, 0), s⟩ (v - u - 5) = 0 := by
    apply indSum_zero
    intro k hk
    have a := hinc k
    have b := window_zero u v hu hv huv h ρ hρ hg i hx k hk
    omega
  rw [z]
  have hvle : ∀ t, vis (u + (v - u - 5)) t (j, 0) ≤ 1 := by
    intro t
    have a := ind_ns (u + (v - u - 5)) t (j, 0)
    have b := even_south_zero (u + (v - u - 5)) t j hj hj0
    have c := ind_le_one (u + (v - u - 5)) t ⟨(j, 0), Side.north⟩
    omega
  have chain := symbol_chain (u + (v - u - 5)) (j, 0) hvle
  have cyc := cycle_three_fn (rN (oddColour (j, 0)) s)
    (fun t => lapIter (u + (v - u - 5) + t) Parity.blank (j, 0))
    (fun t => decide (vis (u + (v - u - 5)) t (j, 0) = 1)) chain
  have bound : ∀ t, ind (u + (v - u - 5)) t ⟨(j, 0), s⟩ ≤
      (decide (vis (u + (v - u - 5)) t (j, 0) = 1) &&
        decide (rotorOf (lapIter (u + (v - u - 5) + t) Parity.blank (j, 0)) = rN (oddColour (j, 0)) s)).toNat := by
    intro t
    rcases (show ind (u + (v - u - 5)) t ⟨(j, 0), s⟩ = 0 ∨ ind (u + (v - u - 5)) t ⟨(j, 0), s⟩ = 1 by
      have := ind_le_one (u + (v - u - 5)) t ⟨(j, 0), s⟩; omega) with e | e
    · rw [e]; exact Nat.zero_le _
    · obtain ⟨hv1, hr⟩ := side_rotor (u + (v - u - 5)) t (j, 0) (even_south_zero _ t j hj hj0) s hs e
      rw [e]; simp [hv1, hr]
  have b0 := bound 0; have b1 := bound 1; have b2 := bound 2; have b3 := bound 3; have b4 := bound 4
  omega

/-! ## Mask cells of row zero: non-supporting edges, pairs, the even member -/

theorem edgeWeight_east_west (u v : Nat) (i : Int) :
    edgeWeight u v ⟨(i, 0), Side.east⟩ = edgeWeight u v ⟨(i + 1, 0), Side.west⟩ := by
  unfold edgeWeight; rw [countAt_east_eq_west, countAt_east_eq_west]

theorem mask_ne (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int)
    (hx : returnMask u v (i, 0)) : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst e
  · exact not_mask_origin u v hu hv h hx
  · exact not_mask_one u v hu hv h hx
  · exact not_mask_neg_one u v hu hv h hx

theorem edge_bound_side (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 6) (i : Int) (hx : returnMask u v (i, 0))
    (s : Side) (hs : s = Side.east ∨ s = Side.west) : edgeWeight u v ⟨(i, 0), s⟩ ≤ 3 := by
  obtain ⟨h0, h1, hm1⟩ := mask_ne u v hu hv h i hx
  rcases hs with rfl | rfl
  · by_cases he : i % 2 = 0
    · exact edge_le_three u v hu hv huv h ρ hρ hg i hx i he h0 Side.east (Or.inl rfl)
        (fun k => by have := ind_ew u k (i, 0); omega)
    · rw [edgeWeight_east_west]
      exact edge_le_three u v hu hv huv h ρ hρ hg i hx (i + 1) (by omega) (by omega) Side.west (Or.inr rfl)
        (fun k => by
          have c : ind u k ⟨(i + 1, 0), Side.west⟩ = ind u k ⟨(i, 0), Side.east⟩ :=
            ind_cross u k ⟨(i, 0), Side.east⟩
          have := ind_ew u k (i, 0); omega)
  · by_cases he : i % 2 = 0
    · exact edge_le_three u v hu hv huv h ρ hρ hg i hx i he h0 Side.west (Or.inr rfl)
        (fun k => by have := ind_ew u k (i, 0); omega)
    · have ew := edgeWeight_east_west u v (i - 1)
      rw [show i - 1 + 1 = i by omega] at ew
      rw [← ew]
      exact edge_le_three u v hu hv huv h ρ hρ hg i hx (i - 1) (by omega) (by omega) Side.east (Or.inl rfl)
        (fun k => by
          have c : ind u k ⟨(i - 1 + 1, 0), Side.west⟩ = ind u k ⟨(i - 1, 0), Side.east⟩ :=
            ind_cross u k ⟨(i - 1, 0), Side.east⟩
          rw [show i - 1 + 1 = i by omega] at c
          have := ind_ew u k (i, 0); omega)

/-- C′ with the bound 3: a non-supporting east/west edge of a row-zero mask cell has weight zero. -/
theorem nonsupport_zero (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 6) (i : Int) (hx : returnMask u v (i, 0))
    (s : Side) (hs : s = Side.east ∨ s = Side.west) (hd : labelDifference u v ⟨(i, 0), s⟩ = 0) :
    edgeWeight u v ⟨(i, 0), s⟩ = 0 := by
  have d := nonsupport_four_dvd u v hu hv huv h i s hs hd
  have b := edge_bound_side u v hu hv huv h ρ hρ hg i hx s hs
  omega

theorem support_neighbour_east (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (i : Int) (hd : labelDifference u v ⟨(i, 0), Side.east⟩ = 1) :
    returnMask u v (i + 1, 0) ∧ labelDifference u v ⟨(i + 1, 0), Side.west⟩ = 1 := by
  have adm := labelDifference_admissible u v hu hv h
  have c : labelDifference u v ⟨(i + 1, 0), Side.west⟩ = labelDifference u v ⟨(i, 0), Side.east⟩ :=
    adm.cross_consistent ⟨(i, 0), Side.east⟩
  refine ⟨Classical.byContradiction (fun hn => ?_), c.trans hd⟩
  have z := (off_mask_delta u v hu hv h (i + 1) hn).2
  rw [z, hd] at c
  exact absurd c (by decide)

theorem support_neighbour_west (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (i : Int) (hd : labelDifference u v ⟨(i, 0), Side.west⟩ = 1) :
    returnMask u v (i - 1, 0) ∧ labelDifference u v ⟨(i - 1, 0), Side.east⟩ = 1 := by
  have adm := labelDifference_admissible u v hu hv h
  have c : labelDifference u v ⟨(i - 1 + 1, 0), Side.west⟩ = labelDifference u v ⟨(i - 1, 0), Side.east⟩ :=
    adm.cross_consistent ⟨(i - 1, 0), Side.east⟩
  rw [show i - 1 + 1 = i by omega] at c
  refine ⟨Classical.byContradiction (fun hn => ?_), c.symm.trans hd⟩
  have z := (off_mask_delta u v hu hv h (i - 1) hn).1
  rw [z, hd] at c
  exact absurd c (by decide)

theorem edgeWeight_odd (u v : Nat) (huv : u < v) (p : LatticeHalfEdge) (hd : labelDifference u v p = 1) :
    edgeWeight u v p % 2 = 1 := by
  have d := delta_val u v p
  rw [hd] at d
  have m := countAt_mono (Nat.le_of_lt huv) p
  have h1 : (1 : Parity).val = 1 := rfl
  unfold edgeWeight
  omega

theorem edgeWeight_even (u v : Nat) (huv : u < v) (p : LatticeHalfEdge) (hd : labelDifference u v p = 0) :
    edgeWeight u v p % 2 = 0 := by
  have d := delta_val u v p
  rw [hd] at d
  have m := countAt_mono (Nat.le_of_lt huv) p
  have h0 : (0 : Parity).val = 0 := rfl
  unfold edgeWeight
  omega

/-- **The even member of a mask pair**: every visit uses north and the supporting edge, so at most two visits occur;
the supporting weight is odd, hence 1. -/
theorem even_member (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 6) (e : Int) (he : e % 2 = 0)
    (hx : returnMask u v (e, 0)) (s s' : Side) (hs : s = Side.east ∨ s = Side.west)
    (hs' : s' = Side.east ∨ s' = Side.west)
    (hsum : ∀ w k, ind w k ⟨(e, 0), s⟩ + ind w k ⟨(e, 0), s'⟩ = vis w k (e, 0))
    (hd : labelDifference u v ⟨(e, 0), s⟩ = 1) (hd' : labelDifference u v ⟨(e, 0), s'⟩ = 0) :
    edgeWeight u v ⟨(e, 0), s⟩ = 1 := by
  obtain ⟨h0, _, _⟩ := mask_ne u v hu hv h e hx
  have w0 := nonsupport_zero u v hu hv huv h ρ hρ hg e hx s' hs' hd'
  have h3 := firstSinglePass_three_le u v ρ hu hv h hρ
  have hgap := gap_bound u v ρ hu hv huv h hρ
  have z' : ∀ k, k < v - u → ind u k ⟨(e, 0), s'⟩ = 0 :=
    indSum_zero_terms u _ (v - u) (by rw [← edgeWeight_eq u v (by omega)]; exact w0)
  have odd := edgeWeight_odd u v huv _ hd
  have le2 : edgeWeight u v ⟨(e, 0), s⟩ ≤ 2 := by
    have hn : v - u = (v - u - 5) + 5 := by omega
    rw [edgeWeight_eq u v (by omega), hn, indSum_window]
    have z : indSum u ⟨(e, 0), s⟩ (v - u - 5) = 0 := by
      apply indSum_zero
      intro k hk
      have a := hsum u k
      have b := window_zero u v hu hv huv h ρ hρ hg e hx k hk
      omega
    rw [z]
    have off : ∀ t, t < 5 → ind (u + (v - u - 5)) t ⟨(e, 0), s'⟩ = 0 := by
      intro t ht
      rw [← ind_shift]
      exact z' _ (by omega)
    have hvle : ∀ t, vis (u + (v - u - 5)) t (e, 0) ≤ 1 := by
      intro t
      have a := ind_ns (u + (v - u - 5)) t (e, 0)
      have b := even_south_zero (u + (v - u - 5)) t e he h0
      have c := ind_le_one (u + (v - u - 5)) t ⟨(e, 0), Side.north⟩
      omega
    have chain := symbol_chain (u + (v - u - 5)) (e, 0) hvle
    have cyc := cycle_two_fn (rN (oddColour (e, 0)) s)
      (fun t => lapIter (u + (v - u - 5) + t) Parity.blank (e, 0))
      (fun t => decide (vis (u + (v - u - 5)) t (e, 0) = 1)) chain (by
        intro t ht hc
        have hv1 : vis (u + (v - u - 5)) t (e, 0) = 1 := of_decide_eq_true hc
        have a := hsum (u + (v - u - 5)) t
        have b := off t ht
        have e1 : ind (u + (v - u - 5)) t ⟨(e, 0), s⟩ = 1 := by omega
        exact (side_rotor _ t (e, 0) (even_south_zero _ t e he h0) s hs e1).2)
    have bound : ∀ t, t < 5 → ind (u + (v - u - 5)) t ⟨(e, 0), s⟩ ≤
        (decide (vis (u + (v - u - 5)) t (e, 0) = 1)).toNat := by
      intro t ht
      have a := hsum (u + (v - u - 5)) t
      have b := off t ht
      by_cases hv1 : vis (u + (v - u - 5)) t (e, 0) = 1
      · simp [hv1]; omega
      · simp [hv1]; have := hvle t; omega
    have b0 := bound 0 (by omega); have b1 := bound 1 (by omega); have b2 := bound 2 (by omega)
    have b3 := bound 3 (by omega); have b4 := bound 4 (by omega)
    omega
  omega

/-! ## Public statements of Part II -/

/-- **Mask weights.** Every row-zero mask cell has S = 0, N = 1 and exactly one of E, W equal to 1, the other 0. -/
theorem mask_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 6) :
    ∀ i : Int, returnMask u v (i, 0) →
      edgeWeight u v ⟨(i, 0), Side.south⟩ = 0 ∧ edgeWeight u v ⟨(i, 0), Side.north⟩ = 1 ∧
      ((edgeWeight u v ⟨(i, 0), Side.east⟩ = 1 ∧ edgeWeight u v ⟨(i, 0), Side.west⟩ = 0) ∨
       (edgeWeight u v ⟨(i, 0), Side.east⟩ = 0 ∧ edgeWeight u v ⟨(i, 0), Side.west⟩ = 1)) := by
  intro i hx
  obtain ⟨e1, e2⟩ := row_delta u v hu hv h i
  have m := (mask_sum' u v (i, 0)).1 hx
  have lE := (labelDifference u v ⟨(i, 0), Side.east⟩).isLt
  have lW := (labelDifference u v ⟨(i, 0), Side.west⟩).isLt
  have hEW : (labelDifference u v ⟨(i, 0), Side.east⟩ = 1 ∧ labelDifference u v ⟨(i, 0), Side.west⟩ = 0) ∨
      (labelDifference u v ⟨(i, 0), Side.east⟩ = 0 ∧ labelDifference u v ⟨(i, 0), Side.west⟩ = 1) := by
    rcases (show (labelDifference u v ⟨(i, 0), Side.east⟩).val = 1 ∨
        (labelDifference u v ⟨(i, 0), Side.east⟩).val = 0 by omega) with a | a
    · left; exact ⟨Fin.ext a, Fin.ext (by show _ = 0; omega)⟩
    · right; exact ⟨Fin.ext a, Fin.ext (by show _ = 1; omega)⟩
  have hw : (edgeWeight u v ⟨(i, 0), Side.east⟩ = 1 ∧ edgeWeight u v ⟨(i, 0), Side.west⟩ = 0) ∨
      (edgeWeight u v ⟨(i, 0), Side.east⟩ = 0 ∧ edgeWeight u v ⟨(i, 0), Side.west⟩ = 1) := by
    rcases hEW with ⟨dE, dW⟩ | ⟨dE, dW⟩
    · left
      refine ⟨?_, nonsupport_zero u v hu hv huv h ρ hρ hg i hx Side.west (Or.inr rfl) dW⟩
      by_cases he : i % 2 = 0
      · exact even_member u v hu hv huv h ρ hρ hg i he hx Side.east Side.west (Or.inl rfl) (Or.inr rfl)
          (fun w k => ind_ew w k (i, 0)) dE dW
      · obtain ⟨hx', d'⟩ := support_neighbour_east u v hu hv h i dE
        obtain ⟨f1, f2⟩ := row_delta u v hu hv h (i + 1)
        have m' := (mask_sum' u v (i + 1, 0)).1 hx'
        have dv' := congrArg Fin.val d'
        have dE' : labelDifference u v ⟨(i + 1, 0), Side.east⟩ = 0 := Fin.ext (by
          have h1 : (1 : Parity).val = 1 := rfl
          show _ = 0; omega)
        rw [edgeWeight_east_west]
        exact even_member u v hu hv huv h ρ hρ hg (i + 1) (by omega) hx' Side.west Side.east (Or.inr rfl)
          (Or.inl rfl) (fun w k => by have := ind_ew w k (i + 1, 0); omega) d' dE'
    · right
      refine ⟨nonsupport_zero u v hu hv huv h ρ hρ hg i hx Side.east (Or.inl rfl) dE, ?_⟩
      by_cases he : i % 2 = 0
      · exact even_member u v hu hv huv h ρ hρ hg i he hx Side.west Side.east (Or.inr rfl) (Or.inl rfl)
          (fun w k => by have := ind_ew w k (i, 0); omega) dW dE
      · obtain ⟨hx', d'⟩ := support_neighbour_west u v hu hv h i dW
        obtain ⟨f1, f2⟩ := row_delta u v hu hv h (i - 1)
        have m' := (mask_sum' u v (i - 1, 0)).1 hx'
        have dv' := congrArg Fin.val d'
        have dW' : labelDifference u v ⟨(i - 1, 0), Side.west⟩ = 0 := Fin.ext (by
          have h1 : (1 : Parity).val = 1 := rfl
          show _ = 0; omega)
        have ew := edgeWeight_east_west u v (i - 1)
        rw [show i - 1 + 1 = i by omega] at ew
        rw [← ew]
        exact even_member u v hu hv huv h ρ hρ hg (i - 1) (by omega) hx' Side.east Side.west (Or.inl rfl)
          (Or.inr rfl) (fun w k => ind_ew w k (i - 1, 0)) d' dW'
  have hns := indSum_ns_ew u (i, 0) (v - u)
  rw [← edgeWeight_eq u v (Nat.le_of_lt huv), ← edgeWeight_eq u v (Nat.le_of_lt huv),
    ← edgeWeight_eq u v (Nat.le_of_lt huv), ← edgeWeight_eq u v (Nat.le_of_lt huv)] at hns
  have sev := edgeWeight_even u v huv _ (delta_south u v hu hv h i)
  refine ⟨?_, ?_, hw⟩ <;> omega

/-- **Once, from an even symbol.** A row-zero mask cell is visited once over `[u, v)` and has even symbol at `u`. -/
theorem mask_once_even (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 6) :
    ∀ i : Int, returnMask u v (i, 0) →
      visitTotal u v (i, 0) = 1 ∧ parity (lapIter u Parity.blank (i, 0)) = 0 := by
  intro i hx
  obtain ⟨_, _, hw⟩ := mask_weights u v hu hv huv h ρ hρ hg i hx
  have vt := visitTotal_eq_east_add_west (Nat.le_of_lt huv) (i, 0)
  have one : visitTotal u v (i, 0) = 1 := by rcases hw with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  refine ⟨one, ?_⟩
  have add := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) (i, 0)
  have rb := rotor_bit u v h (i, 0)
  apply Fin.ext
  show (lapIter u Parity.blank (i, 0)).val % 2 = 0
  rw [blank_symbol_val_eq_visitTotal_mod_four]
  omega

/-- **No row-zero first contact.** No row-zero cell is singly passed at the first single-pass offset ρ. -/
theorem no_first_contact (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 6) :
    ∀ i : Int, ¬ SinglePass u v ρ (i, 0) := by
  intro i ⟨hx, h1⟩
  obtain ⟨hS, _, _⟩ := mask_weights u v hu hv huv h ρ hρ hg i hx
  have hN := north_off_at_rho u v hu hv h ρ hρ i hx
  have ns := ind_ns u ρ (i, 0)
  have hgap := gap_bound u v ρ hu hv huv h hρ
  have z := indSum_zero_terms u ⟨(i, 0), Side.south⟩ (v - u)
    (by rw [← edgeWeight_eq u v (Nat.le_of_lt huv)]; exact hS) ρ (by omega)
  have hv1 : vis u ρ (i, 0) = 1 := h1
  omega

end TurmiteLean.Highways.PlateauRowZero
