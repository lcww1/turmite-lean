import TurmiteLean.Highways.PlateauSixteenLap.BoundaryVisits

/-!
# The rank of the double at each boundary and the first active pair

**Conventions.** Tallies count laps t of half-open intervals, not visit units. The boundaries L < R of `CrossingBoundaries`
are ordered as integers, on either ray. At a boundary z the side m points to the adjacent large column. The rank of a
crossing is local: it counts the laps of [u, v) that cross at the same column z.

**Results.** Let u < v be odd returns with equal data, v = u + 16 and origin weights of sum 16.
* `both_boundaries_masked`: both boundary cells lie in the return mask.
* `boundary_start`: at u the symbol of a boundary cell is even and its tile pairs south with m.
* `boundary_double_third`: the double lap at z is the third of the four laps crossing at z.
* `both_boundary_thirds`: both ranks together, for distinct double laps.
* `first_active_pair`: the first active lap t is even and at least u + 3. The laps t and t + 1 both cross at one boundary
  z, each with a single visit to (z, 0), and t + 1 is less than the double lap at z.

**Scope.** The results are necessary conditions on a hypothetical pair of returns; it is not shown that such a pair exists,
nor that none exists. L + 1 = R - 1 is allowed. It is not claimed which boundary is crossed first, nor how the crossings at
L and R interleave after the first pair. No stage is evaluated.

**Route.** A weight of one excludes a cell outside the mask. Five units and equal rotors make the symbol at u even. The
symbol before a double is even, so an even number of units, at most three, precedes the double. Zero units would leave the
starting tile, whose pairing differs from that of the double. Hence two single visits precede it and one follows.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- The lap d of [u, v) crosses at z, after exactly two and before exactly one other lap of [u, v) crossing at z. -/
def ThirdBoundaryCrossing (u v : Nat) (z : Int) (d : Nat) : Prop :=
  u ≤ d ∧ d < v ∧ ActiveCrossing d z ∧
  lapTally u (fun s => ActiveCrossing s z) (d-u) = 2 ∧
  lapTally (d+1) (fun s => ActiveCrossing s z) (v-(d+1)) = 1

/-- The laps t and t + 1 are the first two active laps of [u, v). Both cross at z with a single visit to (z, 0). -/
def FirstActivePair (u v t : Nat) (z : Int) : Prop :=
  u + 3 ≤ t ∧ t % 2 = 0 ∧ t + 1 < v ∧
  (∀ s : Nat, u ≤ s → s < t → ¬ ActiveLap s) ∧
  ActiveCrossing t z ∧ ActiveCrossing (t+1) z ∧
  visitCount (lapIter t Parity.blank) (z,0) = 1 ∧
  visitCount (lapIter (t+1) Parity.blank) (z,0) = 1

/-! ## Tallies and visit totals -/

open Classical in
/-- The contribution of the lap at t to a tally. -/
private noncomputable def bit (P : Nat → Prop) (t : Nat) : Nat := if P t then 1 else 0

private theorem lapTally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + bit P (u+n) := rfl

private theorem bit_one {P : Nat → Prop} {t : Nat} (h : P t) : bit P t = 1 := by
  unfold bit; exact ite_eq_left h

private theorem bit_zero {P : Nat → Prop} {t : Nat} (h : ¬ P t) : bit P t = 0 := by
  unfold bit; exact ite_eq_right h

private theorem bit_le_one (P : Nat → Prop) (t : Nat) : bit P t ≤ 1 := by
  by_cases h : P t
  · rw [bit_one h]; exact Nat.le_refl 1
  · rw [bit_zero h]; exact Nat.zero_le 1

private theorem lapTally_none (u : Nat) (P : Nat → Prop) : ∀ n, (∀ k, k < n → ¬ P (u+k)) → lapTally u P n = 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [lapTally_step, bit_zero (h n (Nat.lt_succ_self n)), ih fun k hk => h k (Nat.lt_succ_of_lt hk)]

/-- On a segment whose visits to (z, 0) are single visits of the laps crossing at z, the visit total grows by the tally. -/
private theorem segment_total (a : Nat) (z : Int) : ∀ n,
    (∀ k, k < n →
      (ActiveCrossing (a+k) z ∧ visitCount (lapIter (a+k) Parity.blank) (z,0) = 1) ∨
      (¬ ActiveCrossing (a+k) z ∧ visitCount (lapIter (a+k) Parity.blank) (z,0) = 0)) →
    blankVisitTotal (a+n) (z,0) = blankVisitTotal a (z,0) + lapTally a (fun s => ActiveCrossing s z) n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have h1 := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    have h2 := TurmiteLean.Parity.blankVisitTotal_succ (a+n) (z,0)
    rw [lapTally_step]
    show blankVisitTotal (a+n+1) (z,0) = _
    rcases h n (Nat.lt_succ_self n) with ⟨hP, e⟩ | ⟨hP, e⟩
    · rw [bit_one (P := fun s => ActiveCrossing s z) hP]; omega
    · rw [bit_zero (P := fun s => ActiveCrossing s z) hP]; omega

/-- Outside the double lap the visits at a boundary are single visits of the crossing laps. -/
private theorem double_profile {u v : Nat} {z : Int} {m : Side} {d : Nat} (hd : BoundaryDouble u v z m d)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (hne : t ≠ d) :
    (ActiveCrossing t z ∧ visitCount (lapIter t Parity.blank) (z,0) = 1) ∨
    (¬ ActiveCrossing t z ∧ visitCount (lapIter t Parity.blank) (z,0) = 0) := by
  obtain ⟨-, -, -, -, -, hp⟩ := hd
  obtain ⟨-, -, -, -, i1, i0, -⟩ := hp t ht htv
  by_cases ha : ActiveCrossing t z
  · exact Or.inl ⟨ha, i1.mpr ⟨ha, hne⟩⟩
  · exact Or.inr ⟨ha, i0.mpr ha⟩

/-! ## Symbols and tiles -/

private theorem rotor_block {a b : Symbol} (h : rotorOf a = rotorOf b) : a.val < 2 ↔ b.val < 2 := by
  revert a b; decide

private theorem south_cases (T : Tile) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    T.mate Side.south = m ∨ T.mate Side.south = m.opposite := by
  rcases hm with rfl | rfl <;> cases T <;> decide

private theorem side_ne_opposite (m : Side) : m ≠ m.opposite := by
  cases m <;> decide

private theorem site_horizontal {L R z : Int} {m : Side} (hz : BoundarySite L R z m) :
    m = Side.east ∨ m = Side.west := by
  rcases hz with ⟨-, e⟩ | ⟨-, e⟩
  · exact Or.inl e
  · exact Or.inr e

/-! ## The boundary cells at u -/

/-- **Masks.** Both boundary cells lie in the return mask. -/
theorem both_boundaries_masked (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R) :
    returnMask u v (L,0) ∧ returnMask u v (R,0) := by
  obtain ⟨⟨-, -, wL, -⟩, ⟨-, -, wR, -⟩, -⟩ := both_boundary_doubles u v hu hv huv h16 h hW L R hb
  have wL' : edgeWeight u v ⟨(L,0),Side.west⟩ = 1 := wL
  have wR' : edgeWeight u v ⟨(R,0),Side.east⟩ = 1 := wR
  constructor
  · apply Classical.byContradiction
    intro hn
    have := (off_mask_four_dvd u v hu hv huv h L hn).2
    omega
  · apply Classical.byContradiction
    intro hn
    have := (off_mask_four_dvd u v hu hv huv h R hn).1
    omega

/-- **The state at u.** At a boundary the symbol is even and south is paired with the side towards the large column. -/
theorem boundary_start (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (z : Int) (m : Side) (hz : BoundarySite L R z m) :
    (lapIter u Parity.blank (z,0)).val % 2 = 0 ∧
    (tiling (lapIter u Parity.blank) (z,0)).mate Side.south = m := by
  obtain ⟨-, -, wB, -, w5⟩ := boundary_weights u v hu hv huv h16 h hW L R hb z m hz
  have hle := Nat.le_of_lt huv
  constructor
  · have e := blankVisitTotal_add_visitTotal hle (z,0)
    have su := blank_symbol_val_eq_visitTotal_mod_four u (z,0)
    have sv := blank_symbol_val_eq_visitTotal_mod_four v (z,0)
    have hr := rotor_block (h.2.1 (z,0))
    omega
  · rcases south_cases (tiling (lapIter u Parity.blank) (z,0)) m (site_horizontal hz) with e | e
    · exact e
    · exfalso
      have harc : labelDifference u v ⟨(z,0), (tiling (lapIter u Parity.blank) (z,0)).mate Side.south⟩ =
          labelDifference u v ⟨(z,0), Side.south⟩ :=
        (labelDifference_admissible u v hu hv h).arc_constant ⟨(z,0), Side.south⟩
      rw [e, delta_south u v hu hv h z] at harc
      have h1 := delta_val u v ⟨(z,0),m.opposite⟩
      have h2 := countAt_add_edgeWeight hle ⟨(z,0),m.opposite⟩
      have h0 : (0 : Parity).val = 0 := rfl
      rw [harc, h0] at h1
      omega

/-! ## The rank of the double -/

/-- **The third crossing.** The double lap at a boundary is the third of the four laps of [u, v) crossing there. -/
theorem boundary_double_third (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (z : Int) (m : Side) (hz : BoundarySite L R z m)
    (d : Nat) (hd : BoundaryDouble u v z m d) :
    ThirdBoundaryCrossing u v z d := by
  obtain ⟨-, -, -, -, w5⟩ := boundary_weights u v hu hv huv h16 h hW L R hb z m hz
  obtain ⟨s0, t0⟩ := boundary_start u v hu hv huv h16 h hW L R hb z m hz
  have hpro := double_profile hd
  obtain ⟨hud, hdv, hact, hS, -, hp⟩ := hd
  have hd2 : visitCount (lapIter d Parity.blank) (z,0) = 2 := (hp d hud hdv).2.2.2.1.mpr rfl
  have htot := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) (z,0)
  have hstep := TurmiteLean.Parity.blankVisitTotal_succ d (z,0)
  have hbefore := segment_total u z (d-u) fun k hk => hpro (u+k) (by omega) (by omega) (by omega)
  have hafter := segment_total (d+1) z (v-(d+1)) fun k hk => hpro (d+1+k) (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel' hud] at hbefore
  rw [Nat.add_sub_cancel' (show d + 1 ≤ v from hdv)] at hafter
  have su := blank_symbol_val_eq_visitTotal_mod_four u (z,0)
  have sd := blank_symbol_val_eq_visitTotal_mod_four d (z,0)
  have hev : (lapIter d Parity.blank (z,0)).val % 2 = 0 :=
    congrArg Fin.val (stageH1 Parity.blank blank_blockAligned d (z,0) hd2)
  -- no unit before the double would leave the starting tile unchanged
  have hne : blankVisitTotal d (z,0) ≠ blankVisitTotal u (z,0) := by
    intro e
    have es : lapIter d Parity.blank (z,0) = lapIter u Parity.blank (z,0) := Fin.ext (by rw [su, sd, e])
    have et : tiling (lapIter d Parity.blank) (z,0) = tiling (lapIter u Parity.blank) (z,0) := by
      rw [tiling_apply, tiling_apply, es]
    rw [et, t0] at hS
    exact side_ne_opposite m hS
  exact ⟨hud, hdv, hact, by omega, by omega⟩

/-- **Both boundaries.** The two double laps are distinct, and each is the third crossing at its own boundary. -/
theorem both_boundary_thirds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R) :
    ∃ dL dR : Nat, dL ≠ dR ∧
      BoundaryDouble u v L Side.east dL ∧ ThirdBoundaryCrossing u v L dL ∧
      BoundaryDouble u v R Side.west dR ∧ ThirdBoundaryCrossing u v R dR := by
  obtain ⟨-, -, dL, dR, hne, hL, hR⟩ := both_boundary_doubles u v hu hv huv h16 h hW L R hb
  exact ⟨dL, dR, hne, hL, boundary_double_third u v hu hv huv h16 h hW L R hb L Side.east (Or.inl ⟨rfl, rfl⟩) dL hL,
    hR, boundary_double_third u v hu hv huv h16 h hW L R hb R Side.west (Or.inr ⟨rfl, rfl⟩) dR hR⟩

/-! ## The first active pair -/

/-- **The first pair.** The first active lap is even and at least u + 3. It and the next lap cross at the same boundary with
a single visit each, before the double lap of that boundary. -/
theorem first_active_pair (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R) :
    ∃ (t : Nat) (z : Int) (m : Side) (d : Nat), BoundarySite L R z m ∧
      FirstActivePair u v t z ∧ BoundaryDouble u v z m d ∧ t + 1 < d := by
  obtain ⟨dL, dR, hne, -, ⟨hL, hLv, aL, -⟩, -, ⟨hR, hRv, aR, -⟩⟩ := both_boundary_thirds u v hu hv huv h16 h hW L R hb
  obtain ⟨t, htL, ⟨hut, z, hact⟩, hmin'⟩ := exists_first (fun s => u ≤ s ∧ ActiveLap s) dL
    ⟨dL, Nat.le_refl _, hL, L, aL⟩
  have hmin : ∀ s : Nat, u ≤ s → s < t → ¬ ActiveLap s := fun s hs hst ha => hmin' s hst ⟨hs, ha⟩
  have htR : t ≤ dR := Nat.le_of_not_lt fun g => hmin dR hR g ⟨R, aR⟩
  have htv : t + 1 < v := by omega
  -- the crossing of t lies at a boundary
  obtain ⟨mL, mR⟩ := both_boundaries_masked u v hu hv huv h16 h hW L R hb
  have hsite : ∃ m, BoundarySite L R z m ∧ returnMask u v (z,0) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hsupp, -⟩ := hb
    rcases (hsupp z).mp ⟨t, hut, by omega, hact⟩ with e | e
    · exact ⟨Side.east, Or.inl ⟨e, rfl⟩, by rw [e]; exact mL⟩
    · exact ⟨Side.west, Or.inr ⟨e, rfl⟩, by rw [e]; exact mR⟩
  obtain ⟨m, hz, hmask⟩ := hsite
  have h0 : t ≠ u := by
    intro e
    have hc := returnMask_visitCount_zero u v hu hv h (z,0) hmask
    rw [← e] at hc
    exact (visitCount_zero_iff _ _).mp hc Side.south hact.2
  have h1 : t ≠ u + 1 := by
    intro e
    have hc := returnMask_visitCount_one_zero u v hu hv h (z,0) hmask
    rw [← e] at hc
    exact (visitCount_zero_iff _ _).mp hc Side.south hact.2
  have heven : t % 2 = 0 := by
    apply Classical.byContradiction
    intro ho
    have hp := mirror_pairing (t-1) (by omega) z
    rw [Nat.sub_add_cancel (show 1 ≤ t by omega)] at hp
    exact hmin (t-1) (by omega) (by omega) ⟨z, hact.1, hp.mpr hact.2⟩
  have hact' : ActiveCrossing (t+1) z := ⟨hact.1, (mirror_pairing t heven z).mp hact.2⟩
  obtain ⟨d, hd⟩ := boundary_unique_double u v hu hv huv h16 h hW L R hb z m hz
  obtain ⟨hud, hdv, had, h2, -⟩ := boundary_double_third u v hu hv huv h16 h hW L R hb z m hz d hd
  -- at most one crossing at z precedes the lap t + 1
  have htd : t + 1 < d := by
    apply Classical.byContradiction
    intro hn
    have hge : t ≤ d := Nat.le_of_not_lt fun g => hmin d hud g ⟨z, had⟩
    have hz0 := lapTally_none u (fun s => ActiveCrossing s z) (t-u) fun k hk ha =>
      hmin (u+k) (by omega) (by omega) ⟨z, ha⟩
    by_cases e : d = t
    · rw [e] at h2; omega
    · have e' : d - u = (t - u) + 1 := by omega
      have hle := bit_le_one (fun s => ActiveCrossing s z) (u+(t-u))
      rw [e', lapTally_step] at h2
      omega
  have single : ∀ s, u ≤ s → s < d → ActiveCrossing s z → visitCount (lapIter s Parity.blank) (z,0) = 1 := by
    intro s hs hsd ha
    rcases double_profile hd s hs (by omega) (by omega) with g | g
    · exact g.2
    · exact absurd ha g.1
  exact ⟨t, z, m, d, hz, ⟨by omega, heven, htv, hmin, hact, hact', single t hut (by omega) hact,
    single (t+1) (by omega) htd hact'⟩, hd, htd⟩

end TurmiteLean.Highways.PlateauSixteenLap
