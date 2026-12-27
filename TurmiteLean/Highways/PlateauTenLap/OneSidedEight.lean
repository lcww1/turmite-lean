import TurmiteLean.Highways.PlateauTenLap.ExtremeCases

/-!
# Weight eight toward the unmarked side at separation ten

Marked columns are those of `PlateauEightLap.EightMarked`: column 0, or an even column with eight visits on [u, v). By
`ten_lap_one_sided_extremes`, at separation ten the nonzero marked columns all lie on one side of 0. Let w be the weight
of the horizontal side of the origin (0, 0) that points toward the other half, the one without nonzero marks. So w is
the weight of this one edge at the origin: the east side if the marks are at negative columns, the west side if they are
at positive ones. By `ten_lap_origin_weights` it is 4 or 8. This file excludes w = 8.

For any window of ten laps of the blank history:

* `eight_single_visit_pair`: a cell visited at most once per lap and eight times in all meets each symbol j < 4 as the
  pre-visit symbol of two visits whose offsets differ by 4, 5 or 6.

For a window with `BlankReturnDataEq u (u+10)`:

* `ten_lap_delayed_omissions`: if some north half-edge of row zero has weight eight, there are no two offsets a < b < 10
  with 4 ≤ b - a ≤ 6 such that all north sides of row zero are omitted at a or a + 1, and again at b or b + 1.

For odd returns u < v = u + 10 with `BlankReturnDataEq u v`:

* `ten_lap_west_eight_forces_mark`: if the west side of the origin has weight 8, column -2 is marked.
* `ten_lap_east_eight_forces_mark`: if the east side of the origin has weight 8, column 2 is marked.
* `ten_lap_one_sided_weights`: hence w = 4, the opposite side of the origin has weight 8, and the column two steps from
  the origin on that opposite side is marked. The two orientations are the two alternatives of the statement.

**Scope.** Necessary conditions on a pair of returns with equal data. Whether such a pair exists is not addressed. The
case w = 4 is not excluded, so neither is separation ten. Column -2, respectively 2, may itself be the extreme marked
column; nothing is said about which further columns are marked. No stage is evaluated.

**Route.** Over ten laps with eight single visits the visit counter rises by one on all but two laps, so the visits of
ranks d and d + 4 are 4 to 6 laps apart; d is chosen from the actual counter at u. If column -2 is unmarked and the west
side of the origin has weight 8, then (-1, 0) has west weight 0 and east weight 8. At two visits with symbol 0 the west
trigger gives laps without a north use in row zero, each at the visit or one lap later, hence 3 to 7 laps apart. A
nonzero marked column has north weight eight, and two omissions of such a half-edge are 1 or 9 laps apart. A second
omission at lap u + 10 lies outside the window; since the tilings at u and u + 10 agree, it is an omission at u, and the
distance to the first one is again between 3 and 7. The east case uses symbol 2 at (1, 0) and the east trigger; it is
proved separately, and no left-right symmetry of the history is used.
-/

namespace TurmiteLean.Highways.PlateauTenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap

/-! ## Sequences with steps 0 and 1 -/

/-- With steps 0 or 1, the increase from a to b is at most b - a. -/
private theorem unit_step_le (f : Nat → Nat) (m : Nat)
    (hf : ∀ k, k < m → f (k+1) = f k ∨ f (k+1) = f k + 1) (a : Nat) :
    ∀ n, a + n ≤ m → f (a+n) ≤ f a + n := by
  intro n
  induction n with
  | zero => intro _; exact Nat.le_refl _
  | succ n ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := hf (a+n) (by omega)
    rw [← Nat.add_assoc]
    omega

/-- With steps 0 or 1, every value from f 0 up to but excluding f m is left by a unit step. -/
private theorem unit_step_crossing (f : Nat → Nat) (c : Nat) :
    ∀ m, (∀ k, k < m → f (k+1) = f k ∨ f (k+1) = f k + 1) → f 0 ≤ c → c < f m →
      ∃ k, k < m ∧ f k = c ∧ f (k+1) = f k + 1 := by
  intro m
  induction m with
  | zero => intro _ h0 h1; omega
  | succ m ih =>
    intro hf h0 h1
    by_cases hc : c < f m
    · obtain ⟨k, hk, h2, h3⟩ := ih (fun k hk => hf k (by omega)) h0 hc
      exact ⟨k, by omega, h2, h3⟩
    · have h2 := hf m (by omega)
      exact ⟨m, by omega, by omega, by omega⟩

/-! ## Eight single visits in ten laps -/

/-- **Two visits at a given symbol.** Let x be visited at most once on each of the laps u, …, u + 9, and eight times in
all. Then for every j < 4 two of these visits have pre-visit symbol j and are 4, 5 or 6 laps apart. The symbol of x at u
is arbitrary, and no equality of return data is assumed. -/
theorem eight_single_visit_pair (u : Nat) (x : Cell)
    (hvis : ∀ k : Nat, k < 10 → vis u k x ≤ 1)
    (htot : visitTotal u (u+10) x = 8) (j : Nat) (hj : j < 4) :
    ∃ a b : Nat, a < b ∧ b < 10 ∧ 4 ≤ b - a ∧ b - a ≤ 6 ∧
      vis u a x = 1 ∧ (lapIter (u+a) Parity.blank x).val = j ∧
      vis u b x = 1 ∧ (lapIter (u+b) Parity.blank x).val = j := by
  have step : ∀ k, blankVisitTotal (u+(k+1)) x = blankVisitTotal (u+k) x + vis u k x := fun k =>
    Parity.blankVisitTotal_succ (u+k) x
  have hf : ∀ k, k < 10 → blankVisitTotal (u+(k+1)) x = blankVisitTotal (u+k) x ∨
      blankVisitTotal (u+(k+1)) x = blankVisitTotal (u+k) x + 1 := fun k hk => by
    have h1 := step k
    have h2 := hvis k hk
    omega
  have hend := blankVisitTotal_add_visitTotal (show u ≤ u+10 by omega) x
  rw [htot] at hend
  -- The rank d of the first visit at symbol j, from the actual counter at u.
  obtain ⟨d, hd, hdj⟩ : ∃ d, d < 4 ∧ (blankVisitTotal u x + d) % 4 = j :=
    ⟨(j + 4 - blankVisitTotal u x % 4) % 4, by omega, by omega⟩
  obtain ⟨a, ha, a1, a2⟩ := unit_step_crossing (fun k => blankVisitTotal (u+k) x) (blankVisitTotal u x + d) 10 hf
    (Nat.le_add_right _ _) (by show _ < blankVisitTotal (u+10) x; omega)
  obtain ⟨b, hb, b1, b2⟩ := unit_step_crossing (fun k => blankVisitTotal (u+k) x) (blankVisitTotal u x + d + 4) 10 hf
    (by show blankVisitTotal u x ≤ _; omega) (by show _ < blankVisitTotal (u+10) x; omega)
  have lip := unit_step_le (fun k => blankVisitTotal (u+k) x) 10 hf
  -- Visits before a, after b, and between the two.
  have la := lip 0 a (by omega)
  have lb := lip b (10-b) (by omega)
  rw [show b + (10-b) = 10 by omega] at lb
  rw [Nat.zero_add, Nat.add_zero] at la
  have hab : a < b := by
    apply Classical.byContradiction
    intro hn
    have l := lip b (a-b) (by omega)
    have l' := lip 0 b (by omega)
    have l'' := lip a (10-a) (by omega)
    rw [show a + (10-a) = 10 by omega] at l''
    rw [Nat.zero_add, Nat.add_zero] at l'
    omega
  have lab := lip a (b-a) (by omega)
  rw [show a + (b-a) = b by omega] at lab
  have sa := step a
  have sb := step b
  refine ⟨a, b, hab, hb, by omega, by omega, by omega, ?_, by omega, ?_⟩
  · rw [blank_symbol_val_eq_visitTotal_mod_four, a1]; exact hdj
  · rw [blank_symbol_val_eq_visitTotal_mod_four, b1]; omega

/-! ## Two delayed omissions -/

/-- An omission at the later of two laps with equal return data is an omission at the earlier one. -/
private theorem omission_return (u v : Nat) (h : BlankReturnDataEq u v) (p : LatticeHalfEdge)
    (hp : ¬ OnGamma (lapIter v Parity.blank) p) : ¬ OnGamma (lapIter u Parity.blank) p := by
  rwa [onGamma_eq_of_tiling (tiling_eq_of_rotor h.2.1)] at hp

/-- **Delayed omissions.** Let the return data at u and u + 10 agree and let a north half-edge of row zero have weight
eight. Then there are no offsets a < b < 10 with 4 ≤ b - a ≤ 6 such that row zero has no north use at a or a + 1, and
none at b or b + 1. The offset b + 1 may be 10; the omission is then moved to offset 0 by equality of the tilings. -/
theorem ten_lap_delayed_omissions (u : Nat) (h : BlankReturnDataEq u (u+10))
    (i : Int) (hw : edgeWeight u (u+10) ⟨(i,0),Side.north⟩ = 8)
    (a b : Nat) (hab : a < b) (hb : b < 10) (hlo : 4 ≤ b - a) (hhi : b - a ≤ 6)
    (ha0 : NoRowNorth (u+a) ∨ NoRowNorth (u+a+1))
    (hb0 : NoRowNorth (u+b) ∨ NoRowNorth (u+b+1)) :
    False := by
  obtain ⟨A, hA, nA⟩ : ∃ A, (A = a ∨ A = a+1) ∧ NoRowNorth (u+A) :=
    ha0.elim (fun g => ⟨a, Or.inl rfl, g⟩) (fun g => ⟨a+1, Or.inr rfl, g⟩)
  obtain ⟨B, hB, nB⟩ : ∃ B, (B = b ∨ B = b+1) ∧ NoRowNorth (u+B) :=
    hb0.elim (fun g => ⟨b, Or.inl rfl, g⟩) (fun g => ⟨b+1, Or.inr rfl, g⟩)
  by_cases hB10 : B < 10
  · have := ten_lap_omission_distance u _ hw A B (by omega) hB10 (nA i) (nB i)
    omega
  · obtain rfl : B = 10 := by omega
    have n0 := omission_return u (u+10) h _ (nB i)
    have := ten_lap_omission_distance u _ hw 0 A (by omega) (by omega) n0 (nA i)
    omega

/-! ## Weight eight at a horizontal side of the origin -/

/-- Over ten laps let x have eight visits and let the side opposite to s have weight zero, so that s has weight eight.
Then for every symbol j there are two laps, 4 to 6 apart, that use s and not the opposite side, with symbol j at x. -/
private theorem one_sided_pair (u : Nat) (x : Cell) (s : Side)
    (htot : visitTotal u (u+10) x = 8) (hout : edgeWeight u (u+10) ⟨x,s.opposite⟩ = 0) (j : Symbol) :
    ∃ a b : Nat, a < b ∧ b < 10 ∧ 4 ≤ b - a ∧ b - a ≤ 6 ∧
      (OnGamma (lapIter (u+a) Parity.blank) ⟨x,s⟩ ∧ ¬ OnGamma (lapIter (u+a) Parity.blank) ⟨x,s.opposite⟩ ∧
        lapIter (u+a) Parity.blank x = j) ∧
      (OnGamma (lapIter (u+b) Parity.blank) ⟨x,s⟩ ∧ ¬ OnGamma (lapIter (u+b) Parity.blank) ⟨x,s.opposite⟩ ∧
        lapIter (u+b) Parity.blank x = j) := by
  rw [edgeWeight_eq u (u+10) (by omega), Nat.add_sub_cancel_left] at hout
  have hz := indSum_zero_terms u _ 10 hout
  have use : ∀ k, k < 10 → vis u k x = 1 → (lapIter (u+k) Parity.blank x).val = j.val →
      OnGamma (lapIter (u+k) Parity.blank) ⟨x,s⟩ ∧ ¬ OnGamma (lapIter (u+k) Parity.blank) ⟨x,s.opposite⟩ ∧
        lapIter (u+k) Parity.blank x = j := by
    intro k hk hv hs
    have h1 := ind_opp u k x s
    have h2 := hz k hk
    exact ⟨(ind_one_iff u k _).mp (by omega), (ind_zero_iff u k _).mp h2, Fin.ext hs⟩
  obtain ⟨a, b, hab, hb, hlo, hhi, va, sa, vb, sb⟩ := eight_single_visit_pair u x (fun k hk => by
    have h1 := ind_opp u k x s
    have h2 := hz k hk
    have h3 := ind_le_one u k ⟨x,s⟩
    omega) htot j.val j.isLt
  exact ⟨a, b, hab, hb, hlo, hhi, use a (by omega) va sa, use b hb vb sb⟩

/-- At separation ten some north half-edge of row zero, at a nonzero marked column, has weight eight. -/
private theorem exists_north_eight (u : Nat) (hu : u % 2 = 1) (h : BlankReturnDataEq u (u+10)) :
    ∃ i : Int, edgeWeight u (u+10) ⟨(i,0),Side.north⟩ = 8 := by
  obtain ⟨i, hm, hne⟩ := ten_lap_nonzero_mark u (u+10) hu (by omega) (by omega) rfl h
  obtain ⟨hi, h8⟩ := hm.resolve_left hne
  exact ⟨i, (ten_lap_even_weights u (u+10) hu (by omega) (by omega) rfl h i hi hne).2.1.trans h8⟩

/-- **West side.** At separation ten, if the west side of the origin has weight 8, then column -2 is marked. -/
theorem ten_lap_west_eight_forces_mark (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v)
    (hw : edgeWeight u v ⟨(0,0),Side.west⟩ = 8) :
    EightMarked u v (-2) := by
  subst h10
  apply Classical.byContradiction
  intro hno
  -- The outward side of (-1, 0) is an edge of the unmarked column -2.
  have hout : edgeWeight u (u+10) ⟨(-1,0),Side.west⟩ = 0 := by
    have hs : edgeWeight u (u+10) ⟨(-2,0),Side.east⟩ = edgeWeight u (u+10) ⟨(-1,0),Side.west⟩ :=
      edgeWeight_east_west u (u+10) (-2)
    have hd := (off_mask_four_dvd u (u+10) hu hv huv h (-1)
      (ten_lap_origin_weights u (u+10) hu hv huv rfl h).2.1).2
    rcases (ten_lap_even_weights u (u+10) hu hv huv rfl h (-2) (by decide) (by decide)).2.2 with ⟨hm, _⟩ | ⟨_, _, hE, _⟩
    · exact absurd hm hno
    · omega
  have hin : edgeWeight u (u+10) ⟨(-1,0),Side.east⟩ = 8 := (edgeWeight_east_west u (u+10) (-1)).trans hw
  have htot : visitTotal u (u+10) (-1,0) = 8 := by
    rw [visitTotal_eq_east_add_west (Nat.le_of_lt huv), hin, hout]
  obtain ⟨a, b, hab, hb, hlo, hhi, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := one_sided_pair u (-1,0) Side.east htot hout 0
  obtain ⟨i, hN⟩ := exists_north_eight u hu h
  exact ten_lap_delayed_omissions u h i hN a b hab hb hlo hhi
    ((west_loop_trigger (u+a) a1 a2 a3).imp (·.2) (·.2)) ((west_loop_trigger (u+b) b1 b2 b3).imp (·.2) (·.2))

/-- **East side.** At separation ten, if the east side of the origin has weight 8, then column 2 is marked. -/
theorem ten_lap_east_eight_forces_mark (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v)
    (hw : edgeWeight u v ⟨(0,0),Side.east⟩ = 8) :
    EightMarked u v 2 := by
  subst h10
  apply Classical.byContradiction
  intro hno
  -- The outward side of (1, 0) is an edge of the unmarked column 2.
  have hout : edgeWeight u (u+10) ⟨(1,0),Side.east⟩ = 0 := by
    have hs : edgeWeight u (u+10) ⟨(1,0),Side.east⟩ = edgeWeight u (u+10) ⟨(2,0),Side.west⟩ :=
      edgeWeight_east_west u (u+10) 1
    have hd := (off_mask_four_dvd u (u+10) hu hv huv h 1
      (ten_lap_origin_weights u (u+10) hu hv huv rfl h).2.2.1).1
    rcases (ten_lap_even_weights u (u+10) hu hv huv rfl h 2 (by decide) (by decide)).2.2 with ⟨hm, _⟩ | ⟨_, _, _, hW⟩
    · exact absurd hm hno
    · omega
  have hin : edgeWeight u (u+10) ⟨(1,0),Side.west⟩ = 8 := (edgeWeight_east_west u (u+10) 0).symm.trans hw
  have htot : visitTotal u (u+10) (1,0) = 8 := by
    rw [visitTotal_eq_east_add_west (Nat.le_of_lt huv), hin, hout]
  obtain ⟨a, b, hab, hb, hlo, hhi, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := one_sided_pair u (1,0) Side.west htot hout 2
  obtain ⟨i, hN⟩ := exists_north_eight u hu h
  exact ten_lap_delayed_omissions u h i hN a b hab hb hlo hhi
    ((east_loop_trigger (u+a) a1 a2 a3).imp (·.2) (·.2)) ((east_loop_trigger (u+b) b1 b2 b3).imp (·.2) (·.2))

/-! ## The weights at the origin in the one-sided case -/

/-- **One-sided weights.** At separation ten let a and b be marked and let every marked column lie in [a, b]. Either
a < 0 = b, the east side of the origin has weight 4, its west side weight 8, and column -2 is marked; or a = 0 < b, the
west side of the origin has weight 4, its east side weight 8, and column 2 is marked. -/
theorem ten_lap_one_sided_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v)
    (a b : Int) (ha : EightMarked u v a) (hb : EightMarked u v b)
    (hall : ∀ i : Int, EightMarked u v i → a ≤ i ∧ i ≤ b) :
    (a < 0 ∧ b = 0 ∧ edgeWeight u v ⟨(0,0),Side.east⟩ = 4 ∧
      edgeWeight u v ⟨(0,0),Side.west⟩ = 8 ∧ EightMarked u v (-2)) ∨
    (a = 0 ∧ 0 < b ∧ edgeWeight u v ⟨(0,0),Side.west⟩ = 4 ∧
      edgeWeight u v ⟨(0,0),Side.east⟩ = 8 ∧ EightMarked u v 2) := by
  obtain ⟨_, _, _, _, hE, hW, hsum⟩ := ten_lap_origin_weights u v hu hv huv h10 h
  rcases ten_lap_one_sided_extremes u v hu hv huv h10 h a b ha hb hall with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
  · have hE4 : edgeWeight u v ⟨(0,0),Side.east⟩ = 4 := hE.resolve_right fun h8 => by
      have := (hall 2 (ten_lap_east_eight_forces_mark u v hu hv huv h10 h h8)).2
      omega
    have hW8 : edgeWeight u v ⟨(0,0),Side.west⟩ = 8 := by omega
    exact Or.inl ⟨ha0, hb0, hE4, hW8, ten_lap_west_eight_forces_mark u v hu hv huv h10 h hW8⟩
  · have hW4 : edgeWeight u v ⟨(0,0),Side.west⟩ = 4 := hW.resolve_right fun h8 => by
      have := (hall (-2) (ten_lap_west_eight_forces_mark u v hu hv huv h10 h h8)).1
      omega
    have hE8 : edgeWeight u v ⟨(0,0),Side.east⟩ = 8 := by omega
    exact Or.inr ⟨ha0, hb0, hW4, hE8, ten_lap_east_eight_forces_mark u v hu hv huv h10 h hE8⟩

end TurmiteLean.Highways.PlateauTenLap
