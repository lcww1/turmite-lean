import TurmiteLean.Highways.PlateauTwelveLap.OrientationCounts

/-!
# Both reflected loops and the general north-weight bound

Statements about two odd returns u < v of the actual blank LLRR history with equal return data, for an arbitrary
positive separation v - u. The count conventions are those of `OrientationCounts`: tallies and weights run over the laps
t with u ≤ t < v, and rotors and loops are read in the tiling before the lap at t.

**Notation.** O = (0, 0) and D = v - u. The direction A is west with X = (-1, 0) and block `left`, or east with
X = (1, 0) and block `right`; B is the other direction. w and e are the weights of O toward A and B, r and s the outward
and south weights of X, U and T the tallies of visits and of double visits to X in the block of A, d the tally of double
visits to O in the block of B, L the tally of the loop in direction A, and Q the north weight at a fixed column of row
zero.

* `west_paired_outward_bound`, `east_paired_outward_bound`: 2 T ≤ r.
* `loop_count_lower_bounds`: 2 D ≤ 4 L + w + e, for both choices of A.
* `north_plus_loops_le`: Q plus both loop tallies is at most D. This one is more general than the rest of the file: it
  holds for every window u ≤ v of the blank history, with no parity condition and no equality of return data.
* `both_reflected_loops`: each of the two loops is present before some lap t with u ≤ t < v.
* `origin_weights_strict`: 0 < w < D and 0 < e < D.
* `north_weight_le_half_origin`: 2 Q ≤ w + e, at every column.
* `north_weight_deficit`: Q + 2 ≤ D, and Q + 4 ≤ D if 4 divides D.
* `north_weight_with_south`: 4 Q + 2 (sum of both s) ≤ 3 (w + e) + (sum of both r).

**Scope.** Apart from `north_plus_loops_le`, all statements assume that u and v are odd, that u < v and that the return
data are equal. There is no upper bound on v - u and no assumption on first contacts or slides. It is not shown that such
u and v exist, and no separation is excluded here. The two loops are found separately from the rotor table, with no
left-right symmetry of the history. No stage is evaluated.

**Route.** *Paired bound.* The laps t and t + 1 with t even use the south side of X together. If one of them has a double
visit to X in the block of A, the other reads the rotor of B: a double visit advances the symbol by two, and a double
visit starts at the first symbol of its block, which is not reached from inside that block by a positive visit. At the
rotor of B the south side of X is paired with its outward side, so both laps use the outward side. The remaining laps u
and v - 1 are paired through v, whose tiling is that of u.

*Loop counts.* O and its neighbours are off the return mask, so their symbols at u and v agree and the count identities
apply. With 2 T ≤ r they give 2 U ≥ w, and U ≤ L + d gives the lower bound for L. A loop leaves all north sides of row
zero unused and the two loops exclude each other, which gives the upper bound for Q.

*Existence.* If w + e < 2 D both loop tallies are positive. Otherwise w = e = D. Then 2 s ≥ D + r on both sides, while a
lap uses at most one of the two south sides, so both outward weights vanish. The west neighbour is then visited exactly
once on every lap, and D ≥ 4, so its symbol is 0 before one of the first four laps. `west_loop_trigger` gives a west loop
there or one lap later, and a west loop leaves the east side of O unused, a contradiction.
-/

namespace TurmiteLean.Highways.PlateauTwelveLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauSeparation
open Classical

/-! ## Contributions of one lap -/

/-- The contribution of the lap at u + k to a tally. -/
private noncomputable def slot (u k : Nat) (P : Nat → Prop) : Nat := if P (u+k) then 1 else 0

private theorem tally_succ (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + slot u n P := rfl

private theorem indSum_succ (u : Nat) (p : LatticeHalfEdge) (n : Nat) :
    indSum u p (n+1) = indSum u p n + ind u n p := rfl

private theorem slot_one {u k : Nat} {P : Nat → Prop} (h : P (u+k)) : slot u k P = 1 := ite_eq_left h

private theorem slot_zero {u k : Nat} {P : Nat → Prop} (h : ¬ P (u+k)) : slot u k P = 0 := ite_eq_right h

private theorem slot_congr {u k u' k' : Nat} {P : Nat → Prop} (h : P (u+k) ↔ P (u'+k')) :
    slot u k P = slot u' k' P := by
  by_cases h' : P (u'+k')
  · rw [slot_one h', slot_one (h.mpr h')]
  · rw [slot_zero h', slot_zero fun g => h' (h.mp g)]

/-- A positive tally has a witness in its window. -/
private theorem tally_witness (u : Nat) (P : Nat → Prop) :
    ∀ n, 0 < lapTally u P n → ∃ k, k < n ∧ P (u+k) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro h
    by_cases hP : P (u+n)
    · exact ⟨n, Nat.lt_succ_self n, hP⟩
    · rw [tally_succ, slot_zero hP] at h
      obtain ⟨k, hk, hk'⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩

private theorem indSum_le (u : Nat) (p : LatticeHalfEdge) : ∀ n, indSum u p n ≤ n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := indSum_succ u p n
    have := ind_le_one u n p
    omega

private theorem ind_le_indSum (u : Nat) (p : LatticeHalfEdge) : ∀ n k, k < n → ind u k p ≤ indSum u p n := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    have := indSum_succ u p n
    rcases (show k < n ∨ k = n by omega) with hk' | rfl
    · have := ih k hk'
      omega
    · omega

private theorem indSum_lt (u : Nat) (p : LatticeHalfEdge) : ∀ n k, k < n → ind u k p = 0 → indSum u p n < n := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk h0
    have := indSum_succ u p n
    have := ind_le_one u n p
    have := indSum_le u p n
    rcases (show k < n ∨ k = n by omega) with hk' | rfl
    · have := ih k hk' h0
      omega
    · omega

/-! ## Endpoint equalities -/

private theorem tiling_eq (u v : Nat) (h : BlankReturnDataEq u v) :
    tiling (lapIter v Parity.blank) = tiling (lapIter u Parity.blank) := by
  funext x
  rw [tiling_apply, tiling_apply, h.2.1 x]

private theorem visitCount_two_congr {σ τ : SymbolField} (h : tiling σ = tiling τ) (x : Cell) :
    visitCount σ x = 2 ↔ visitCount τ x = 2 := by
  rw [visitCount_two_iff, visitCount_two_iff]
  unfold OnGamma
  rw [h]

private theorem symbol_eq (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int)
    (hx : ¬ returnMask u v (i,0)) : lapIter v Parity.blank (i,0) = lapIter u Parity.blank (i,0) := by
  rw [field_eq_toggle u v hu hv h]
  exact toggleOn_of_not _ hx

/-! ## The paired outward bounds -/

private theorem switch_table : ∀ (a : Symbol) (b : Rotor), rotorOf a = b → rotorOf (a + increment 2) ≠ b := by
  intro a b h
  subst h
  revert a
  decide

/-- A positive visit that ends at an even symbol started in the other block. -/
private theorem enter_table : ∀ (a : Symbol) (m : Fin 3), m.val ≠ 0 → parity (a + increment m.val) = 0 →
    rotorOf a ≠ rotorOf (a + increment m.val) := by decide

private theorem ind_paired (u k : Nat) (x : Cell) {s s' : Side}
    (h : (tiling (lapIter (u+k) Parity.blank) x).mate s = s') : ind u k ⟨x,s'⟩ = ind u k ⟨x,s⟩ := by
  subst h
  exact gammaIndicator_mate _ x s

/-- **One mirror pair.** Let the side o of (i, 0) be paired with south at the rotor other than b. Of two laps t, t + 1
with t even at most one has a double visit to (i, 0) in the block b, and then both use the side o. -/
private theorem pair_outward (u k : Nat) (hk : (u+k) % 2 = 0) (i : Int) (b : Rotor) (o : Side)
    (hB : ∀ j, rotorOf (lapIter (u+j) Parity.blank (i,0)) ≠ b → ind u j ⟨(i,0),o⟩ = ind u j ⟨(i,0),Side.south⟩) :
    2 * (slot u k (blockDouble (i,0) b) + slot u (k+1) (blockDouble (i,0) b)) ≤
      ind u k ⟨(i,0),o⟩ + ind u (k+1) ⟨(i,0),o⟩ := by
  have hm : OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.south⟩ ↔
      OnGamma (lapIter (u+(k+1)) Parity.blank) ⟨(i,0),Side.south⟩ := mirror_pairing (u+k) hk i
  by_cases h0 : blockDouble (i,0) b (u+k)
  · have g := (visitCount_two_iff _ _).mp h0.2
    have hr : rotorOf (lapIter (u+(k+1)) Parity.blank (i,0)) ≠ b := by
      have hv : vis u k (i,0) = 2 := h0.2
      rw [symbol_step, hv]
      exact switch_table _ b h0.1
    have s0 := slot_one h0
    have s1 : slot u (k+1) (blockDouble (i,0) b) = 0 := slot_zero fun h1 => hr h1.1
    have i0 := (ind_one_iff u k _).mpr (g o)
    have i1 := (ind_one_iff u (k+1) _).mpr (hm.mp (g Side.south))
    have e1 := hB (k+1) hr
    omega
  · have s0 := slot_zero h0
    by_cases h1 : blockDouble (i,0) b (u+(k+1))
    · have g := (visitCount_two_iff _ _).mp h1.2
      have i0 := (ind_one_iff u k _).mpr (hm.mpr (g Side.south))
      have hr : rotorOf (lapIter (u+k) Parity.blank (i,0)) ≠ b := by
        have ns := ind_ns u k (i,0)
        have hp := stageH1 Parity.blank blank_blockAligned (u+(k+1)) (i,0) h1.2
        have hb := h1.1
        rw [symbol_step] at hp hb
        rw [← hb]
        exact enter_table _ ⟨vis u k (i,0), Nat.lt_succ_of_le (visitCount_le_two _ (i,0))⟩
          (show vis u k (i,0) ≠ 0 by omega) hp
      have s1 := slot_one h1
      have i1 := (ind_one_iff u (k+1) _).mpr (g o)
      have e0 := hB k hr
      omega
    · have s1 := slot_zero h1
      omega

/-- The mirror pairs in the interior of a window that starts at an odd lap; the lap u itself is left unpaired. -/
private theorem interior_outward (u : Nat) (hu : u % 2 = 1) (i : Int) (b : Rotor) (o : Side)
    (hB : ∀ j, rotorOf (lapIter (u+j) Parity.blank (i,0)) ≠ b → ind u j ⟨(i,0),o⟩ = ind u j ⟨(i,0),Side.south⟩) :
    ∀ m, 2 * lapTally u (blockDouble (i,0) b) (2*m+1) + ind u 0 ⟨(i,0),o⟩ ≤
      indSum u ⟨(i,0),o⟩ (2*m+1) + 2 * slot u 0 (blockDouble (i,0) b) := by
  intro m
  induction m with
  | zero =>
    show 2 * (0 + slot u 0 (blockDouble (i,0) b)) + ind u 0 ⟨(i,0),o⟩ ≤
      0 + ind u 0 ⟨(i,0),o⟩ + 2 * slot u 0 (blockDouble (i,0) b)
    omega
  | succ m ih =>
    have h := pair_outward u (2*m+1) (by omega) i b o hB
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega]
    simp only [tally_succ _ _ (2*m+1+1), tally_succ _ _ (2*m+1), indSum_succ _ _ (2*m+1+1), indSum_succ _ _ (2*m+1)]
    omega

private theorem paired_outward_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (b : Rotor) (o : Side)
    (hB : ∀ j, rotorOf (lapIter (u+j) Parity.blank (i,0)) ≠ b → ind u j ⟨(i,0),o⟩ = ind u j ⟨(i,0),Side.south⟩) :
    2 * lapTally u (blockDouble (i,0) b) (v-u) ≤ edgeWeight u v ⟨(i,0),o⟩ := by
  obtain ⟨m, hm⟩ : ∃ m, v - u = 2*m+1+1 := ⟨(v-u)/2 - 1, by omega⟩
  have hv' : u + (2*m+1+1) = v := by omega
  have ht := tiling_eq u v h
  -- The lap at v has the outward use and the double visit of the lap at u.
  have hd : slot u (2*m+1+1) (blockDouble (i,0) b) = slot u 0 (blockDouble (i,0) b) := by
    apply slot_congr
    rw [hv', Nat.add_zero]
    unfold blockDouble
    rw [h.2.1 (i,0), visitCount_two_congr ht]
  have hs : ind u (2*m+1+1) ⟨(i,0),o⟩ = ind u 0 ⟨(i,0),o⟩ := by
    unfold ind gammaIndicator OnGamma
    rw [hv', Nat.add_zero, ht]
  have h1 := interior_outward u hu i b o hB m
  have h2 := pair_outward u (2*m+1) (by omega) i b o hB
  rw [edgeWeight_eq u v (Nat.le_of_lt huv), hm, tally_succ, indSum_succ]
  omega

private theorem west_outward_south (u j : Nat) (h : rotorOf (lapIter (u+j) Parity.blank (-1,0)) ≠ .left) :
    ind u j ⟨(-1,0),Side.west⟩ = ind u j ⟨(-1,0),Side.south⟩ := by
  have hr : rotorOf (lapIter (u+j) Parity.blank (-1,0)) = .right := by
    cases hc : rotorOf (lapIter (u+j) Parity.blank (-1,0))
    · exact absurd hc h
    · rfl
  exact ind_paired u j (-1,0) (by rw [tiling_apply, hr]; decide)

private theorem east_outward_south (u j : Nat) (h : rotorOf (lapIter (u+j) Parity.blank (1,0)) ≠ .right) :
    ind u j ⟨(1,0),Side.east⟩ = ind u j ⟨(1,0),Side.south⟩ := by
  have hr : rotorOf (lapIter (u+j) Parity.blank (1,0)) = .left := by
    cases hc : rotorOf (lapIter (u+j) Parity.blank (1,0))
    · rfl
    · exact absurd hc h
  exact ind_paired u j (1,0) (by rw [tiling_apply, hr]; decide)

/-- **West outward bound.** Between odd returns with equal data the double visits to (-1, 0) in the block {0, 1} number
at most half its west weight. -/
theorem west_paired_outward_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    2 * lapTally u (blockDouble (-1,0) .left) (v-u) ≤ edgeWeight u v ⟨(-1,0),Side.west⟩ :=
  paired_outward_bound u v hu hv huv h (-1) .left Side.west (west_outward_south u)

/-- **East outward bound.** Between odd returns with equal data the double visits to (1, 0) in the block {2, 3} number at
most half its east weight. -/
theorem east_paired_outward_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    2 * lapTally u (blockDouble (1,0) .right) (v-u) ≤ edgeWeight u v ⟨(1,0),Side.east⟩ :=
  paired_outward_bound u v hu hv huv h 1 .right Side.east (east_outward_south u)

/-! ## The loop counts -/

private theorem origin_symbol (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) :
    lapIter v Parity.blank (0,0) = lapIter u Parity.blank (0,0) :=
  symbol_eq u v hu hv h 0 fun hx => (mask_ne u v hu hv h 0 hx).1 rfl

private theorem west_symbol (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) :
    lapIter v Parity.blank (-1,0) = lapIter u Parity.blank (-1,0) :=
  symbol_eq u v hu hv h (-1) fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl

private theorem east_symbol (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) :
    lapIter v Parity.blank (1,0) = lapIter u Parity.blank (1,0) :=
  symbol_eq u v hu hv h 1 fun hx => (mask_ne u v hu hv h 1 hx).2.1 rfl

/-- **Loop counts.** Four times the tally of either loop plus the two horizontal weights of the origin is at least twice
the separation. -/
theorem loop_count_lower_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    2 * (v-u) ≤ 4 * lapTally u WestLoopAt (v-u) +
      edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ ∧
    2 * (v-u) ≤ 4 * lapTally u EastLoopAt (v-u) +
      edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ := by
  have hle := Nat.le_of_lt huv
  have hO := origin_double_counts u v hle (origin_symbol u v hu hv h)
  have hW := west_neighbour_counts u v hle (west_symbol u v hu hv h)
  have hE := east_neighbour_counts u v hle (east_symbol u v hu hv h)
  have bW := (west_orientation_bounds u v hle).2.2
  have bE := (east_orientation_bounds u v hle).2.2
  have pW := west_paired_outward_bound u v hu hv huv h
  have pE := east_paired_outward_bound u v hu hv huv h
  omega

private theorem north_zero (u k : Nat) (h : WestLoopAt (u+k) ∨ EastLoopAt (u+k)) (i : Int) :
    ind u k ⟨(i,0),Side.north⟩ = 0 :=
  (ind_zero_iff u k _).mpr
    (reflected_loop_no_north _ (lapIter_reflect (u+k) _ blank_reflInvariant) h i)

private theorem not_both {t : Nat} (hw : WestLoopAt t) : ¬ EastLoopAt t := fun he =>
  absurd (hw.1.symm.trans he.1) (by decide)

private theorem north_lap (u k : Nat) (i : Int) :
    ind u k ⟨(i,0),Side.north⟩ + slot u k WestLoopAt + slot u k EastLoopAt ≤ 1 := by
  have l := ind_le_one u k ⟨(i,0),Side.north⟩
  by_cases hw : WestLoopAt (u+k)
  · have := slot_one hw
    have := slot_zero (not_both hw)
    have := north_zero u k (Or.inl hw) i
    omega
  · have := slot_zero hw
    by_cases he : EastLoopAt (u+k)
    · have := slot_one he
      have := north_zero u k (Or.inr he) i
      omega
    · have := slot_zero he
      omega

/-- **North uses and loops.** On each lap at most one of the following holds: the lap uses the north side of (i, 0), the
west loop is present, the east loop is present. This holds for every window of the blank history: no parity of u or v, no
equality of return data and no strict inequality is assumed. -/
theorem north_plus_loops_le (u v : Nat) (huv : u ≤ v) (i : Int) :
    edgeWeight u v ⟨(i,0),Side.north⟩ + lapTally u WestLoopAt (v-u) +
      lapTally u EastLoopAt (v-u) ≤ v-u := by
  rw [edgeWeight_eq u v huv]
  generalize v - u = n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := north_lap u n i
    simp only [tally_succ, indSum_succ]
    omega

/-! ## Existence of both loops -/

/-- A lap uses the south side of at most one of the two neighbours of the origin. -/
private theorem souths_lap (u k : Nat) :
    ind u k ⟨(-1,0),Side.south⟩ + ind u k ⟨(1,0),Side.south⟩ ≤ 1 := by
  obtain ⟨a, _, ha⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant (u+k)
  have l1 := ind_le_one u k ⟨(-1,0),Side.south⟩
  have l2 := ind_le_one u k ⟨(1,0),Side.south⟩
  by_cases h1 : ind u k ⟨(-1,0),Side.south⟩ = 1
  · by_cases h2 : ind u k ⟨(1,0),Side.south⟩ = 1
    · have g1 := (ha (-1)).mp ((ind_one_iff u k _).mp h1)
      have g2 := (ha 1).mp ((ind_one_iff u k _).mp h2)
      omega
    · omega
  · omega

private theorem souths_le (u v : Nat) (huv : u ≤ v) :
    edgeWeight u v ⟨(-1,0),Side.south⟩ + edgeWeight u v ⟨(1,0),Side.south⟩ ≤ v-u := by
  rw [edgeWeight_eq u v huv, edgeWeight_eq u v huv]
  generalize v - u = n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := souths_lap u n
    simp only [indSum_succ]
    omega

/-- With the west loop the origin is visited once, through west and south. -/
private theorem west_loop_ports (u k : Nat) (h : WestLoopAt (u+k)) :
    ind u k ⟨(0,0),Side.west⟩ = 1 ∧ ind u k ⟨(0,0),Side.east⟩ = 0 := by
  have hn := north_zero u k (Or.inl h) 0
  have oS := origin_south_one u k
  have ns := ind_ns u k (0,0)
  have ew := ind_ew u k (0,0)
  have hm := ind_paired u k (0,0) h.1
  omega

/-- With the east loop the origin is visited once, through east and south. -/
private theorem east_loop_ports (u k : Nat) (h : EastLoopAt (u+k)) :
    ind u k ⟨(0,0),Side.east⟩ = 1 ∧ ind u k ⟨(0,0),Side.west⟩ = 0 := by
  have hn := north_zero u k (Or.inr h) 0
  have oS := origin_south_one u k
  have ns := ind_ns u k (0,0)
  have ew := ind_ew u k (0,0)
  have hm := ind_paired u k (0,0) h.1
  omega

private theorem four_table : ∀ a : Symbol, a = 0 ∨ a + increment 1 = 0 ∨ a + increment 1 + increment 1 = 0 ∨
    a + increment 1 + increment 1 + increment 1 = 0 := by decide

/-- A cell visited once on each of the first four laps has the symbol 0 before one of them. -/
private theorem zero_in_four (u : Nat) (x : Cell) (h : ∀ k, k < 4 → vis u k x = 1) :
    ∃ k, k < 4 ∧ lapIter (u+k) Parity.blank x = 0 := by
  have s1 := symbol_step u 0 x
  have s2 := symbol_step u 1 x
  have s3 := symbol_step u 2 x
  rw [h 0 (by omega)] at s1
  rw [h 1 (by omega), s1] at s2
  rw [h 2 (by omega), s2] at s3
  rcases four_table (lapIter (u+0) Parity.blank x) with e | e | e | e
  · exact ⟨0, by omega, e⟩
  · exact ⟨1, by omega, s1.trans e⟩
  · exact ⟨2, by omega, s2.trans e⟩
  · exact ⟨3, by omega, s3.trans e⟩

/-- The origin does not use both of its horizontal sides on every lap of the window. -/
private theorem origin_weights_lt (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ < 2 * (v-u) := by
  have hle := Nat.le_of_lt huv
  have hw := indSum_le u ⟨(0,0),Side.west⟩ (v-u)
  have he := indSum_le u ⟨(0,0),Side.east⟩ (v-u)
  rw [← edgeWeight_eq u v hle] at hw he
  apply Classical.byContradiction
  intro hno
  have hW := west_neighbour_counts u v hle (west_symbol u v hu hv h)
  have hE := east_neighbour_counts u v hle (east_symbol u v hu hv h)
  have pW := west_paired_outward_bound u v hu hv huv h
  have pE := east_paired_outward_bound u v hu hv huv h
  have hS := souths_le u v hle
  have hd := (off_mask_four_dvd u v hu hv huv h 0 fun hx => (mask_ne u v hu hv h 0 hx).1 rfl).2
  -- The west neighbour is not left through its west side, and the separation is at least four.
  have r0 : edgeWeight u v ⟨(-1,0),Side.west⟩ = 0 := by omega
  have ew : edgeWeight u v ⟨(0,0),Side.west⟩ = v-u := by omega
  have ee : edgeWeight u v ⟨(0,0),Side.east⟩ = v-u := by omega
  have h4 : 4 ≤ v-u := by omega
  rw [edgeWeight_eq u v hle] at r0 ew ee
  have use : ∀ k, k < v-u → ind u k ⟨(0,0),Side.west⟩ = 1 := by
    intro k hk
    have := ind_le_one u k ⟨(0,0),Side.west⟩
    by_cases h0 : ind u k ⟨(0,0),Side.west⟩ = 0
    · have := indSum_lt u _ (v-u) k hk h0
      omega
    · omega
  have out : ∀ k, k < v-u → ind u k ⟨(-1,0),Side.west⟩ = 0 := by
    intro k hk
    have := ind_le_indSum u ⟨(-1,0),Side.west⟩ (v-u) k hk
    omega
  have inw : ∀ k, k < v-u → ind u k ⟨(-1,0),Side.east⟩ = 1 := fun k hk =>
    (ind_cross u k ⟨(0,0),Side.west⟩).trans (use k hk)
  have noloop : ∀ k, k < v-u → ¬ WestLoopAt (u+k) := by
    intro k hk hl
    have := indSum_lt u _ (v-u) k hk (west_loop_ports u k hl).2
    omega
  obtain ⟨k, hk, hs⟩ := zero_in_four u (-1,0) fun k hk => by
    have := ind_ew u k (-1,0)
    have := inw k (by omega)
    have := out k (by omega)
    omega
  rcases west_loop_trigger (u+k) ((ind_one_iff u k _).mp (inw k (by omega)))
      ((ind_zero_iff u k _).mp (out k (by omega))) hs with ⟨hl, _⟩ | ⟨hl, _⟩
  · exact noloop k (by omega) hl
  · rcases (show k+1 < v-u ∨ u+k+1 = v by omega) with hk' | hk'
    · exact noloop (k+1) hk' hl
    · -- The loop at v is already present at u.
      rw [hk'] at hl
      unfold WestLoopAt at hl
      rw [tiling_eq u v h] at hl
      exact noloop 0 (by omega) hl

/-- **Both loops.** Between odd returns with equal data each reflected loop is present before some lap of the window. -/
theorem both_reflected_loops (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    (∃ t : Nat, u ≤ t ∧ t < v ∧ WestLoopAt t) ∧
    (∃ t : Nat, u ≤ t ∧ t < v ∧ EastLoopAt t) := by
  have hl := loop_count_lower_bounds u v hu hv huv h
  have hlt := origin_weights_lt u v hu hv huv h
  obtain ⟨k, hk, hw⟩ := tally_witness u WestLoopAt (v-u) (by omega)
  obtain ⟨j, hj, he⟩ := tally_witness u EastLoopAt (v-u) (by omega)
  exact ⟨⟨u+k, by omega, by omega, hw⟩, ⟨u+j, by omega, by omega, he⟩⟩

/-- **Strict weights.** Each horizontal side of the origin is used on some lap of the window and omitted on another. -/
theorem origin_weights_strict (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    (0 < edgeWeight u v ⟨(0,0),Side.west⟩ ∧ edgeWeight u v ⟨(0,0),Side.west⟩ < v-u) ∧
    (0 < edgeWeight u v ⟨(0,0),Side.east⟩ ∧ edgeWeight u v ⟨(0,0),Side.east⟩ < v-u) := by
  obtain ⟨⟨t, ht, ht', hw⟩, ⟨s, hs, hs', he⟩⟩ := both_reflected_loops u v hu hv huv h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hs
  have pw := west_loop_ports u k hw
  have pe := east_loop_ports u j he
  have h1 := ind_le_indSum u ⟨(0,0),Side.west⟩ (v-u) k (by omega)
  have h2 := indSum_lt u ⟨(0,0),Side.east⟩ (v-u) k (by omega) pw.2
  have h3 := ind_le_indSum u ⟨(0,0),Side.east⟩ (v-u) j (by omega)
  have h4 := indSum_lt u ⟨(0,0),Side.west⟩ (v-u) j (by omega) pe.2
  rw [edgeWeight_eq u v (Nat.le_of_lt huv), edgeWeight_eq u v (Nat.le_of_lt huv)]
  omega

/-! ## The north weight -/

/-- **North bound.** Twice the north weight at any column of row zero is at most the sum of the two horizontal weights of
the origin. The proof uses the loop counts but not the existence of either loop. -/
theorem north_weight_le_half_origin (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) :
    2 * edgeWeight u v ⟨(i,0),Side.north⟩ ≤
      edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ := by
  have hl := loop_count_lower_bounds u v hu hv huv h
  have hn := north_plus_loops_le u v (Nat.le_of_lt huv) i
  omega

/-- **North deficit.** A north side of row zero is omitted on at least two laps, and on at least four if the separation
is divisible by four. -/
theorem north_weight_deficit (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) :
    edgeWeight u v ⟨(i,0),Side.north⟩ + 2 ≤ v-u ∧
    (4 ∣ (v-u) → edgeWeight u v ⟨(i,0),Side.north⟩ + 4 ≤ v-u) := by
  have hn := north_weight_le_half_origin u v hu hv huv h i
  have hs := origin_weights_strict u v hu hv huv h
  have hd := off_mask_four_dvd u v hu hv huv h 0 fun hx => (mask_ne u v hu hv h 0 hx).1 rfl
  exact ⟨by omega, fun h4 => by omega⟩

/-- **North and south weights.** The form that keeps the south and outward weights of both neighbours of the origin. -/
theorem north_weight_with_south (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) :
    4 * edgeWeight u v ⟨(i,0),Side.north⟩ +
      2 * (edgeWeight u v ⟨(-1,0),Side.south⟩ + edgeWeight u v ⟨(1,0),Side.south⟩) ≤
      3 * (edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩) +
      edgeWeight u v ⟨(-1,0),Side.west⟩ + edgeWeight u v ⟨(1,0),Side.east⟩ := by
  have hle := Nat.le_of_lt huv
  have hO := origin_double_counts u v hle (origin_symbol u v hu hv h)
  have hW := west_neighbour_counts u v hle (west_symbol u v hu hv h)
  have hE := east_neighbour_counts u v hle (east_symbol u v hu hv h)
  have bW := (west_orientation_bounds u v hle).2.2
  have bE := (east_orientation_bounds u v hle).2.2
  have hn := north_plus_loops_le u v hle i
  omega

end TurmiteLean.Highways.PlateauTwelveLap
