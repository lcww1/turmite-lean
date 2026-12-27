import TurmiteLean.Highways.PlateauBoundary.StrongerSeparation

/-!
# The equality case D = 8V + 6 of the separation bound

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, and D = v - u. Weights and tallies cover
the laps of [u, v), and columns are signed physical `Int` coordinates on row zero, negative to the west.

**Notation.**
* V = `rayRises u v true + rayRises u v false`, the sum of the cumulative level rises on the west and east rays.
* F is the sum of the tallies of `CrossesRay (-2)` and `CrossesRay 2`, the odd crossings at distance at least three.
* a = `columnLevel u v (-2)`, b = `columnLevel u v 2` and s = a + b.
* x and y are the tallies of the marks: double visits to (-1, 0) from the block `left`, and to (1, 0) from the block `right`.
* dL and dR are the tallies of double visits to the origin from the blocks `left` and `right`. With south, the origin pairs
  west in the block `left` and east in the block `right`.
* *Tight* means 4V = F + 2s, equality in `two_ray_rises_bound`.

**Results**, all under the hypothesis D = 8V + 6.
* `six_equality_profiles`: both horizontal weights of the origin are 4(V + 1), dL = dR = 1, and (a, b, x, y) is (1, 0, 1, 0)
  or (0, 1, 0, 1), both with F + 2 = 4V, or (0, 0, 0, 0) with F = 4V + 2. This part is arithmetic in the inherited bounds.
* `six_equality_unmarked`: the two marked profiles do not occur.
* `six_equality_zero_profile`: hence the third profile holds.

**Route for the marked profiles.** Take a west mark. As dL = dR = 1, the mate of the marked lap is the only double visit to the
origin from the block `left`, and it crosses row zero at -1. The marked profile is tight and b = 0. The charge at the near end
of the east ray, or at the outer end of the west ray if the east ray has no large column, gives a lap that crosses at 1 and
visits the origin twice from the block `left`. A lap has only one odd crossing, so this is a contradiction. An east mark is
excluded in the same way with the signs and blocks exchanged.

**Scope.** The only hypotheses are that u and v are odd, u < v, the return data agree, and D = 8V + 6. Nothing is assumed about
contiguity of large columns, marks, the occupied rays, the size of D or tightness. The remaining profile is a necessary
condition. It is not shown that it occurs, nor that it does not.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## The arithmetic of the profiles -/

/-- The linear arithmetic of the profiles, in the notation of the module header. W and E are the west and east weights of the
origin. -/
private theorem profile_arithmetic {D V F W E dL dR a b x y : Nat}
    (heq : D = 8 * V + 6)
    (oR : 4 * dR + 2 * D = 3 * W + E) (oL : 4 * dL + 2 * D = W + 3 * E)
    (balance : 2 * F + (dL + dR) + 12 * (a + b) = D + 4 * (x + y))
    (rises : 4 * V ≤ F + 2 * (a + b))
    (marked : 2 * (x + y) ≤ dL + dR)
    (xa : x ≤ 2 * a) (yb : y ≤ 2 * b) (xs : x ≤ a + b) (ys : y ≤ a + b)
    (gW : 4 * (V + 1) ≤ W) (gE : 4 * (V + 1) ≤ E)
    (gap : a + b = 0 → 4 * V + 2 ≤ F) :
    W = 4 * (V + 1) ∧ E = 4 * (V + 1) ∧ dL = 1 ∧ dR = 1 ∧
    ((a = 1 ∧ b = 0 ∧ x = 1 ∧ y = 0 ∧ F + 2 = 4 * V) ∨
     (a = 0 ∧ b = 1 ∧ x = 0 ∧ y = 1 ∧ F + 2 = 4 * V) ∨
     (a = 0 ∧ b = 0 ∧ x = 0 ∧ y = 0 ∧ F = 4 * V + 2)) := by
  have sum : W + E = D + (dL + dR) := by omega
  have two : 2 ≤ dL + dR := by omega
  have key : dL + dR = 2 ∧
      ((a = 1 ∧ b = 0 ∧ x = 1 ∧ y = 0 ∧ F + 2 = 4 * V) ∨
       (a = 0 ∧ b = 1 ∧ x = 0 ∧ y = 1 ∧ F + 2 = 4 * V) ∨
       (a = 0 ∧ b = 0 ∧ x = 0 ∧ y = 0 ∧ F = 4 * V + 2)) := by
    clear oR oL gW gE sum
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have g := gap (by omega)
        omega
      · clear gap
        have b1 : b = 1 := by omega
        omega
    · clear gap
      by_cases hb : b = 0
      · have a1 : a = 1 := by omega
        omega
      · omega
  obtain ⟨d2, profile⟩ := key
  refine ⟨?_, ?_, ?_, ?_, profile⟩ <;> clear profile balance rises marked gap <;> omega

/-- **The equality profiles.** If v - u = 8V + 6, the origin has both horizontal weights 4(V + 1) and one double visit from each
block, and the levels at ±2, the marks and F have one of three profiles: a west mark, an east mark, or none. -/
theorem six_equality_profiles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 6) :
    let V := rayRises u v true + rayRises u v false
    let F := lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u)
    let a := columnLevel u v (-2)
    let b := columnLevel u v 2
    let x := lapTally u (blockDouble (-1,0) .left) (v-u)
    let y := lapTally u (blockDouble (1,0) .right) (v-u)
    edgeWeight u v ⟨(0,0),Side.west⟩ = 4 * (V + 1) ∧
    edgeWeight u v ⟨(0,0),Side.east⟩ = 4 * (V + 1) ∧
    lapTally u (blockDouble (0,0) .left) (v-u) = 1 ∧
    lapTally u (blockDouble (0,0) .right) (v-u) = 1 ∧
    ((a = 1 ∧ b = 0 ∧ x = 1 ∧ y = 0 ∧ F + 2 = 4 * V) ∨
     (a = 0 ∧ b = 1 ∧ x = 0 ∧ y = 1 ∧ F + 2 = 4 * V) ∨
     (a = 0 ∧ b = 0 ∧ x = 0 ∧ y = 0 ∧ F = 4 * V + 2)) := by
  intro V F a b x y
  have off : ¬ returnMask u v (0,0) := fun hx => (mask_ne u v hu hv h 0 hx).1 rfl
  have same : lapIter v Parity.blank (0,0) = lapIter u Parity.blank (0,0) := by
    rw [field_eq_toggle u v hu hv h]
    exact toggleOn_of_not _ off
  have counts := origin_double_counts u v (Nat.le_of_lt huv) same
  have weights := origin_rise_bounds u v hu hv huv h
  have outW : edgeWeight u v ⟨(-1,0),Side.west⟩ = 4 * columnLevel u v (-2) := by
    have w := directional_outward_weight u v hu hv huv h (-2) (by decide) (by decide)
    rw [rayBlock_neg (by decide), ite_eq_left (by decide)] at w
    exact w
  have outE : edgeWeight u v ⟨(1,0),Side.east⟩ = 4 * columnLevel u v 2 := by
    have e := directional_outward_weight u v hu hv huv h 2 (by decide) (by decide)
    rw [rayBlock_pos (by decide), ite_eq_right (by decide)] at e
    exact e
  have pW := west_paired_outward_bound u v hu hv huv h
  have pE := east_paired_outward_bound u v hu hv huv h
  have sW := west_marked_spacing u v hu hv huv h
  have sE := east_marked_spacing u v hu hv huv h
  rw [outW] at pW sW sE
  rw [outE] at pE sW sE
  exact profile_arithmetic heq counts.1 counts.2
    (ray_crossings_balance u v hu hv huv h (-2) 2 (by decide) (by decide))
    (two_ray_rises_bound u v hu hv huv h)
    (general_marked_double_bound u v hu hv huv h)
    (by omega) (by omega) (by omega) (by omega)
    weights.1 weights.2
    (zero_rise_gap u v hu hv huv h)

/-! ## Tallies -/

open Classical in
private theorem tally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + (if P (u+n) then 1 else 0) := rfl

/-- A positive tally has a witness in its window. -/
private theorem tally_witness (u : Nat) (P : Nat → Prop) :
    ∀ n, 0 < lapTally u P n → ∃ t, u ≤ t ∧ t < u + n ∧ P t
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n+1, h => by
    by_cases hP : P (u+n)
    · exact ⟨u+n, by omega, by omega, hP⟩
    · rw [tally_step, ite_eq_right hP] at h
      obtain ⟨t, h1, h2, h3⟩ := tally_witness u P n h
      exact ⟨t, h1, by omega, h3⟩

/-- A lap with P makes the tally positive. -/
private theorem tally_pos (u : Nat) (P : Nat → Prop) (t : Nat) (ht : u ≤ t) (hP : P t) :
    ∀ n, t < u + n → 0 < lapTally u P n
  | 0, h => by omega
  | n+1, h => by
    rw [tally_step]
    by_cases e : t = u + n
    · rw [← e, ite_eq_left hP]
      omega
    · have := tally_pos u P t ht hP n (by omega)
      omega

/-- With a tally of at most one, any two laps with P in the window agree. -/
private theorem tally_unique (u : Nat) (P : Nat → Prop) (p q : Nat) (hp : u ≤ p) (hq : u ≤ q) (hP : P p) (hQ : P q) :
    ∀ n, lapTally u P n ≤ 1 → p < u + n → q < u + n → p = q
  | 0, _, h, _ => by omega
  | n+1, h1, h2, h3 => by
    rw [tally_step] at h1
    by_cases e : p = u + n
    · by_cases e' : q = u + n
      · omega
      · have := tally_pos u P q hq hQ n (by omega)
        rw [← e, ite_eq_left hP] at h1
        omega
    · by_cases e' : q = u + n
      · have := tally_pos u P p hp hP n (by omega)
        rw [← e', ite_eq_left hQ] at h1
        omega
      · exact tally_unique u P p q hp hq hP hQ n (by omega) (by omega) (by omega)

private theorem window_witness (u v : Nat) (huv : u < v) (P : Nat → Prop) (h : 0 < lapTally u P (v-u)) :
    ∃ t, u ≤ t ∧ t < v ∧ P t := by
  obtain ⟨t, h1, h2, h3⟩ := tally_witness u P (v-u) h
  exact ⟨t, h1, by omega, h3⟩

private theorem window_unique (u v : Nat) (P : Nat → Prop) (h : lapTally u P (v-u) = 1)
    (p q : Nat) (hp : u ≤ p) (hpv : p < v) (hq : u ≤ q) (hqv : q < v) (hP : P p) (hQ : P q) : p = q :=
  tally_unique u P p q hp hq hP hQ (v-u) (by omega) (by omega) (by omega)

/-! ## The crossing of the origin double beside a mark -/

/-- A double visit uses the south side. -/
private theorem double_south (t : Nat) (x : Cell) (b : Rotor) (hd : blockDouble x b t) :
    OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩ := by
  have k : _ = visitCount (lapIter t Parity.blank) x := ind_ns t 0 x
  rw [hd.2] at k
  have n1 := ind_le_one t 0 ⟨x,Side.north⟩
  have s1 := ind_le_one t 0 ⟨x,Side.south⟩
  exact (ind_one_iff t 0 ⟨x,Side.south⟩).mp (by omega)

/-- If the origin has one double visit from each block and the neighbour `pairCell b` has a mark, then the origin double from
the block b is at the mate of the marked lap, so it crosses row zero at `pairCell b`. -/
private theorem marked_double_crossing (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (b : Rotor)
    (one : lapTally u (blockDouble (0,0) b) (v-u) = 1)
    (other : lapTally u (blockDouble (0,0) (otherBlock b)) (v-u) = 1)
    (mark : 0 < lapTally u (blockDouble (pairCell b) b) (v-u))
    (t : Nat) (ht : u ≤ t) (htv : t < v) (hd : blockDouble (0,0) b t) :
    OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩ := by
  obtain ⟨m, hm, hmv, hX⟩ := window_witness u v huv _ mark
  obtain ⟨hO, hX', -⟩ := marked_double_pair u v hu hv huv h b m hm hmv hX
  obtain ⟨m1, m2, -⟩ := mirrorMate_window u v hu hv huv m hm hmv
  by_cases hs : blockDouble (0,0) b (mirrorMate u v m)
  · have e := window_unique u v _ one t _ ht htv m1 m2 hd hs
    rw [e]
    exact double_south _ _ _ hX'
  · have extra := (single_mate_extra_double u v hu hv huv h b m hm hmv hX hs).1
    obtain ⟨t1, t2, -, t4⟩ := tripleMate_window u v hu hv huv m hm hmv
    have e := window_unique u v _ other m _ hm hmv t1 t2 hO extra
    exact absurd (congrArg (· % 2) e) t4

/-! ## The origin doubles forced by tightness

`origin_table`, `horizontal_table`, `west_charge`, `east_charge`, `unused_of_zero` and `crossing_exists` are copies of the
private declarations of these names in EndCrossings.lean. -/

private theorem origin_table : ∀ r : Rotor,
    (r = .left ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.west) ∨
    (r = .right ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.east) := by
  intro r
  cases r <;> decide

private theorem horizontal_table : ∀ T : Tile,
    (T.mate Side.east = Side.south ∧ T.mate Side.south = Side.east ∧ T.mate Side.west = Side.north) ∨
    (T.mate Side.west = Side.south ∧ T.mate Side.south = Side.west ∧ T.mate Side.east = Side.north) := by
  intro T
  cases T <;> decide

/-- A lap crossing at -1 without the outward side of (-1, 0) and with a north use in row zero visits the origin twice in the
block `right`. -/
private theorem west_charge (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.west⟩)
    (i : Int) (hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) : blockDouble (0,0) .right t := by
  have m := onGamma_mate (lapIter t Parity.blank) (-1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.west⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩ :=
    (onGamma_cross (lapIter t Parity.blank) ⟨(0,0),Side.west⟩).symm
  rcases horizontal_table (tiling (lapIter t Parity.blank) (-1,0)) with ⟨e1, e2, -⟩ | ⟨-, e2, -⟩
  · rw [e2] at m
    have hW := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨-, r⟩ | ⟨r, r'⟩
    · exact absurd hN (reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inl ⟨r, e1⟩) i)
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.east := r'
      rw [r2] at o
      have hE := o.mpr (onGamma_axis _)
      refine ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
  · rw [e2] at m
    exact absurd (m.mpr hs) hw

/-- A lap crossing at 1 without the outward side of (1, 0) and with a north use in row zero visits the origin twice in the
block `left`. -/
private theorem east_charge (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.east⟩)
    (i : Int) (hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) : blockDouble (0,0) .left t := by
  have m := onGamma_mate (lapIter t Parity.blank) (1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.east⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩ :=
    onGamma_cross (lapIter t Parity.blank) ⟨(1,0),Side.west⟩
  rcases horizontal_table (tiling (lapIter t Parity.blank) (1,0)) with ⟨-, e2, -⟩ | ⟨e1, e2, -⟩
  · rw [e2] at m
    exact absurd (m.mpr hs) hw
  · rw [e2] at m
    have hE := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨r, r'⟩ | ⟨-, r⟩
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.west := r'
      rw [r2] at o
      have hW := o.mpr (onGamma_axis _)
      refine ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
    · exact absurd hN (reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inr ⟨r, e1⟩) i)

/-- A half-edge of weight zero is not used on any lap of [u, v). -/
private theorem unused_of_zero (u v : Nat) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (by omega)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

private theorem crossing_exists (t : Nat) :
    ∃ a : Int, a % 2 = 1 ∧ OnGamma (lapIter t Parity.blank) (axisHalfEdge a) := by
  obtain ⟨a, ha, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  exact ⟨a, ha, (hiff a).mpr (Or.inr rfl)⟩

/-- No lap crosses row zero at both neighbours of the origin. -/
private theorem not_both_neighbours (t : Nat) (hW : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (hE : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩) : False := by
  obtain ⟨a, -, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have w := (hiff (-1)).mp hW
  have e := (hiff 1).mp hE
  omega

/-- A large column has positive level. -/
private theorem large_level_pos (u v : Nat) (i : Int) (l : LargeColumn u v i) : 1 ≤ columnLevel u v i := by
  have := l.2.2
  unfold columnLevel
  omega

section Forced
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (tight : 4 * (rayRises u v true + rayRises u v false) =
    lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
    2 * (columnLevel u v (-2) + columnLevel u v 2))
include hu hv huv h tight

/-- In the tight case with level zero at 2, some lap crosses at 1 and visits the origin twice from the block `left`. The lap
uses the link at the near end of the east ray, or at the outer end of the west ray if no large column lies to the east. -/
private theorem east_crossing_double (hb : columnLevel u v 2 = 0) :
    ∃ t, u ≤ t ∧ t < v ∧ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩ ∧ blockDouble (0,0) .left t := by
  have far : ¬ LargeColumn u v 2 := fun l => by
    have := large_level_pos u v 2 l
    omega
  have zero := (neighbour_outward_zero u v hu hv huv h).2 far
  by_cases hex : ∃ k : Int, LargeColumn u v k ∧ 0 < k
  · obtain ⟨k, hk, hk0⟩ := hex
    obtain ⟨i, z, hn, hi⟩ := (near_end_exists u v huv k hk).2 hk0
    have pos := large_level_pos u v i hn.1
    have even := hn.1.2.1
    have ne : i ≠ 2 := fun e => far (e ▸ hn.1)
    have hd : i ≤ -4 ∨ 4 ≤ i := by omega
    have c := (tight_near_charge u v hu hv huv h tight i z hn hd).1
    obtain ⟨t, ht, htv, hl⟩ := window_witness u v huv (linkAlone i z) (by unfold linkCount at c; omega)
    obtain ⟨a, ha, hc⟩ := crossing_exists t
    obtain ⟨hN, hs⟩ := (near_link_iff u v hu hv huv h i z hn hd t ht htv a ha hc).mp hl
    have e : a = 1 := by omega
    subst e
    exact ⟨t, ht, htv, hc, east_charge t hc (unused_of_zero u v _ zero t ht htv) i hN⟩
  · have neg : ∀ k : Int, LargeColumn u v k → k < 0 := fun k hk => by
      have := hk.1
      have : ¬ 0 < k := fun g => hex ⟨k, hk, g⟩
      omega
    obtain ⟨w, hw⟩ := large_column_exists u v hu hv huv h
    obtain ⟨i, z, ho, hi⟩ := (outer_end_exists u v huv w hw).1 (neg w hw)
    have pos := large_level_pos u v i ho.1
    have c := (tight_outer_charge u v hu hv huv h tight i z ho fun k hk => by
      rw [rayBlock_neg (neg k hk), rayBlock_neg hi]).1
    obtain ⟨t, ht, htv, hl⟩ := window_witness u v huv (linkAlone i z) (by unfold linkCount at c; omega)
    obtain ⟨a, ha, hc⟩ := crossing_exists t
    obtain ⟨hN, hs⟩ := (outer_link_iff u v hu hv huv h i z ho t ht htv a ha hc).mp hl
    have e : a = 1 := by
      apply Classical.byContradiction
      intro hne
      rcases active_crossing_adjacent_large u v hu hv huv h t ht htv a ⟨by omega, hc⟩ with l | l
      · have := neg _ l
        omega
      · have := neg _ l
        omega
    subst e
    exact ⟨t, ht, htv, hc, east_charge t hc (unused_of_zero u v _ zero t ht htv) i hN⟩

/-- In the tight case with level zero at -2, some lap crosses at -1 and visits the origin twice from the block `right`. This is
`east_crossing_double` with the signs and blocks exchanged. -/
private theorem west_crossing_double (ha : columnLevel u v (-2) = 0) :
    ∃ t, u ≤ t ∧ t < v ∧ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩ ∧ blockDouble (0,0) .right t := by
  have far : ¬ LargeColumn u v (-2) := fun l => by
    have := large_level_pos u v (-2) l
    omega
  have zero := (neighbour_outward_zero u v hu hv huv h).1 far
  by_cases hex : ∃ k : Int, LargeColumn u v k ∧ k < 0
  · obtain ⟨k, hk, hk0⟩ := hex
    obtain ⟨i, z, hn, hi⟩ := (near_end_exists u v huv k hk).1 hk0
    have pos := large_level_pos u v i hn.1
    have even := hn.1.2.1
    have ne : i ≠ -2 := fun e => far (e ▸ hn.1)
    have hd : i ≤ -4 ∨ 4 ≤ i := by omega
    have c := (tight_near_charge u v hu hv huv h tight i z hn hd).1
    obtain ⟨t, ht, htv, hl⟩ := window_witness u v huv (linkAlone i z) (by unfold linkCount at c; omega)
    obtain ⟨a, hodd, hc⟩ := crossing_exists t
    obtain ⟨hN, hs⟩ := (near_link_iff u v hu hv huv h i z hn hd t ht htv a hodd hc).mp hl
    have e : a = -1 := by omega
    subst e
    exact ⟨t, ht, htv, hc, west_charge t hc (unused_of_zero u v _ zero t ht htv) i hN⟩
  · have pos' : ∀ k : Int, LargeColumn u v k → 0 < k := fun k hk => by
      have := hk.1
      have : ¬ k < 0 := fun g => hex ⟨k, hk, g⟩
      omega
    obtain ⟨w, hw⟩ := large_column_exists u v hu hv huv h
    obtain ⟨i, z, ho, hi⟩ := (outer_end_exists u v huv w hw).2 (pos' w hw)
    have pos := large_level_pos u v i ho.1
    have c := (tight_outer_charge u v hu hv huv h tight i z ho fun k hk => by
      rw [rayBlock_pos (pos' k hk), rayBlock_pos hi]).1
    obtain ⟨t, ht, htv, hl⟩ := window_witness u v huv (linkAlone i z) (by unfold linkCount at c; omega)
    obtain ⟨a, hodd, hc⟩ := crossing_exists t
    obtain ⟨hN, hs⟩ := (outer_link_iff u v hu hv huv h i z ho t ht htv a hodd hc).mp hl
    have e : a = -1 := by
      apply Classical.byContradiction
      intro hne
      rcases active_crossing_adjacent_large u v hu hv huv h t ht htv a ⟨by omega, hc⟩ with l | l
      · have := pos' _ l
        omega
      · have := pos' _ l
        omega
    subst e
    exact ⟨t, ht, htv, hc, west_charge t hc (unused_of_zero u v _ zero t ht htv) i hN⟩

end Forced

/-! ## The marked profiles do not occur -/

/-- **No marks.** If v - u = 8V + 6, the levels at ±2 are zero and neither neighbour of the origin has a mark. -/
theorem six_equality_unmarked (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 6) :
    columnLevel u v (-2) + columnLevel u v 2 = 0 ∧
    lapTally u (blockDouble (-1,0) .left) (v-u) +
      lapTally u (blockDouble (1,0) .right) (v-u) = 0 := by
  obtain ⟨-, -, dL, dR, profile⟩ := six_equality_profiles u v hu hv huv h heq
  rcases profile with ⟨ha, hb, hx, -, hF⟩ | ⟨ha, hb, -, hy, hF⟩ | ⟨ha, hb, hx, hy, -⟩
  · obtain ⟨t, ht, htv, hE, hd⟩ := east_crossing_double u v hu hv huv h (by omega) hb
    have hW := marked_double_crossing u v hu hv huv h .left dL dR (Nat.lt_of_lt_of_eq Nat.one_pos hx.symm) t ht htv hd
    exact (not_both_neighbours t hW hE).elim
  · obtain ⟨t, ht, htv, hW, hd⟩ := west_crossing_double u v hu hv huv h (by omega) ha
    have hE := marked_double_crossing u v hu hv huv h .right dR dL (Nat.lt_of_lt_of_eq Nat.one_pos hy.symm) t ht htv hd
    exact (not_both_neighbours t hW hE).elim
  · omega

/-- **The zero profile.** If v - u = 8V + 6, the origin has both horizontal weights 4(V + 1) and one double visit from each block,
the levels at ±2 and the marks are zero, and F = 4V + 2. These are necessary conditions only. -/
theorem six_equality_zero_profile (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 6) :
    let V := rayRises u v true + rayRises u v false
    let F := lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u)
    let a := columnLevel u v (-2)
    let b := columnLevel u v 2
    let x := lapTally u (blockDouble (-1,0) .left) (v-u)
    let y := lapTally u (blockDouble (1,0) .right) (v-u)
    edgeWeight u v ⟨(0,0),Side.west⟩ = 4 * (V + 1) ∧
    edgeWeight u v ⟨(0,0),Side.east⟩ = 4 * (V + 1) ∧
    lapTally u (blockDouble (0,0) .left) (v-u) = 1 ∧
    lapTally u (blockDouble (0,0) .right) (v-u) = 1 ∧
    a = 0 ∧ b = 0 ∧ x = 0 ∧ y = 0 ∧ F = 4 * V + 2 := by
  intro V F a b x y
  obtain ⟨hW, hE, dL, dR, profile⟩ := six_equality_profiles u v hu hv huv h heq
  have zero := (six_equality_unmarked u v hu hv huv h heq).1
  refine ⟨hW, hE, dL, dR, ?_⟩
  rcases profile with ⟨ha, -⟩ | ⟨-, hb, -⟩ | p
  · omega
  · omega
  · exact p

end TurmiteLean.Highways.PlateauBoundary
