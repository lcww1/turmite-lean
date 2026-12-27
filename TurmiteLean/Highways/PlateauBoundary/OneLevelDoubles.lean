import TurmiteLean.Highways.PlateauBoundary.OneLevel

/-!
# The marked mirror pair and the two remaining origin doubles

**Setting.** u < v are odd returns of the blank LLRR history with equal return data. Laps are absolute and lie in [u, v), and
r = `mirrorMate u v m` is the cyclic mate, which pairs v - 1 with u. Columns are signed physical `Int` coordinates on row zero.
V = `rayRises u v true + rayRises u v false` and s = `columnLevel u v (-2) + columnLevel u v 2`.

**Notation.** For a rotor b, X = `pairCell b` is the neighbour (-1, 0) for `left` and (1, 0) for `right`, and
Y = `pairCell (otherBlock b)` is the other neighbour. A mark for b is a lap that visits X twice from the block b. A double of
the origin from b is a lap that visits (0, 0) twice from the block b. A lap crosses at a neighbour if it uses its south side.

**Results.**
* `marked_mate_double_of_le_one`: if the origin has at most one double from `otherBlock b`, then the mate of a mark for b is a
  double of the origin from b. The separation and the levels are arbitrary.
* `eight_equality_marked_pair`: if v - u = 8V + 8 and s = 1, there are b and m such that m is the only mark of either side, and m
  and r form the pair described by `OneLevelPair`. The origin has three doubles from b and one from `otherBlock b`.
* `eight_equality_opposite_double`: in that case, for a mark for b and each parity p, some lap of parity p is a double of the
  origin from b, crosses at Y, and is not a reflected loop.
* `eight_equality_one_doubles`: in that case the doubles of the origin are exactly four distinct laps m, r, e and q. The lap m is
  the one from `otherBlock b`. The laps m and r cross at X, and e (even) and q (odd) cross at Y.

**Route.** The mark m gives an origin double from `otherBlock b`. If its mate failed to give an origin double from b,
`tripleMate u v m` would give a second origin double from `otherBlock b`, of parity opposite to m.
When v - u = 8V + 8 and s = 1, the level opposite the mark is zero, so `tight_zero_side_two_parities` applies there.
A lap crosses at most one of X and Y. This separates the two pairs of witnesses. Opposite parities distinguish the two laps
within each pair. The four distinct laps exhaust the tallies of three and one.

**Scope.** The lap m may be even or odd, and its pair may be the boundary pair, so m < r is not asserted. No order in time of the
four laps is asserted, nor that e and q are mirror mates, nor that every lap crossing at X or Y is a double of the origin. The
history is not assumed periodic. The conclusions for v - u = 8V + 8 are necessary conditions, and the existence of such a pair
u < v is not asserted.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-- The lap m and its mate r lie in [u, v), have different parities and are mates of each other. The lap m visits `pairCell b`
twice from b and the origin twice from `otherBlock b`, and r does so with the blocks exchanged. Both use the south side and the
outward side of `pairCell b`. In [u, v), m is the only mark of either side. -/
def OneLevelPair (u v : Nat) (b : Rotor) (m : Nat) : Prop :=
  let r := mirrorMate u v m
  u ≤ m ∧ m < v ∧ u ≤ r ∧ r < v ∧ m ≠ r ∧ m % 2 ≠ r % 2 ∧ mirrorMate u v r = m ∧
  blockDouble (pairCell b) b m ∧ blockDouble (pairCell b) (otherBlock b) r ∧
  blockDouble (0,0) (otherBlock b) m ∧ blockDouble (0,0) b r ∧
  OnGamma (lapIter m Parity.blank) ⟨pairCell b,Side.south⟩ ∧
  OnGamma (lapIter r Parity.blank) ⟨pairCell b,Side.south⟩ ∧
  OnGamma (lapIter m Parity.blank) ⟨pairCell b,pairSide b⟩ ∧
  OnGamma (lapIter r Parity.blank) ⟨pairCell b,pairSide b⟩ ∧
  (∀ c : Rotor, ∀ t : Nat, u ≤ t → t < v →
    (blockDouble (pairCell c) c t ↔ c = b ∧ t = m))

/-- The lap t lies in [u, v), has parity p, visits the origin twice from b, uses the south side of the neighbour on the side
opposite to b, and is not a reflected loop. -/
def OppositeDouble (u v : Nat) (b : Rotor) (p t : Nat) : Prop :=
  u ≤ t ∧ t < v ∧ t % 2 = p ∧ blockDouble (0,0) b t ∧
  OnGamma (lapIter t Parity.blank) ⟨pairCell (otherBlock b),Side.south⟩ ∧
  ¬ (WestLoopAt t ∨ EastLoopAt t)

/-- The marked pair m, r and the opposite doubles e (even) and q (odd) are four distinct laps, and they are exactly the double
visits to the origin in [u, v). The one from `otherBlock b` is m. Among the double visits to the origin, m and r are those that
use the south side of `pairCell b`, and e and q those that use the south side of `pairCell (otherBlock b)`. -/
def OneLevelDoubles (u v : Nat) (b : Rotor) (m e q : Nat) : Prop :=
  let r := mirrorMate u v m
  OneLevelPair u v b m ∧ OppositeDouble u v b 0 e ∧ OppositeDouble u v b 1 q ∧
  [m,r,e,q].Nodup ∧
  ∀ t : Nat, u ≤ t → t < v →
    (blockDouble (0,0) (otherBlock b) t ↔ t = m) ∧
    (blockDouble (0,0) b t ↔ t = r ∨ t = e ∨ t = q) ∧
    (visitCount (lapIter t Parity.blank) (0,0) = 2 ↔ t = m ∨ t = r ∨ t = e ∨ t = q) ∧
    ((visitCount (lapIter t Parity.blank) (0,0) = 2 ∧
      OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩) ↔ t = m ∨ t = r) ∧
    ((visitCount (lapIter t Parity.blank) (0,0) = 2 ∧
      OnGamma (lapIter t Parity.blank) ⟨pairCell (otherBlock b),Side.south⟩) ↔ t = e ∨ t = q)

/-! ## Tallies -/

open Classical in
/-- Copied from the private `tally_step` in OneLevel.lean. -/
private theorem tally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + (if P (u+n) then 1 else 0) := rfl

/-- A lap with P makes the tally positive. Copied from the private `tally_pos` in OneLevel.lean. -/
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

/-- With a tally of at most one, any two laps with P in the window agree. Copied from the private `tally_unique` in
OneLevel.lean. -/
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

/-- A positive tally has a witness. Adapted from the private `tally_witness` in PlateauSixteenLap/MarkedPairs.lean. -/
private theorem tally_witness (u : Nat) (P : Nat → Prop) : ∀ n, 0 < lapTally u P n →
    ∃ p, u ≤ p ∧ p < u + n ∧ P p := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro h
    by_cases hP : P (u+n)
    · exact ⟨u+n, by omega, by omega, hP⟩
    · rw [tally_step, ite_eq_right hP] at h
      obtain ⟨p, a, b, c⟩ := ih h
      exact ⟨p, a, by omega, c⟩

/-- Distinct witnesses in the window are at most as many as the tally. Adapted from the private `tally_list` in
PlateauSixteenLap/MarkedPairs.lean. -/
private theorem tally_list (u : Nat) (P : Nat → Prop) : ∀ (n : Nat) (L : List Nat), L.Nodup →
    (∀ t, t ∈ L → u ≤ t ∧ t < u + n ∧ P t) → L.length ≤ lapTally u P n := by
  intro n
  induction n with
  | zero =>
    intro L _ h
    cases L with
    | nil => exact Nat.le_refl 0
    | cons a L =>
      have := h a List.mem_cons_self
      omega
  | succ n ih =>
    intro L hL h
    rw [tally_step]
    by_cases hm : u + n ∈ L
    · have k := ih (L.erase (u+n)) (hL.erase _) fun t ht => by
        obtain ⟨h1, h2⟩ := hL.mem_erase_iff.mp ht
        obtain ⟨a, b, c⟩ := h t h2
        exact ⟨a, by omega, c⟩
      have e := List.length_erase_of_mem hm
      rw [ite_eq_left (h _ hm).2.2]
      omega
    · have k := ih L hL fun t ht => by
        obtain ⟨a, b, c⟩ := h t ht
        have : t ≠ u + n := fun e => hm (e ▸ ht)
        exact ⟨a, by omega, c⟩
      omega

/-- A tally of three is exhausted by three distinct witnesses. Adapted from the private `tally_four` in
PlateauSixteenLap/MarkedPairs.lean. -/
private theorem tally_three (u n : Nat) (P : Nat → Prop) (h : lapTally u P n = 3) (a b c : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : u ≤ a ∧ a < u + n ∧ P a) (hb : u ≤ b ∧ b < u + n ∧ P b)
    (hc : u ≤ c ∧ c < u + n ∧ P c) (t : Nat) (ht : u ≤ t ∧ t < u + n ∧ P t) : t = a ∨ t = b ∨ t = c := by
  apply Classical.byContradiction
  intro hno
  have k := tally_list u P n [t, a, b, c] (by simp; omega) (by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ht
    · exact ha
    · exact hb
    · exact hc)
  rw [h] at k
  exact absurd k (by simp)

/-! ## Blocks and crossings -/

private theorem other_ne (b : Rotor) : otherBlock b ≠ b := by cases b <;> decide

private theorem block_cases (b c : Rotor) : c = b ∨ c = otherBlock b := by cases b <;> cases c <;> decide

/-- A lap uses the south side of at most one of the two neighbours. Copied from the private `south_unique` in
MarkedDoubles.lean. -/
private theorem south_unique (t : Nat) (b c : Rotor) (hb : OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩)
    (hc : OnGamma (lapIter t Parity.blank) ⟨pairCell c,Side.south⟩) : b = c := by
  have no : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩ → False := by
    intro h1 h2
    obtain ⟨a, -, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
    have a1 := (hiff (-1)).mp h1
    have a2 := (hiff 1).mp h2
    omega
  cases b <;> cases c
  · rfl
  · exact (no hb hc).elim
  · exact (no hc hb).elim
  · rfl

/-- A double visit uses the south side. Copied from the private `double_south` in MarkedDoubles.lean. -/
private theorem double_south {t : Nat} {x : Cell} {b : Rotor} (h : blockDouble x b t) :
    OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩ := (visitCount_two_iff _ _).mp h.2 Side.south

/-! ## From a mark to its mate -/

/-- **The mate of a mark.** Let m be a mark for b, and let the origin have at most one double visit from `otherBlock b` in
[u, v). Then the mate of m visits the origin twice from b. The separation and the levels are arbitrary. -/
theorem marked_mate_double_of_le_one (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (b : Rotor) (m : Nat) (hm : u ≤ m) (hmv : m < v)
    (hmark : blockDouble (pairCell b) b m)
    (hle : lapTally u (blockDouble (0,0) (otherBlock b)) (v-u) ≤ 1) :
    blockDouble (0,0) b (mirrorMate u v m) := by
  apply Classical.byContradiction
  intro hs
  have first := (marked_double_pair u v hu hv huv h b m hm hmv hmark).1
  have second := (single_mate_extra_double u v hu hv huv h b m hm hmv hmark hs).1
  obtain ⟨w1, w2, -, w4⟩ := tripleMate_window u v hu hv huv m hm hmv
  have e := tally_unique u _ m (tripleMate u v m) hm w1 first second (v-u) hle (by omega) (by omega)
  exact w4 (congrArg (· % 2) e)

/-! ## The marked pair -/

/-- The four tallies of `eight_equality_one_orientation`, read from the block b of the mark. -/
private theorem oriented_tallies (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1) :
    ∃ b : Rotor, lapTally u (blockDouble (pairCell b) b) (v-u) = 1 ∧
      lapTally u (blockDouble (pairCell (otherBlock b)) (otherBlock b)) (v-u) = 0 ∧
      lapTally u (blockDouble (0,0) b) (v-u) = 3 ∧ lapTally u (blockDouble (0,0) (otherBlock b)) (v-u) = 1 := by
  obtain ⟨-, -, -, ⟨-, -, x, y, -, -, dL, dR⟩ | ⟨-, -, x, y, -, -, dL, dR⟩⟩ :=
    eight_equality_one_orientation u v hu hv huv h heq hs
  · exact ⟨.left, x, y, dL, dR⟩
  · exact ⟨.right, y, x, dR, dL⟩

/-- **The marked pair.** If v - u = 8V + 8 and s = 1, there is exactly one mark m, on the side of some block b. With its mate it
forms the pair described by `OneLevelPair`. The origin has three double visits from b and one from `otherBlock b`. -/
theorem eight_equality_marked_pair (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1) :
    ∃ b : Rotor, ∃ m : Nat, OneLevelPair u v b m ∧
      lapTally u (blockDouble (0,0) b) (v-u) = 3 ∧
      lapTally u (blockDouble (0,0) (otherBlock b)) (v-u) = 1 := by
  obtain ⟨b, one, none, three, single⟩ := oriented_tallies u v hu hv huv h heq hs
  obtain ⟨m, hm, hm', hmark⟩ := tally_witness u _ (v-u) (by rw [one]; exact Nat.one_pos)
  have hmv : m < v := by omega
  obtain ⟨w1, w2, w3, w4, w5⟩ := mirrorMate_window u v hu hv huv m hm hmv
  obtain ⟨o, x, -, out, out'⟩ := marked_double_pair u v hu hv huv h b m hm hmv hmark
  have mate := marked_mate_double_of_le_one u v hu hv huv h b m hm hmv hmark (Nat.le_of_eq single)
  refine ⟨b, m, ⟨hm, hmv, w1, w2, w3.symm, by omega, w4, hmark, x, o, mate, double_south hmark, double_south x,
    out, out', fun c t ht htv => ⟨fun d => ?_, fun ⟨e, e'⟩ => by rw [e, e']; exact hmark⟩⟩, three, single⟩
  rcases block_cases b c with e | e
  · rw [e] at d
    exact ⟨e, tally_unique u _ t m ht hm d hmark (v-u) (Nat.le_of_eq one) (by omega) hm'⟩
  · rw [e] at d
    have := tally_pos u _ t ht d (v-u) (by omega)
    omega

/-! ## The opposite doubles -/

/-- **The opposite doubles.** Let v - u = 8V + 8 and s = 1, and let m be a mark for b. Then for each parity p some lap of [u, v)
of parity p visits the origin twice from b, crosses at the neighbour opposite to the mark, and is not a reflected loop. -/
theorem eight_equality_opposite_double (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m : Nat) (hm : u ≤ m) (hmv : m < v)
    (hmark : blockDouble (pairCell b) b m) (p : Nat) (hp : p < 2) :
    ∃ t : Nat, OppositeDouble u v b p t := by
  have ht := eight_equality_positive_ray u v hu hv huv h heq (by omega)
  have pos := tally_pos u _ m hm hmark (v-u) (by omega)
  obtain ⟨-, -, -, side⟩ := eight_equality_one_orientation u v hu hv huv h heq hs
  cases b
  · have pos' : 0 < lapTally u (blockDouble (-1,0) .left) (v-u) := pos
    have hz : columnLevel u v 2 = 0 := by
      rcases side with ⟨-, z, -⟩ | ⟨-, -, x, -⟩
      · exact z
      · exact absurd x (Nat.ne_of_gt pos')
    obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ := tight_zero_side_two_parities u v hu hv huv h ht 1 (Or.inr rfl) hz p hp
    rw [rayBlock_neg (by decide)] at t6
    exact ⟨t, t1, t2, t3, t6, t4, t5⟩
  · have pos' : 0 < lapTally u (blockDouble (1,0) .right) (v-u) := pos
    have hz : columnLevel u v (-2) = 0 := by
      rcases side with ⟨-, -, -, y, -⟩ | ⟨z, -⟩
      · exact absurd y (Nat.ne_of_gt pos')
      · exact z
    obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ := tight_zero_side_two_parities u v hu hv huv h ht (-1) (Or.inl rfl) hz p hp
    rw [rayBlock_pos (by decide)] at t6
    exact ⟨t, t1, t2, t3, t6, t4, t5⟩

/-! ## The four doubles -/

/-- **The four origin doubles.** If v - u = 8V + 8 and s = 1, the double visits to the origin in [u, v) are exactly the marked
lap m, its mate, and two laps e (even) and q (odd) that cross at the opposite neighbour. These are necessary conditions. The order
in time of the four laps is not determined, and e and q are not claimed to be mirror mates. -/
theorem eight_equality_one_doubles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1) :
    ∃ b : Rotor, ∃ m e q : Nat, OneLevelDoubles u v b m e q := by
  obtain ⟨b, m, pair, three, single⟩ := eight_equality_marked_pair u v hu hv huv h heq hs
  obtain ⟨m1, m2, r1, r2, mr, -, -, mark, -, mO, rO, mX, rX, -⟩ := id pair
  obtain ⟨e, he⟩ := eight_equality_opposite_double u v hu hv huv h heq hs b m m1 m2 mark 0 (by omega)
  obtain ⟨q, hq⟩ := eight_equality_opposite_double u v hu hv huv h heq hs b m m1 m2 mark 1 (by omega)
  obtain ⟨e1, e2, e3, eO, eY, -⟩ := id he
  obtain ⟨q1, q2, q3, qO, qY, -⟩ := id hq
  refine ⟨b, m, e, q, ?_⟩
  show OneLevelPair u v b m ∧ OppositeDouble u v b 0 e ∧ OppositeDouble u v b 1 q ∧ _
  generalize mirrorMate u v m = r at r1 r2 mr rO rX ⊢
  -- A crossing at X is not a crossing at Y.
  have apart : ∀ s t, OnGamma (lapIter s Parity.blank) ⟨pairCell b,Side.south⟩ →
      OnGamma (lapIter t Parity.blank) ⟨pairCell (otherBlock b),Side.south⟩ → s ≠ t := fun s t hX hY est => by
    rw [est] at hX
    exact other_ne b (south_unique t b _ hX hY).symm
  have me := apart m e mX eY
  have mq := apart m q mX qY
  have re := apart r e rX eY
  have rq := apart r q rX qY
  have eq : e ≠ q := by omega
  refine ⟨pair, he, hq, by simp [mr, me, mq, re, rq, eq], fun t ht htv => ?_⟩
  have other : blockDouble (0,0) (otherBlock b) t ↔ t = m :=
    ⟨fun d => tally_unique u _ t m ht m1 d mO (v-u) (Nat.le_of_eq single) (by omega) (by omega),
      fun k => by rw [k]; exact mO⟩
  have same : blockDouble (0,0) b t ↔ t = r ∨ t = e ∨ t = q := by
    refine ⟨fun d => tally_three u (v-u) _ three r e q re rq eq ⟨r1, by omega, rO⟩ ⟨e1, by omega, eO⟩
      ⟨q1, by omega, qO⟩ t ⟨ht, by omega, d⟩, ?_⟩
    rintro (k | k | k) <;> rw [k]
    · exact rO
    · exact eO
    · exact qO
  have all : visitCount (lapIter t Parity.blank) (0,0) = 2 ↔ t = m ∨ t = r ∨ t = e ∨ t = q := by
    constructor
    · intro d
      rcases block_cases b (rotorOf (lapIter t Parity.blank (0,0))) with k | k
      · exact Or.inr (same.mp ⟨k, d⟩)
      · exact Or.inl (other.mp ⟨k, d⟩)
    · rintro (k | k)
      · exact (other.mpr k).2
      · exact (same.mpr k).2
  refine ⟨other, same, all, ⟨fun ⟨d, g⟩ => ?_, fun k => ⟨all.mpr (by omega), ?_⟩⟩,
    ⟨fun ⟨d, g⟩ => ?_, fun k => ⟨all.mpr (by omega), ?_⟩⟩⟩
  · have := apart t e g eY
    have := apart t q g qY
    have := all.mp d
    omega
  · rcases k with k | k <;> rw [k]
    · exact mX
    · exact rX
  · have := apart m t mX g
    have := apart r t rX g
    have := all.mp d
    omega
  · rcases k with k | k <;> rw [k]
    · exact eY
    · exact qY

end TurmiteLean.Highways.PlateauBoundary
