import TurmiteLean.Highways.PlateauSixteenLap.FourLapGroup

/-!
# The disjoint pair P and group R, and the double visits to the origin, at W = 20

**Conditional scope.** `u` and `v` = u + 16 are odd returns of the actual blank history with equal return data, and W is the
sum of the two horizontal weights of O = (0, 0) over [u, v). The results are necessary conditions on a hypothetical pair of
such returns. It is not shown that such a pair exists or that it does not. No symmetry or periodicity of the history, first
contact, terminality or separation bound is assumed, and no stage is evaluated.

**Timing.** Laps are absolute numbers in [u, v), read in cyclic order: after v - 1 comes u. `mirrorMate`, `groupLap` and
`extraLap` include this join.

**Marks, mates and roles.** For a rotor b let X = `pairCell b`, write A for the block b and B for `otherBlock b`. A mark is a
lap that starts with X in A and visits X twice. At a mark O is visited twice from B, at its mate O is visited from A. The
mate of a mark is not a mark. The two marks are told apart by their mates, not by their order in time.

* `DoubleMate`: a mark p whose mate visits O twice. P consists of p and its mate.
* `SingleMate`: a mark r whose mate does not, and so visits O once. R consists of the four cyclically consecutive laps
  `groupLap u r k`, k = 0, 1, 2, 3. Its endpoints, positions 0 and 3, are r and `extraLap u r`: in this order for even r,
  reversed for odd r.

**Starting symbols.** A₀, A₁, B₀ are the first and second symbol of A and the first symbol of B, read before the lap; s is
one visit and d two. The table lists p before its mate also when p is the later lap.

                       p     mate of p     R position 0   1     2     3
  O                    B₀d   A₀d           B₀d            A₀s   A₁s   B₀d
  X                    A₀d   B₀d           for either parity of r see `FourLapGroup`

* `twenty_mark_roles`: at W = 20, on the side of weight 12, exactly one of the two given marks has each role.
* `pair_group_disjoint`: for marks p and r with these roles the table holds and the six laps are distinct and lie in [u, v).
  W is not used.
* `twenty_origin_doubles`: at W = 20 the only double visit to O from A is at the mate of p, those from B are exactly at p, r
  and `extraLap u r`, and the laps that visit O twice are exactly p, its mate and the two endpoints of R.
* `pair_group_south`: all six laps use the south side of X. By the classification so does every lap of [u, v) that visits O
  twice. The converse is not claimed, nor that these six are the only laps that use this side.
* `twenty_pr_decomposition`: from the return, separation and W hypotheses alone, one direction b and one pair of marks for
  which all of this holds.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- t is a mark in [u, v), and its mate visits the origin twice from the block b. -/
def DoubleMate (u v : Nat) (b : Rotor) (t : Nat) : Prop :=
  u ≤ t ∧ t < v ∧ blockDouble (pairCell b) b t ∧
  blockDouble (0,0) b (mirrorMate u v t)

/-- The roles of p and r, the table on the pair of p and on the group of r, and the six distinct laps in [u, v). The list
order is not an order in time. -/
def PRLayout (u v : Nat) (b : Rotor) (p r : Nat) : Prop :=
  DoubleMate u v b p ∧ SingleMate u v b r ∧
  GroupVisit (0,0) (otherBlock b) 0 2 p ∧
  GroupVisit (0,0) b 0 2 (mirrorMate u v p) ∧
  GroupVisit (pairCell b) b 0 2 p ∧
  GroupVisit (pairCell b) (otherBlock b) 0 2 (mirrorMate u v p) ∧
  FourLapGroup u b r ∧
  [p, mirrorMate u v p, groupLap u r 0, groupLap u r 1, groupLap u r 2, groupLap u r 3].Nodup ∧
  (∀ t, t ∈ [p, mirrorMate u v p, groupLap u r 0, groupLap u r 1, groupLap u r 2, groupLap u r 3] →
    u ≤ t ∧ t < v)

/-- The double visits to the origin in [u, v): by starting block, and by position in the pair and the group. -/
def OriginDoubles (u v : Nat) (b : Rotor) (p r : Nat) : Prop :=
  [p, mirrorMate u v p, r, extraLap u r].Nodup ∧
  (∀ t, u ≤ t → t < v →
    (blockDouble (0,0) b t ↔ t = mirrorMate u v p) ∧
    (blockDouble (0,0) (otherBlock b) t ↔ t = p ∨ t = r ∨ t = extraLap u r) ∧
    (visitCount (lapIter t Parity.blank) (0,0) = 2 ↔
      t = p ∨ t = mirrorMate u v p ∨ t = groupLap u r 0 ∨ t = groupLap u r 3))

/-- The six laps, and every lap of [u, v) that visits the origin twice, use the south side of `pairCell b`. -/
def PRSouth (u v : Nat) (b : Rotor) (p r : Nat) : Prop :=
  (∀ t, t ∈ [p, mirrorMate u v p, groupLap u r 0, groupLap u r 1, groupLap u r 2, groupLap u r 3] →
    OnGamma (lapIter t Parity.blank) ⟨pairCell b, Side.south⟩) ∧
  (∀ t, u ≤ t → t < v → visitCount (lapIter t Parity.blank) (0,0) = 2 →
    OnGamma (lapIter t Parity.blank) ⟨pairCell b, Side.south⟩)

/-! ## Tallies and duplicate-free lists -/

open Classical in
private theorem tally_next (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + (if P (u+n) then 1 else 0) := rfl

/-- Distinct witnesses in the window are at most as many as the tally. -/
private theorem witnesses_le (u : Nat) (P : Nat → Prop) : ∀ (n : Nat) (L : List Nat), L.Nodup →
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
    rw [tally_next]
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

/-- A list of distinct witnesses as long as the tally contains every witness. -/
private theorem witnesses_all (u n : Nat) (P : Nat → Prop) (L : List Nat) (hT : lapTally u P n = L.length)
    (hL : L.Nodup) (hw : ∀ s, s ∈ L → u ≤ s ∧ s < u + n ∧ P s)
    (t : Nat) (ht : u ≤ t) (ht' : t < u + n) (Pt : P t) : t ∈ L := by
  apply Classical.byContradiction
  intro hno
  have k := witnesses_le u P n (t :: L) (List.nodup_cons.mpr ⟨hno, hL⟩) (by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨ht, ht', Pt⟩
    · exact hw s hs)
  rw [hT, List.length_cons] at k
  omega

/-- On the side of weight 12 the origin has one double visit from the block b and three from the other block. -/
private theorem heavy_tallies (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20)
    (b : Rotor) (hb : edgeWeight u v ⟨(0,0),pairSide b⟩ = 12) :
    lapTally u (blockDouble (0,0) b) (v-u) = 1 ∧ lapTally u (blockDouble (0,0) (otherBlock b)) (v-u) = 3 := by
  rcases sixteen_lap_w20_counts u v hu hv huv h16 h hW with ⟨hO, -⟩ | ⟨hO, -⟩
  · cases b
    · exact ⟨hO.2.2.1, hO.2.2.2⟩
    · exact absurd (hO.2.1.symm.trans hb) (by decide)
  · cases b
    · exact absurd (hO.1.symm.trans hb) (by decide)
    · exact ⟨hO.2.2.2, hO.2.2.1⟩

/-! ## Finite tables -/

private theorem other_block_ne (b : Rotor) : otherBlock b ≠ b := by cases b <;> decide

private theorem block_cases (a b : Rotor) : a = b ∨ a = otherBlock b := by cases a <;> cases b <;> decide

/-- In the block b the south side of the origin is paired with the side towards `pairCell b`. -/
private theorem origin_pairing (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) b).mate Side.south = pairSide b := by cases b <;> decide

/-- In the block b the south side of `pairCell b` is paired with its inward side. -/
private theorem neighbour_pairing (b : Rotor) :
    (Tile.ofRotor (oddColour (pairCell b)) b).mate Side.south = (pairSide b).opposite := by cases b <;> decide

private theorem common_edge (b : Rotor) :
    cross ⟨(0,0), pairSide b⟩ = ⟨pairCell b, (pairSide b).opposite⟩ := by cases b <;> rfl

/-- A double visit starts at the first symbol of its block. -/
private theorem double_start {x : Cell} {c : Rotor} {t : Nat} (h : blockDouble x c t) : GroupVisit x c 0 2 t :=
  ⟨h.1, congrArg Fin.val (stageH1 Parity.blank blank_blockAligned t x h.2), h.2⟩

private theorem visit_double {x : Cell} {c : Rotor} {j t : Nat} (h : GroupVisit x c j 2 t) : blockDouble x c t :=
  ⟨h.1, h.2.2⟩

/-- Laps with different starting blocks at a cell are different. -/
private theorem ne_of_block {x : Cell} {c d : Rotor} {i j m n s t : Nat} (hs : GroupVisit x c i m s)
    (ht : GroupVisit x d j n t) (hcd : c ≠ d) : s ≠ t := by
  intro e
  rw [e] at hs
  exact hcd (hs.1.symm.trans ht.1)

/-- Laps with different visit counts at a cell are different. -/
private theorem ne_of_count {x : Cell} {c d : Rotor} {i j m n s t : Nat} (hs : GroupVisit x c i m s)
    (ht : GroupVisit x d j n t) (hmn : m ≠ n) : s ≠ t := by
  intro e
  rw [e] at hs
  exact hmn (hs.2.2.symm.trans ht.2.2)

/-- The mark and its extra lap are the two endpoints of the group, in one order or the other. -/
private theorem endpoints (u v : Nat) (hu : u % 2 = 1) (h16 : v = u + 16) (r : Nat) (h1 : u ≤ r) (h2 : r < v) :
    (r = groupLap u r 0 ∧ extraLap u r = groupLap u r 3) ∨ (r = groupLap u r 3 ∧ extraLap u r = groupLap u r 0) := by
  obtain ⟨-, -, -, -, -, wE, wO⟩ := groupLap_window u v hu h16 r h1 h2
  unfold extraLap
  rcases Nat.mod_two_eq_zero_or_one r with e | e
  · exact Or.inl ⟨(wE e).1.symm, ite_eq_left e⟩
  · exact Or.inr ⟨(wO e).1.symm, ite_eq_right (by omega)⟩

/-! ## The two roles -/

/-- **One mark of each kind.** Two double mates would exceed the single double visit to O from b. Two single mates would give
four double visits from the other block, at the two marks and at their two extra laps, against three. -/
theorem twenty_mark_roles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20)
    (b : Rotor) (hb : edgeWeight u v ⟨(0,0),pairSide b⟩ = 12)
    (i j : Nat) (hm : TwoMarks u v b i j) :
    (DoubleMate u v b i ∧ SingleMate u v b j) ∨
    (SingleMate u v b i ∧ DoubleMate u v b j) := by
  obtain ⟨hi, hij, hj, -, -, -, -, hne, hiff⟩ := hm
  have hiv : i < v := by omega
  have huj : u ≤ j := by omega
  have di := (hiff i hi hiv).mpr (Or.inl rfl)
  have dj := (hiff j huj hj).mpr (Or.inr rfl)
  obtain ⟨tA, tB⟩ := heavy_tallies u v hu hv huv h16 h hW b hb
  by_cases mi : blockDouble (0,0) b (mirrorMate u v i)
  · by_cases mj : blockDouble (0,0) b (mirrorMate u v j)
    · have wi := mirrorMate_window u v hu hv huv i hi hiv
      have wj := mirrorMate_window u v hu hv huv j huj hj
      have k := witnesses_le u _ (v-u) [mirrorMate u v i, mirrorMate u v j] (by simp [hne]) (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with e | e <;> rw [e]
        · exact ⟨wi.1, by omega, mi⟩
        · exact ⟨wj.1, by omega, mj⟩)
      rw [tA] at k
      exact absurd k (by simp)
    · exact Or.inl ⟨⟨hi, hiv, di, mi⟩, huj, hj, dj, mj⟩
  · by_cases mj : blockDouble (0,0) b (mirrorMate u v j)
    · exact Or.inr ⟨⟨hi, hiv, di, mi⟩, huj, hj, dj, mj⟩
    · have si : SingleMate u v b i := ⟨hi, hiv, di, mi⟩
      have sj : SingleMate u v b j := ⟨huj, hj, dj, mj⟩
      obtain ⟨i1, i2, i3, -, i5⟩ := extra_origin_double u v hu hv huv h16 h b i si
      obtain ⟨j1, j2, j3, -, j5⟩ := extra_origin_double u v hu hv huv h16 h b j sj
      have hE := extra_origin_doubles_distinct u v hu hv huv h16 h b i j si sj (Nat.ne_of_lt hij)
      have ii := i5 i di
      have ij := i5 j dj
      have ji := j5 i di
      have jj := j5 j dj
      have k := witnesses_le u _ (v-u) [i, j, extraLap u i, extraLap u j] (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
            List.nodup_nil, and_true]
          omega) (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with e | e | e | e <;> rw [e]
        · exact ⟨hi, by omega, (marked_double_pair u v hu hv huv h b i hi hiv di).1⟩
        · exact ⟨huj, by omega, (marked_double_pair u v hu hv huv h b j huj hj dj).1⟩
        · exact ⟨i1, by omega, i3⟩
        · exact ⟨j1, by omega, j3⟩)
      rw [tB] at k
      exact absurd k (by simp)

/-! ## Six distinct laps -/

/-- **P and R are disjoint.** The mate of p visits O twice from b, which no lap of R does. The lap p visits both O and
`pairCell b` twice, the latter from b, which in R only r does, and r differs from p by its mate. -/
theorem pair_group_disjoint (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (b : Rotor) (p r : Nat) (hp : DoubleMate u v b p) (hr : SingleMate u v b r) :
    PRLayout u v b p r := by
  have F := forced_four_lap_group u v hu hv huv h16 h b r hr
  have hp' := hp
  have hr' := hr
  obtain ⟨p1, p2, pX, pM⟩ := hp'
  obtain ⟨r1, r2, -, rM⟩ := hr'
  obtain ⟨pO, mX, -⟩ := marked_double_pair u v hu hv huv h b p p1 p2 pX
  have wp := mirrorMate_window u v hu hv huv p p1 p2
  obtain ⟨hw, inj, -, -, -, wE, wO⟩ := groupLap_window u v hu h16 r r1 r2
  have vO := double_start pO
  have vM := double_start pM
  have vX := double_start pX
  have hpr : p ≠ r := fun e => rM (e ▸ pM)
  have F' := F
  obtain ⟨o0, o1, o2, o3, hX⟩ := F'
  have m0 := ne_of_block vM o0 (other_block_ne b).symm
  have m1 := ne_of_count vM o1 (by decide)
  have m2 := ne_of_count vM o2 (by decide)
  have m3 := ne_of_block vM o3 (other_block_ne b).symm
  have q1 := ne_of_count vO o1 (by decide)
  have q2 := ne_of_count vO o2 (by decide)
  have q03 : p ≠ groupLap u r 0 ∧ p ≠ groupLap u r 3 := by
    rcases hX with ⟨e, -, -, -, x3⟩ | ⟨e, x0, -⟩
    · refine ⟨?_, ne_of_count vX x3 (by decide)⟩
      rw [(wE e).1]
      exact hpr
    · refine ⟨ne_of_count vX x0 (by decide), ?_⟩
      rw [(wO e).1]
      exact hpr
  have g : ∀ i j, i < 4 → j < 4 → i ≠ j → groupLap u r i ≠ groupLap u r j := fun i j hi hj hij e => hij (inj i j hi hj e)
  have g01 := g 0 1 (by decide) (by decide) (by decide)
  have g02 := g 0 2 (by decide) (by decide) (by decide)
  have g03 := g 0 3 (by decide) (by decide) (by decide)
  have g12 := g 1 2 (by decide) (by decide) (by decide)
  have g13 := g 1 3 (by decide) (by decide) (by decide)
  have g23 := g 2 3 (by decide) (by decide) (by decide)
  have w3 := wp.2.2.1
  refine ⟨hp, hr, vO, vM, vX, double_start mX, F, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨w3.symm, q03.1, q1, q2, q03.2⟩, ⟨m0, m1, m2, m3⟩, ⟨g01, g02, g03⟩, ⟨g12, g13⟩, g23⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with e | e | e | e | e | e <;> rw [e]
    · exact ⟨p1, p2⟩
    · exact ⟨wp.1, wp.2.1⟩
    · exact hw 0 (by decide)
    · exact hw 1 (by decide)
    · exact hw 2 (by decide)
    · exact hw 3 (by decide)

/-! ## The double visits to the origin -/

/-- **All double visits to the origin.** The mate of p exhausts the tally 1 of the block b, and p, r and the extra lap of r
exhaust the tally 3 of the other block. -/
theorem twenty_origin_doubles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20)
    (b : Rotor) (hb : edgeWeight u v ⟨(0,0),pairSide b⟩ = 12)
    (p r : Nat) (hl : PRLayout u v b p r) :
    OriginDoubles u v b p r := by
  obtain ⟨hp, hr, vO, vM, -, -, ⟨o0, -, -, o3, -⟩, nd, win⟩ := hl
  obtain ⟨p1, p2, -, -⟩ := hp
  obtain ⟨r1, r2, -, -⟩ := hr
  obtain ⟨tA, tB⟩ := heavy_tallies u v hu hv huv h16 h hW b hb
  have wm := win (mirrorMate u v p) (by simp)
  have w0 := win (groupLap u r 0) (by simp)
  have w3 := win (groupLap u r 3) (by simp)
  have ends := endpoints u v hu h16 r r1 r2
  have dr : blockDouble (0,0) (otherBlock b) r := by
    rcases ends with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact visit_double o0
    · exact visit_double o3
  have dE : blockDouble (0,0) (otherBlock b) (extraLap u r) := by
    rcases ends with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact visit_double o3
    · exact visit_double o0
  have wE : u ≤ extraLap u r ∧ extraLap u r < v := by
    rcases ends with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact w3
    · exact w0
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nd
  obtain ⟨⟨pm, p0, -, -, p3⟩, ⟨m0, -, -, m3⟩, ⟨-, -, g03⟩, -⟩ := nd
  have apart : p ≠ r ∧ p ≠ extraLap u r ∧ mirrorMate u v p ≠ r ∧ mirrorMate u v p ≠ extraLap u r ∧
      r ≠ extraLap u r := by
    rcases ends with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [← e] at p0 m0 g03
      rw [e']
      exact ⟨p0, p3, m0, m3, g03⟩
    · rw [← e] at p3 m3 g03
      rw [e']
      exact ⟨p3, p0, m3, m0, fun k => g03 k.symm⟩
  obtain ⟨pr, pE, mr, mE, rE⟩ := apart
  have nd4 : [p, mirrorMate u v p, r, extraLap u r].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨pm, pr, pE⟩, ⟨mr, mE⟩, rE⟩
  have nd3 : [p, r, extraLap u r].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨pr, pE⟩, rE⟩
  have sameB : ∀ t, u ≤ t → t < v → (blockDouble (0,0) b t ↔ t = mirrorMate u v p) := by
    intro t ht htv
    refine ⟨fun d => ?_, fun e => e ▸ visit_double vM⟩
    have k := witnesses_all u (v-u) _ [mirrorMate u v p] tA (by simp) (by
      intro s hs
      rw [List.mem_singleton.mp hs]
      exact ⟨wm.1, by omega, visit_double vM⟩) t ht (by omega) d
    exact List.mem_singleton.mp k
  have otherB : ∀ t, u ≤ t → t < v →
      (blockDouble (0,0) (otherBlock b) t ↔ t = p ∨ t = r ∨ t = extraLap u r) := by
    intro t ht htv
    constructor
    · intro d
      have k := witnesses_all u (v-u) _ [p, r, extraLap u r] tB nd3 (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with e | e | e <;> rw [e]
        · exact ⟨p1, by omega, visit_double vO⟩
        · exact ⟨r1, by omega, dr⟩
        · exact ⟨wE.1, by omega, dE⟩) t ht (by omega) d
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using k
    · rintro (e | e | e) <;> rw [e]
      · exact visit_double vO
      · exact dr
      · exact dE
  refine ⟨nd4, fun t ht htv => ⟨sameB t ht htv, otherB t ht htv, fun d => ?_, ?_⟩⟩
  · rcases block_cases (rotorOf (lapIter t Parity.blank (0,0))) b with c | c
    · exact Or.inr (Or.inl ((sameB t ht htv).mp ⟨c, d⟩))
    · have k := (otherB t ht htv).mp ⟨c, d⟩
      omega
  · rintro (e | e | e | e) <;> rw [e]
    · exact vO.2.2
    · exact vM.2.2
    · exact o0.2.2
    · exact o3.2.2

/-! ## The south side of `pairCell b` -/

/-- If O uses its side towards X = `pairCell b`, then X uses its inward side. If moreover X is in the block b or is visited
twice, it uses its south side. -/
private theorem south_of_inward (b : Rotor) (t : Nat) (hO : OnGamma (lapIter t Parity.blank) ⟨(0,0), pairSide b⟩)
    (hX : rotorOf (lapIter t Parity.blank (pairCell b)) = b ∨
      visitCount (lapIter t Parity.blank) (pairCell b) = 2) :
    OnGamma (lapIter t Parity.blank) ⟨pairCell b, Side.south⟩ := by
  rcases hX with hX | hX
  · have inward := (onGamma_cross _ _).mpr hO
    rw [common_edge] at inward
    have k := onGamma_mate (lapIter t Parity.blank) (pairCell b) Side.south
    rw [tiling_apply, hX, neighbour_pairing] at k
    exact k.mp inward
  · exact (visitCount_two_iff _ _).mp hX _

/-- In the block b the origin uses its side towards `pairCell b`, since it always uses its south side. -/
private theorem origin_towards (b : Rotor) (t : Nat) (hr : rotorOf (lapIter t Parity.blank (0,0)) = b) :
    OnGamma (lapIter t Parity.blank) ⟨(0,0), pairSide b⟩ := by
  have k := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  rw [tiling_apply, hr, origin_pairing] at k
  exact k.mpr ((ind_one_iff t 0 _).mp (origin_south_one t 0))

/-- **South uses.** All six laps use the south side of `pairCell b`, and the laps that visit O twice are among them. -/
theorem pair_group_south (u v : Nat) (b : Rotor) (p r : Nat)
    (hl : PRLayout u v b p r) (hd : OriginDoubles u v b p r) :
    PRSouth u v b p r := by
  obtain ⟨-, -, -, -, xP, xM, ⟨o0, o1, o2, o3, hX⟩, -, -⟩ := hl
  have O0 := (visitCount_two_iff _ _).mp o0.2.2 (pairSide b)
  have O1 := origin_towards b _ o1.1
  have O2 := origin_towards b _ o2.1
  have O3 := (visitCount_two_iff _ _).mp o3.2.2 (pairSide b)
  have six : ∀ t, t ∈ [p, mirrorMate u v p, groupLap u r 0, groupLap u r 1, groupLap u r 2, groupLap u r 3] →
      OnGamma (lapIter t Parity.blank) ⟨pairCell b, Side.south⟩ := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with e | e | e | e | e | e <;> rw [e]
    · exact (visitCount_two_iff _ _).mp xP.2.2 _
    · exact (visitCount_two_iff _ _).mp xM.2.2 _
    · refine south_of_inward b _ O0 ?_
      rcases hX with ⟨-, x, -⟩ | ⟨-, x, -⟩ <;> exact Or.inl x.1
    · refine south_of_inward b _ O1 ?_
      rcases hX with ⟨-, -, x, -⟩ | ⟨-, -, x, -⟩
      · exact Or.inr x.2.2
      · exact Or.inl x.1
    · refine south_of_inward b _ O2 ?_
      rcases hX with ⟨-, -, -, x, -⟩ | ⟨-, -, -, x, -⟩
      · exact Or.inl x.1
      · exact Or.inr x.2.2
    · refine south_of_inward b _ O3 ?_
      rcases hX with ⟨-, -, -, -, x⟩ | ⟨-, -, -, -, x⟩ <;> exact Or.inl x.1
  refine ⟨six, fun t ht htv d => six t ?_⟩
  rcases (hd.2 t ht htv).2.2.mp d with e | e | e | e <;> rw [e] <;> simp

/-! ## The decomposition -/

/-- **The decomposition at W = 20.** One direction b of weight 12 and its two marks i < j. One of them is p and the other r,
and the layout, the double visits to the origin and the south uses hold for this b, p and r. -/
theorem twenty_pr_decomposition (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20) :
    ∃ b i j p r, edgeWeight u v ⟨(0,0),pairSide b⟩ = 12 ∧
      TwoMarks u v b i j ∧ FourUses u v b i j ∧
      ((p = i ∧ r = j) ∨ (p = j ∧ r = i)) ∧
      PRLayout u v b p r ∧ OriginDoubles u v b p r ∧ PRSouth u v b p r := by
  obtain ⟨b, i, j, hb, hm, hf⟩ : ∃ b i j, edgeWeight u v ⟨(0,0),pairSide b⟩ = 12 ∧
      TwoMarks u v b i j ∧ FourUses u v b i j := by
    rcases twenty_marked_pairs u v hu hv huv h16 h hW with ⟨w, i, j, hm, hf⟩ | ⟨w, i, j, hm, hf⟩
    · exact ⟨.left, i, j, w, hm, hf⟩
    · exact ⟨.right, i, j, w, hm, hf⟩
  have finish : ∀ p r, DoubleMate u v b p → SingleMate u v b r →
      PRLayout u v b p r ∧ OriginDoubles u v b p r ∧ PRSouth u v b p r := by
    intro p r hp hr
    have hl := pair_group_disjoint u v hu hv huv h16 h b p r hp hr
    have hd := twenty_origin_doubles u v hu hv huv h16 h hW b hb p r hl
    exact ⟨hl, hd, pair_group_south u v b p r hl hd⟩
  rcases twenty_mark_roles u v hu hv huv h16 h hW b hb i j hm with ⟨hp, hr⟩ | ⟨hr, hp⟩
  · exact ⟨b, i, j, i, j, hb, hm, hf, Or.inl ⟨rfl, rfl⟩, finish i j hp hr⟩
  · exact ⟨b, i, j, j, i, hb, hm, hf, Or.inr ⟨rfl, rfl⟩, finish j i hp hr⟩

end TurmiteLean.Highways.PlateauSixteenLap
