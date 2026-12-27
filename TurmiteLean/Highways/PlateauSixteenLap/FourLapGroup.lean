import TurmiteLean.Highways.PlateauSixteenLap.MarkedPairs

/-!
# The forced four-lap group of a mark with a single mate

**Interval and join.** `u` and `v` = u + 16 are odd returns of the actual blank history with equal return data. Lap numbers
are absolute, and all laps considered lie in the half-open interval [u, v), read in cyclic order: after v - 1 comes u. The
step across the join is the actual step from v - 1 to v. The lap at v has the tiling of the lap at u, hence the same curve
and the same visit counts, and at the cells (0, 0) and (±1, 0), which lie off the return mask, also the same symbol. Nothing
is assumed about other cells, and the history is not assumed periodic.

**Slots.** `groupLap u t k` for k = 0, 1, 2, 3 are four cyclically consecutive laps, two mirror pairs (0, 1) and (2, 3) that
each begin with an even lap. An even t is at position 0. An odd t is at position 3, so position 0 is three laps earlier,
which is an offset of 13 modulo 16.

**Blocks and visit counts.** O = (0, 0) and X = `pairCell b`. The block named by a rotor holds two consecutive symbols, and
`GroupVisit x c j n t` says that before lap t the symbol of x lies in the block c with parity j inside it, and that lap t
visits x exactly n times. Write A for the block b and B for the other block, s for one visit and d for two. A mark is a lap
that visits X twice from A. `SingleMate u v b t` says that t is a mark in [u, v) whose mate does not visit O twice from A.
By `marked_double_pair` the mate does visit O from A, so there it means a single visit.

                       position 0   position 1   position 2   position 3
  O, either order         B₀d          A₀s          A₁s          B₀d
  X, even mark            A₀d          B₀d          A₀s          A₁s
  X, odd mark             A₀s          A₁s          B₀d          A₀d

* `groupLap_window`: the four laps are distinct, lie in [u, v), form the two mirror pairs and contain t and its mate.
* `forced_four_lap_group`: the table, for either b and either parity of the mark.
* `extra_origin_double`: `extraLap` is position 3 for an even mark and position 0 for an odd one. O is visited twice from B
  there, while X is visited once, so this lap is not a mark on the same side.
* `extra_origin_doubles_distinct`: different marks with single mates on the same side have different extra laps.
* `twenty_forced_group`: with W = 20 for the sum of the two horizontal weights of O, at least one of the two marks of
  `twenty_marked_pairs` has a single mate, so it has a forced group. Which one, and its order, is left open.

**Conditional scope.** Every statement about the history is a necessary condition on a hypothetical pair with v = u + 16 and
equal return data; only the last one uses W = 20. It is not shown that such a pair exists or that it does not. No symmetry
of the history, terminality, first contact or separation bound is assumed, and no stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- Position k of the four-lap group of the mark t, as an absolute lap in [u, u + 16). -/
def groupLap (u t k : Nat) : Nat :=
  u + ((t - u + (if t % 2 = 0 then 0 else 13) + k) % 16)

/-- The lap of the group with the extra double visit to the origin: position 3 for even t, position 0 for odd t. -/
def extraLap (u t : Nat) : Nat :=
  if t % 2 = 0 then groupLap u t 3 else groupLap u t 0

/-- Before lap t the symbol of x lies in the block b with parity j inside the block, and lap t visits x exactly n times. -/
def GroupVisit (x : Cell) (b : Rotor) (j n t : Nat) : Prop :=
  rotorOf (lapIter t Parity.blank x) = b ∧
  (lapIter t Parity.blank x).val % 2 = j ∧
  visitCount (lapIter t Parity.blank) x = n

/-- t is a mark in [u, v), and its mate does not visit the origin twice from the block b. -/
def SingleMate (u v : Nat) (b : Rotor) (t : Nat) : Prop :=
  u ≤ t ∧ t < v ∧ blockDouble (pairCell b) b t ∧
  ¬ blockDouble (0,0) b (mirrorMate u v t)

/-- The table of the four laps: the row of the origin, then the row of `pairCell b` for an even or an odd mark. -/
def FourLapGroup (u : Nat) (b : Rotor) (t : Nat) : Prop :=
  GroupVisit (0,0) (otherBlock b) 0 2 (groupLap u t 0) ∧
  GroupVisit (0,0) b 0 1 (groupLap u t 1) ∧
  GroupVisit (0,0) b 1 1 (groupLap u t 2) ∧
  GroupVisit (0,0) (otherBlock b) 0 2 (groupLap u t 3) ∧
  ((t % 2 = 0 ∧
    GroupVisit (pairCell b) b 0 2 (groupLap u t 0) ∧
    GroupVisit (pairCell b) (otherBlock b) 0 2 (groupLap u t 1) ∧
    GroupVisit (pairCell b) b 0 1 (groupLap u t 2) ∧
    GroupVisit (pairCell b) b 1 1 (groupLap u t 3)) ∨
   (t % 2 = 1 ∧
    GroupVisit (pairCell b) b 0 1 (groupLap u t 0) ∧
    GroupVisit (pairCell b) b 1 1 (groupLap u t 1) ∧
    GroupVisit (pairCell b) (otherBlock b) 0 2 (groupLap u t 2) ∧
    GroupVisit (pairCell b) b 0 2 (groupLap u t 3)))

/-! ## The calendar -/

private theorem shift_even {t : Nat} (h : t % 2 = 0) : (if t % 2 = 0 then 0 else 13) = 0 := ite_eq_left h

private theorem shift_odd {t : Nat} (h : t % 2 = 1) : (if t % 2 = 0 then 0 else 13) = 13 :=
  ite_eq_right (by omega)

/-- **The window.** The four laps are distinct, lie in [u, v), form two mirror pairs and contain t and its mate. -/
theorem groupLap_window (u v : Nat) (hu : u % 2 = 1) (h16 : v = u + 16)
    (t : Nat) (ht : u ≤ t) (htv : t < v) :
    (∀ k, k < 4 → u ≤ groupLap u t k ∧ groupLap u t k < v) ∧
    (∀ i j, i < 4 → j < 4 → groupLap u t i = groupLap u t j → i = j) ∧
    groupLap u t 0 % 2 = 0 ∧
    mirrorMate u v (groupLap u t 0) = groupLap u t 1 ∧
    mirrorMate u v (groupLap u t 2) = groupLap u t 3 ∧
    (t % 2 = 0 → groupLap u t 0 = t ∧ groupLap u t 1 = mirrorMate u v t) ∧
    (t % 2 = 1 → groupLap u t 3 = t ∧ groupLap u t 2 = mirrorMate u v t) := by
  subst h16
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · simp only [groupLap, shift_even h]
    refine ⟨fun k hk => by omega, fun i j hi hj e => by omega, by omega, ?_, ?_, fun _ => ⟨by omega, ?_⟩,
      fun h' => by omega⟩ <;> unfold mirrorMate <;> split <;> split <;> omega
  · simp only [groupLap, shift_odd h]
    refine ⟨fun k hk => by omega, fun i j hi hj e => by omega, by omega, ?_, ?_, fun h' => by omega,
      fun _ => ⟨by omega, ?_⟩⟩ <;> unfold mirrorMate <;> split <;> split <;> omega

/-- The cyclic successor in [u, v). -/
private def nextLap (u v s : Nat) : Nat := if s + 1 = v then u else s + 1

private theorem groupLap_next (u v : Nat) (h16 : v = u + 16) (t k : Nat) :
    groupLap u t (k+1) = nextLap u v (groupLap u t k) := by
  subst h16
  unfold nextLap groupLap
  generalize (if t % 2 = 0 then 0 else 13) = c
  split <;> omega

/-! ## Residues relative to the block b -/

/-- The symbol relative to the block b: 0, 1 in the block b and 2, 3 in the other block. -/
private def res (b : Rotor) (a : Symbol) : Nat := (a.val + (if b = .left then 0 else 2)) % 4

private theorem res_table : ∀ (b : Rotor) (a : Symbol), res b a < 4 ∧ (res b a < 2 → rotorOf a = b) ∧
    (2 ≤ res b a → rotorOf a = otherBlock b) ∧ (rotorOf a = b → res b a < 2) ∧ res b a % 2 = a.val % 2 := by
  intro b
  cases b <;> decide

private theorem res_add : ∀ (b : Rotor) (a : Symbol) (m : Fin 3),
    res b (a + increment m.val) = (res b a + m.val) % 4 := by
  intro b
  cases b <;> decide

private theorem res_step (b : Rotor) (t : Nat) (x : Cell) : res b (lapIter (t+1) Parity.blank x) =
    (res b (lapIter t Parity.blank x) + visitCount (lapIter t Parity.blank) x) % 4 := by
  have e : lapIter (t+1) Parity.blank x =
      lapIter t Parity.blank x + increment (visitCount (lapIter t Parity.blank) x) := symbol_step t 0 x
  rw [e]
  exact res_add b _ ⟨_, Nat.lt_succ_of_le (visitCount_le_two _ _)⟩

/-- A residue j < 2 is the block b with parity j. -/
private theorem visit_same {b : Rotor} {x : Cell} {t j n : Nat} (hj : j < 2)
    (hr : res b (lapIter t Parity.blank x) = j) (hn : visitCount (lapIter t Parity.blank) x = n) :
    GroupVisit x b j n t := by
  obtain ⟨-, h1, -, -, h2⟩ := res_table b (lapIter t Parity.blank x)
  exact ⟨h1 (by omega), by omega, hn⟩

/-- The residue 2 is the first symbol of the other block. -/
private theorem visit_other {b : Rotor} {x : Cell} {t n : Nat}
    (hr : res b (lapIter t Parity.blank x) = 2) (hn : visitCount (lapIter t Parity.blank) x = n) :
    GroupVisit x (otherBlock b) 0 n t := by
  obtain ⟨-, -, h1, -, h2⟩ := res_table b (lapIter t Parity.blank x)
  exact ⟨h1 (by omega), by omega, hn⟩

/-! ## The facts of one lap -/

private theorem origin_same (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) b).mate Side.south = pairSide b := by cases b <;> decide

private theorem origin_other (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) (otherBlock b)).mate Side.south = (pairSide b).opposite := by cases b <;> decide

private theorem neighbour_same (b : Rotor) :
    (Tile.ofRotor (oddColour (pairCell b)) b).mate Side.south = (pairSide b).opposite := by cases b <;> decide

private theorem neighbour_other (b : Rotor) :
    (Tile.ofRotor (oddColour (pairCell b)) (otherBlock b)).mate Side.south = pairSide b := by cases b <;> decide

private theorem shared_edge (b : Rotor) :
    cross ⟨(0,0), pairSide b⟩ = ⟨pairCell b, (pairSide b).opposite⟩ := by cases b <;> rfl

private theorem ind_congr {s t : Nat} {p q : LatticeHalfEdge}
    (h : OnGamma (lapIter s Parity.blank) p ↔ OnGamma (lapIter t Parity.blank) q) : ind s 0 p = ind t 0 q := by
  by_cases g : OnGamma (lapIter s Parity.blank) p
  · rw [(ind_one_iff s 0 p).mpr g, (ind_one_iff t 0 q).mpr (h.mp g)]
  · rw [(ind_zero_iff s 0 p).mpr g, (ind_zero_iff t 0 q).mpr fun g' => g (h.mpr g')]

/-- The side paired with south is used exactly when south is used. -/
private theorem ind_mate {t : Nat} {x : Cell} {c : Rotor} {s : Side} (hr : rotorOf (lapIter t Parity.blank x) = c)
    (hm : (Tile.ofRotor (oddColour x) c).mate Side.south = s) : ind t 0 ⟨x,s⟩ = ind t 0 ⟨x,Side.south⟩ := by
  apply ind_congr
  have k := onGamma_mate (lapIter t Parity.blank) x Side.south
  rw [tiling_apply, hr, hm] at k
  exact k

/-- With O and X both in the block b, the reflected loop uses neither the far side of O nor the outward side of X. -/
private theorem loop_sides (b : Rotor) (t : Nat) (hO : rotorOf (lapIter t Parity.blank (0,0)) = b)
    (hX : rotorOf (lapIter t Parity.blank (pairCell b)) = b) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(0,0),(pairSide b).opposite⟩ ∧
    ¬ OnGamma (lapIter t Parity.blank) ⟨pairCell b,pairSide b⟩ := by
  cases b
  · have hX' : rotorOf (lapIter t Parity.blank (-1,0)) = .left := hX
    have hl : WestLoopAt t := ⟨by rw [tiling_apply, hO]; decide, by rw [tiling_apply, hX']; decide⟩
    rw [west_loop_ports_iff t hl, west_loop_ports_iff t hl]
    decide
  · have hX' : rotorOf (lapIter t Parity.blank (1,0)) = .right := hX
    have hl : EastLoopAt t := ⟨by rw [tiling_apply, hO]; decide, by rw [tiling_apply, hX']; decide⟩
    rw [east_loop_ports_iff t hl, east_loop_ports_iff t hl]
    decide

/-- The facts of one lap. a and x are the residues of O and X, m and n their visit counts, s and i the uses of the south
side and of the inward side of X. -/
private def LapFacts (a x m n s i : Nat) : Prop :=
  (a < 4 ∧ x < 4 ∧ s ≤ 1 ∧ i ≤ 1 ∧ i ≤ n ∧ n ≤ i + 1) ∧
  (m = 2 → a % 2 = 0) ∧ (n = 2 → x % 2 = 0) ∧
  (a < 2 → i = 1 ∧ 1 ≤ m ∧ m ≤ 2) ∧ (2 ≤ a → m = i + 1) ∧
  (x < 2 → s = i) ∧ (2 ≤ x → s + i = n) ∧
  (a < 2 → x < 2 → m = 1 ∧ n = 1)

private theorem lap_facts (b : Rotor) (t : Nat) :
    LapFacts (res b (lapIter t Parity.blank (0,0))) (res b (lapIter t Parity.blank (pairCell b)))
      (visitCount (lapIter t Parity.blank) (0,0)) (visitCount (lapIter t Parity.blank) (pairCell b))
      (ind t 0 ⟨pairCell b,Side.south⟩) (ind t 0 ⟨pairCell b,(pairSide b).opposite⟩) := by
  obtain ⟨a4, aS, aO, -, aP⟩ := res_table b (lapIter t Parity.blank (0,0))
  obtain ⟨x4, xS, xO, -, xP⟩ := res_table b (lapIter t Parity.blank (pairCell b))
  have eO : ind t 0 ⟨(0,0),pairSide b⟩ + ind t 0 ⟨(0,0),(pairSide b).opposite⟩ =
    visitCount (lapIter t Parity.blank) (0,0) := ind_opp t 0 _ _
  have eX : ind t 0 ⟨pairCell b,pairSide b⟩ + ind t 0 ⟨pairCell b,(pairSide b).opposite⟩ =
    visitCount (lapIter t Parity.blank) (pairCell b) := ind_opp t 0 _ _
  have eC : ind t 0 ⟨pairCell b,(pairSide b).opposite⟩ = ind t 0 ⟨(0,0),pairSide b⟩ := by
    rw [← shared_edge]
    exact ind_congr (onGamma_cross _ _)
  have oS := origin_south_one t 0
  have hO : visitCount (lapIter t Parity.blank) (0,0) = 2 → (lapIter t Parity.blank (0,0)).val % 2 = 0 :=
    fun h => congrArg Fin.val (stageH1 Parity.blank blank_blockAligned t (0,0) h)
  have hX : visitCount (lapIter t Parity.blank) (pairCell b) = 2 →
      (lapIter t Parity.blank (pairCell b)).val % 2 = 0 :=
    fun h => congrArg Fin.val (stageH1 Parity.blank blank_blockAligned t (pairCell b) h)
  have l1 := ind_le_one t 0 ⟨pairCell b,Side.south⟩
  have l2 := ind_le_one t 0 ⟨pairCell b,(pairSide b).opposite⟩
  have l3 := ind_le_one t 0 ⟨pairCell b,pairSide b⟩
  have l4 := ind_le_one t 0 ⟨(0,0),(pairSide b).opposite⟩
  refine ⟨⟨a4, x4, l1, l2, by omega, by omega⟩, fun h => aP.trans (hO h), fun h => xP.trans (hX h),
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · have := ind_mate (aS h) (origin_same b)
    omega
  · have := ind_mate (aO h) (origin_other b)
    omega
  · exact (ind_mate (xS h) (neighbour_same b)).symm
  · have := ind_mate (xO h) (neighbour_other b)
    omega
  · have k1 := ind_mate (aS h) (origin_same b)
    obtain ⟨g1, g2⟩ := loop_sides b t (aS h) (xS h')
    have z1 : ind t 0 ⟨(0,0),(pairSide b).opposite⟩ = 0 := (ind_zero_iff t 0 _).mpr g1
    have z2 : ind t 0 ⟨pairCell b,pairSide b⟩ = 0 := (ind_zero_iff t 0 _).mpr g2
    omega

/-! ## The cyclic step -/

private theorem join_tiling (u v : Nat) (h : BlankReturnDataEq u v) :
    tiling (lapIter v Parity.blank) = tiling (lapIter u Parity.blank) := by
  funext x
  rw [tiling_apply, tiling_apply, h.2.1 x]

/-- At a cell of row zero off the return mask the symbol at v is that at u. -/
private theorem join_symbol (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int)
    (hi : i = 0 ∨ i = 1 ∨ i = -1) : lapIter v Parity.blank (i,0) = lapIter u Parity.blank (i,0) := by
  rw [field_eq_toggle u v hu hv h]
  refine toggleOn_of_not _ fun hx => ?_
  have k := mask_ne u v hu hv h i hx
  omega

private theorem pairCell_column (b : Rotor) : ∃ i : Int, (i = 0 ∨ i = 1 ∨ i = -1) ∧ pairCell b = (i,0) := by
  cases b
  · exact ⟨-1, Or.inr (Or.inr rfl), rfl⟩
  · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩

/-- The residue at the cyclic successor. -/
private theorem next_res (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (b : Rotor)
    (x : Cell) (hx : ∃ i : Int, (i = 0 ∨ i = 1 ∨ i = -1) ∧ x = (i,0)) (s : Nat) :
    res b (lapIter (nextLap u v s) Parity.blank x) =
      (res b (lapIter s Parity.blank x) + visitCount (lapIter s Parity.blank) x) % 4 := by
  obtain ⟨i, hi, rfl⟩ := hx
  unfold nextLap
  split
  · next e => rw [← join_symbol u v hu hv h i hi, ← e]; exact res_step b s _
  · exact res_step b s _

/-- Mirror pairing from an even lap to its cyclic successor. -/
private theorem next_south (u v : Nat) (h : BlankReturnDataEq u v) (i : Int) (s : Nat) (hs : s % 2 = 0) :
    ind s 0 ⟨(i,0),Side.south⟩ = ind (nextLap u v s) 0 ⟨(i,0),Side.south⟩ := by
  apply ind_congr
  unfold nextLap
  split
  · next e =>
    rw [← onGamma_eq_of_tiling (join_tiling u v h), ← e]
    exact mirror_pairing s hs i
  · exact mirror_pairing s hs i

/-! ## The numerical table -/

/-- Positions 0 and 1 are the marked pair: go forwards from it. -/
private theorem even_table (a x m n s i : Nat → Nat) (hL : ∀ k, LapFacts (a k) (x k) (m k) (n k) (s k) (i k))
    (ha : ∀ k, a (k+1) = (a k + m k) % 4) (hx : ∀ k, x (k+1) = (x k + n k) % 4) (h01 : s 0 = s 1) (h23 : s 2 = s 3)
    (mx : x 0 < 2) (mn : n 0 = 2) (single : ¬ (a 1 < 2 ∧ m 1 = 2)) :
    ((a 0 = 2 ∧ m 0 = 2) ∧ (a 1 = 0 ∧ m 1 = 1) ∧ (a 2 = 1 ∧ m 2 = 1) ∧ (a 3 = 2 ∧ m 3 = 2)) ∧
    ((x 0 = 0 ∧ n 0 = 2) ∧ (x 1 = 2 ∧ n 1 = 2) ∧ (x 2 = 0 ∧ n 2 = 1) ∧ (x 3 = 1 ∧ n 3 = 1)) := by
  have a1 : a 1 = (a 0 + m 0) % 4 := ha 0
  have a2 : a 2 = (a 1 + m 1) % 4 := ha 1
  have a3 : a 3 = (a 2 + m 2) % 4 := ha 2
  have x1 : x 1 = (x 0 + n 0) % 4 := hx 0
  have x2 : x 2 = (x 1 + n 1) % 4 := hx 1
  have x3 : x 3 = (x 2 + n 2) % 4 := hx 2
  have p0 : a 0 = 2 ∧ m 0 = 2 ∧ x 0 = 0 ∧ s 0 = 1 := by
    have := hL 0; unfold LapFacts at this; omega
  have p1 : a 1 = 0 ∧ m 1 = 1 ∧ x 1 = 2 ∧ n 1 = 2 := by
    have := hL 1; unfold LapFacts at this; omega
  have p2 : a 2 = 1 ∧ m 2 = 1 ∧ x 2 = 0 ∧ n 2 = 1 ∧ s 2 = 1 := by
    have := hL 2; unfold LapFacts at this; omega
  have p3 : a 3 = 2 ∧ m 3 = 2 ∧ x 3 = 1 ∧ n 3 = 1 := by
    have := hL 3; unfold LapFacts at this; omega
  omega

/-- Positions 2 and 3 are the marked pair: go backwards from it. -/
private theorem odd_table (a x m n s i : Nat → Nat) (hL : ∀ k, LapFacts (a k) (x k) (m k) (n k) (s k) (i k))
    (ha : ∀ k, a (k+1) = (a k + m k) % 4) (hx : ∀ k, x (k+1) = (x k + n k) % 4) (h01 : s 0 = s 1) (h23 : s 2 = s 3)
    (mx : x 3 < 2) (mn : n 3 = 2) (single : ¬ (a 2 < 2 ∧ m 2 = 2)) :
    ((a 0 = 2 ∧ m 0 = 2) ∧ (a 1 = 0 ∧ m 1 = 1) ∧ (a 2 = 1 ∧ m 2 = 1) ∧ (a 3 = 2 ∧ m 3 = 2)) ∧
    ((x 0 = 0 ∧ n 0 = 1) ∧ (x 1 = 1 ∧ n 1 = 1) ∧ (x 2 = 2 ∧ n 2 = 2) ∧ (x 3 = 0 ∧ n 3 = 2)) := by
  have a1 : a 1 = (a 0 + m 0) % 4 := ha 0
  have a2 : a 2 = (a 1 + m 1) % 4 := ha 1
  have a3 : a 3 = (a 2 + m 2) % 4 := ha 2
  have x1 : x 1 = (x 0 + n 0) % 4 := hx 0
  have x2 : x 2 = (x 1 + n 1) % 4 := hx 1
  have x3 : x 3 = (x 2 + n 2) % 4 := hx 2
  have p3 : a 3 = 2 ∧ m 3 = 2 ∧ x 3 = 0 ∧ s 3 = 1 := by
    have := hL 3; unfold LapFacts at this; omega
  have p2 : a 2 = 1 ∧ m 2 = 1 ∧ x 2 = 2 ∧ n 2 = 2 := by
    have := hL 2; unfold LapFacts at this; omega
  have p1 : a 1 = 0 ∧ m 1 = 1 ∧ x 1 = 1 ∧ n 1 = 1 ∧ s 1 = 1 := by
    have := hL 1; unfold LapFacts at this; omega
  have p0 : a 0 = 2 ∧ m 0 = 2 ∧ x 0 = 0 ∧ n 0 = 1 := by
    have := hL 0; unfold LapFacts at this; omega
  omega

/-! ## The forced group -/

/-- **The forced group.** A mark with a single mate forces the whole table on its four laps, for either block b and either
parity of the mark. -/
theorem forced_four_lap_group (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (b : Rotor) (t : Nat) (ht : SingleMate u v b t) :
    FourLapGroup u b t := by
  have _ := huv  -- a premise of the statement that follows from v = u + 16
  obtain ⟨h1, h2, hd, hm⟩ := ht
  obtain ⟨-, -, w0, -, w2, wE, wO⟩ := groupLap_window u v hu h16 t h1 h2
  have g1 : groupLap u t 1 = nextLap u v (groupLap u t 0) := groupLap_next u v h16 t 0
  have g3 : groupLap u t 3 = nextLap u v (groupLap u t 2) := groupLap_next u v h16 t 2
  have e2 : groupLap u t 2 % 2 = 0 := by
    unfold groupLap at w0 ⊢
    omega
  have facts := fun k => lap_facts b (groupLap u t k)
  have stepO : ∀ k, res b (lapIter (groupLap u t (k+1)) Parity.blank (0,0)) =
      (res b (lapIter (groupLap u t k) Parity.blank (0,0)) +
        visitCount (lapIter (groupLap u t k) Parity.blank) (0,0)) % 4 := fun k => by
    rw [groupLap_next u v h16 t k]
    exact next_res u v hu hv h b (0,0) ⟨0, Or.inl rfl, rfl⟩ _
  have stepX : ∀ k, res b (lapIter (groupLap u t (k+1)) Parity.blank (pairCell b)) =
      (res b (lapIter (groupLap u t k) Parity.blank (pairCell b)) +
        visitCount (lapIter (groupLap u t k) Parity.blank) (pairCell b)) % 4 := fun k => by
    rw [groupLap_next u v h16 t k]
    exact next_res u v hu hv h b (pairCell b) (pairCell_column b) _
  have south : ∀ s, s % 2 = 0 → ind s 0 ⟨pairCell b,Side.south⟩ = ind (nextLap u v s) 0 ⟨pairCell b,Side.south⟩ := by
    obtain ⟨i, -, hi⟩ := pairCell_column b
    rw [hi]
    exact next_south u v h i
  have s01 := south _ w0
  have s23 := south _ e2
  rw [← g1] at s01
  rw [← g3] at s23
  have markX := (res_table b (lapIter t Parity.blank (pairCell b))).2.2.2.1 hd.1
  rcases Nat.mod_two_eq_zero_or_one t with hp | hp
  · obtain ⟨p0, p1⟩ := wE hp
    rw [← p1] at hm
    have T := even_table _ _ _ _ _ _ facts stepO stepX s01 s23 (by rw [p0]; exact markX) (by rw [p0]; exact hd.2)
      fun k => hm ⟨(res_table b _).2.1 k.1, k.2⟩
    obtain ⟨⟨o0, o1, o2, o3⟩, x0, x1, x2, x3⟩ := T
    exact ⟨visit_other o0.1 o0.2, visit_same (by decide) o1.1 o1.2, visit_same (by decide) o2.1 o2.2,
      visit_other o3.1 o3.2, Or.inl ⟨hp, visit_same (by decide) x0.1 x0.2, visit_other x1.1 x1.2,
        visit_same (by decide) x2.1 x2.2, visit_same (by decide) x3.1 x3.2⟩⟩
  · obtain ⟨p3, p2⟩ := wO hp
    rw [← p2] at hm
    have T := odd_table _ _ _ _ _ _ facts stepO stepX s01 s23 (by rw [p3]; exact markX) (by rw [p3]; exact hd.2)
      fun k => hm ⟨(res_table b _).2.1 k.1, k.2⟩
    obtain ⟨⟨o0, o1, o2, o3⟩, x0, x1, x2, x3⟩ := T
    exact ⟨visit_other o0.1 o0.2, visit_same (by decide) o1.1 o1.2, visit_same (by decide) o2.1 o2.2,
      visit_other o3.1 o3.2, Or.inr ⟨hp, visit_same (by decide) x0.1 x0.2, visit_same (by decide) x1.1 x1.2,
        visit_other x2.1 x2.2, visit_same (by decide) x3.1 x3.2⟩⟩

/-- **The extra double visit.** On the extra lap the origin is visited twice from the other block, while `pairCell b` is
visited once from the block b, at parity 1 for an even mark and 0 for an odd one. So the extra lap is not a mark. -/
theorem extra_origin_double (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (b : Rotor) (t : Nat) (ht : SingleMate u v b t) :
    u ≤ extraLap u t ∧ extraLap u t < v ∧
    blockDouble (0,0) (otherBlock b) (extraLap u t) ∧
    GroupVisit (pairCell b) b (if t % 2 = 0 then 1 else 0) 1 (extraLap u t) ∧
    (∀ r, blockDouble (pairCell b) b r → extraLap u t ≠ r) := by
  obtain ⟨o0, -, -, o3, hX⟩ := forced_four_lap_group u v hu hv huv h16 h b t ht
  have hw := (groupLap_window u v hu h16 t ht.1 ht.2.1).1
  have other : ∀ {j s : Nat}, GroupVisit (pairCell b) b j 1 s → ∀ r, blockDouble (pairCell b) b r → s ≠ r := by
    intro j s hs r hr e
    rw [← e] at hr
    exact absurd (hs.2.2.symm.trans hr.2) (by decide)
  unfold extraLap
  rcases hX with ⟨hp, -, -, -, x3⟩ | ⟨hp, x0, -⟩
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact ⟨(hw 3 (by decide)).1, (hw 3 (by decide)).2, ⟨o3.1, o3.2.2⟩, x3, other x3⟩
  · have hp' : ¬ t % 2 = 0 := by omega
    rw [ite_eq_right hp', ite_eq_right hp']
    exact ⟨(hw 0 (by decide)).1, (hw 0 (by decide)).2, ⟨o0.1, o0.2.2⟩, x0, other x0⟩

/-- **Distinct extra laps.** For marks of equal parity the extra lap is the same cyclic shift. For marks of opposite parity
the symbols of `pairCell b` before the two extra laps have different parities. -/
theorem extra_origin_doubles_distinct (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (b : Rotor) (p q : Nat) (hp : SingleMate u v b p) (hq : SingleMate u v b q)
    (hne : p ≠ q) :
    extraLap u p ≠ extraLap u q := by
  intro e
  have kp := (extra_origin_double u v hu hv huv h16 h b p hp).2.2.2.1.2.1
  have kq := (extra_origin_double u v hu hv huv h16 h b q hq).2.2.2.1.2.1
  rw [e, kq] at kp
  obtain ⟨p1, p2, -⟩ := hp
  obtain ⟨q1, q2, -⟩ := hq
  rcases Nat.mod_two_eq_zero_or_one p with a | a <;> rcases Nat.mod_two_eq_zero_or_one q with c | c
  · have ep : extraLap u p = groupLap u p 3 := ite_eq_left a
    have eq : extraLap u q = groupLap u q 3 := ite_eq_left c
    rw [ep, eq] at e
    simp only [groupLap, shift_even a, shift_even c] at e
    omega
  · simp [a, c] at kp
  · simp [a, c] at kp
  · have ep : extraLap u p = groupLap u p 0 := ite_eq_right (by omega)
    have eq : extraLap u q = groupLap u q 0 := ite_eq_right (by omega)
    rw [ep, eq] at e
    simp only [groupLap, shift_odd a, shift_odd c] at e
    omega

/-! ## Separation sixteen with W = 20 -/

open Classical in
private theorem tally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + (if P (u+n) then 1 else 0) := rfl

/-- One witness gives a tally of at least one, two different witnesses a tally of at least two. -/
private theorem tally_witnesses (u : Nat) (P : Nat → Prop) : ∀ n,
    (∀ p, u ≤ p → p < u + n → P p → 1 ≤ lapTally u P n) ∧
    (∀ p q, u ≤ p → p < q → q < u + n → P p → P q → 2 ≤ lapTally u P n) := by
  intro n
  induction n with
  | zero => exact ⟨fun p _ _ _ => by omega, fun p q _ _ _ _ _ => by omega⟩
  | succ n ih =>
    rw [tally_step]
    by_cases hP : P (u+n)
    · rw [ite_eq_left hP]
      refine ⟨fun p _ _ _ => by omega, fun p q hp hpq hq Pp _ => ?_⟩
      have := ih.1 p hp (by omega) Pp
      omega
    · rw [ite_eq_right hP]
      have ne : ∀ r, P r → r ≠ u + n := fun r Pr e => hP (e ▸ Pr)
      refine ⟨fun p hp hpn Pp => ?_, fun p q hp hpq hq Pp Pq => ?_⟩
      · have := ne p Pp
        exact ih.1 p hp (by omega) Pp
      · have := ne q Pq
        exact ih.2 p q hp hpq (by omega) Pp Pq

/-- On the side of weight 12 one of the two given marks has a single mate, since only one lap visits O twice from b. -/
private theorem heavy_single (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (b : Rotor) (h1 : lapTally u (blockDouble (0,0) b) (v-u) = 1) (p q : Nat) (hm : TwoMarks u v b p q) :
    ∃ t, (t = p ∨ t = q) ∧ SingleMate u v b t := by
  obtain ⟨hp, hpq, hq, -, -, -, -, hne, hiff⟩ := hm
  have wp := mirrorMate_window u v hu hv huv p hp (by omega)
  have wq := mirrorMate_window u v hu hv huv q (by omega) hq
  by_cases dp : blockDouble (0,0) b (mirrorMate u v p)
  · by_cases dq : blockDouble (0,0) b (mirrorMate u v q)
    · have two := (tally_witnesses u (blockDouble (0,0) b) (v-u)).2
      have bound : 2 ≤ lapTally u (blockDouble (0,0) b) (v-u) := by
        rcases Nat.lt_or_gt_of_ne hne with l | l
        · exact two _ _ wp.1 l (by omega) dp dq
        · exact two _ _ wq.1 l (by omega) dq dp
      omega
    · exact ⟨q, Or.inr rfl, by omega, hq, (hiff q (by omega) hq).mpr (Or.inr rfl), dq⟩
  · exact ⟨p, Or.inl rfl, hp, by omega, (hiff p hp (by omega)).mpr (Or.inl rfl), dp⟩

/-- **A forced group at W = 20.** On the heavier side of the origin, at least one of the two marks has a single mate and
therefore a forced four-lap group. -/
theorem twenty_forced_group (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20) :
    ∃ b p q, edgeWeight u v ⟨(0,0),pairSide b⟩ = 12 ∧
      TwoMarks u v b p q ∧ FourUses u v b p q ∧
      ∃ t, (t = p ∨ t = q) ∧ SingleMate u v b t ∧ FourLapGroup u b t := by
  have finish : ∀ b p q, edgeWeight u v ⟨(0,0),pairSide b⟩ = 12 → TwoMarks u v b p q → FourUses u v b p q →
      lapTally u (blockDouble (0,0) b) (v-u) = 1 →
      ∃ b p q, edgeWeight u v ⟨(0,0),pairSide b⟩ = 12 ∧ TwoMarks u v b p q ∧ FourUses u v b p q ∧
        ∃ t, (t = p ∨ t = q) ∧ SingleMate u v b t ∧ FourLapGroup u b t := by
    intro b p q hb hm hf h1
    obtain ⟨t, ht, hs⟩ := heavy_single u v hu hv huv b h1 p q hm
    exact ⟨b, p, q, hb, hm, hf, t, ht, hs, forced_four_lap_group u v hu hv huv h16 h b t hs⟩
  have counts := sixteen_lap_w20_counts u v hu hv huv h16 h hW
  rcases twenty_marked_pairs u v hu hv huv h16 h hW with ⟨w, p, q, hm, hf⟩ | ⟨w, p, q, hm, hf⟩
  · refine finish .left p q w hm hf ?_
    rcases counts with ⟨hO, -⟩ | ⟨hO, -⟩
    · exact hO.2.2.1
    · exact absurd (hO.1.symm.trans w) (by decide)
  · refine finish .right p q w hm hf ?_
    rcases counts with ⟨hO, -⟩ | ⟨hO, -⟩
    · exact absurd (hO.2.1.symm.trans w) (by decide)
    · exact hO.2.2.2

end TurmiteLean.Highways.PlateauSixteenLap
