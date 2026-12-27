import TurmiteLean.Highways.PlateauBoundary.OddCharges

/-!
# The marked-double inequality for arbitrary separations

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, laps are absolute and lie in [u, v).
O = (0, 0), and for a rotor b the neighbour X = `pairCell b` is (-1, 0) for `left` and (1, 0) for `right`. A mark for b is a
lap that visits X twice from the block b. T is the number of west and east marks, and d is the number of double visits to O,
from either block. Write M for `mirrorMate u v`, and N for `tripleMate u v`: M, then the exchange of the laps u + 2j and
u + 2j + 1, then M again.

**Results.**
* `tripleMate_window`: N is an involution of [u, v) that changes the parity. Only u and v odd and u < v are used.
* `tripleMate_tally`: a tally over [u, v) does not change if every lap is replaced by its image under N.
* `single_mate_extra_double`: if t is a mark for b and M t does not visit O twice from b, then N t visits O twice from the
  other block and visits X once, using its south side.
* `general_marked_double_bound`: 2T ≤ d.

**Route.** Let Q be the marks t for which M t does not visit O twice, and P the other marks. At each of the laps t with
t a mark, M t in P, or N t in Q, O is visited twice and the south side of one neighbour is used. A lap uses the south side of
at most one of the two neighbours. That neighbour is visited twice from its own block, twice from the other block, or once,
respectively. So the three events exclude each other, across both sides. Their tallies are T, |P| and |Q|, with |P| + |Q| = T.

**Scope.** No fixed separation, weight, tightness or level condition is assumed. The two arithmetic lemmas include windows
of length two, where M and N coincide. The return-data argument needs only the endpoint tilings and the symbols at O and X
to agree across the join. It assumes no periodicity of the history and gives no existence result for such a pair u < v.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-- The mirror mate, then the exchange of the neighbours r - 1 (odd) and r (even), then the mirror mate. In the cyclic order
of [u, v) this is three laps forwards for even t and three laps backwards for odd t. -/
def tripleMate (u v t : Nat) : Nat :=
  let r := mirrorMate u v t
  mirrorMate u v (if r % 2 = 0 then r-1 else r+1)

/-! ## The window -/

/-- The exchange of the laps r - 1 and r for even r. -/
private def swapLap (r : Nat) : Nat := if r % 2 = 0 then r-1 else r+1

private theorem triple_eq (u v t : Nat) : tripleMate u v t = mirrorMate u v (swapLap (mirrorMate u v t)) := rfl

private theorem swap_window (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (r : Nat) (hr : u ≤ r) (hrv : r < v) :
    u ≤ swapLap r ∧ swapLap r < v ∧ swapLap (swapLap r) = r ∧ swapLap r % 2 ≠ r % 2 := by
  by_cases h : r % 2 = 0
  · have e : swapLap r = r - 1 := ite_eq_left h
    have e' : swapLap (r-1) = r - 1 + 1 := ite_eq_right (by omega)
    rw [e, e']
    omega
  · have e : swapLap r = r + 1 := ite_eq_right h
    have e' : swapLap (r+1) = r + 1 - 1 := ite_eq_left (by omega)
    rw [e, e']
    omega

/-- **The window.** `tripleMate` is an involution of [u, v) that changes the parity. -/
theorem tripleMate_window (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v)
    (t : Nat) (ht : u ≤ t) (htv : t < v) :
    u ≤ tripleMate u v t ∧ tripleMate u v t < v ∧
    tripleMate u v (tripleMate u v t) = t ∧ t % 2 ≠ tripleMate u v t % 2 := by
  obtain ⟨a1, a2, -, a4, a5⟩ := mirrorMate_window u v hu hv huv t ht htv
  obtain ⟨b1, b2, b3, b4⟩ := swap_window u v hu hv _ a1 a2
  obtain ⟨c1, c2, -, c4, c5⟩ := mirrorMate_window u v hu hv huv _ b1 b2
  refine ⟨c1, c2, ?_, ?_⟩
  · rw [triple_eq u v (tripleMate u v t), triple_eq u v t, c4, b3, a4]
  · rw [triple_eq]
    omega

/-! ## Tallies

`mark`, `tally_succ`, `mark_one`, `mark_zero`, `mate_tally_partial` and `mate_tally` are copies of the private declarations of
these names in PlateauEighteenLap/MarkedSpacing.lean. -/

open Classical in
/-- The contribution of the lap at t to a tally. -/
private noncomputable def mark (P : Nat → Prop) (t : Nat) : Nat := if P t then 1 else 0

private theorem tally_succ (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + mark P (u+n) := rfl

private theorem mark_one {P : Nat → Prop} {t : Nat} (h : P t) : mark P t = 1 := by
  unfold mark; exact ite_eq_left h

private theorem mark_zero {P : Nat → Prop} {t : Nat} (h : ¬ P t) : mark P t = 0 := by
  unfold mark; exact ite_eq_right h

/-- After an odd number of laps, short of v, the mate tally has the lap v - 1 in place of the lap u. -/
private theorem mate_tally_partial (u v : Nat) (hu : u % 2 = 1) (P : Nat → Prop) :
    ∀ j, u + (2*j+1) < v →
      lapTally u (fun t => P (mirrorMate u v t)) (2*j+1) + mark P u = lapTally u P (2*j+1) + mark P (v-1) := by
  intro j
  induction j with
  | zero =>
    intro _
    have e : mirrorMate u v u = v - 1 := by
      unfold mirrorMate
      rw [ite_eq_right (show ¬ u % 2 = 0 by omega), ite_eq_left rfl]
    show 0 + mark P (mirrorMate u v u) + mark P u = 0 + mark P u + mark P (v-1)
    rw [e]
    omega
  | succ j ih =>
    intro hj
    have k := ih (by omega)
    have e1 : mirrorMate u v (u + (2*j+1)) = u + (2*j+1+1) := by
      unfold mirrorMate
      rw [ite_eq_left (show (u + (2*j+1)) % 2 = 0 by omega), ite_eq_right (show ¬ u + (2*j+1) + 1 = v by omega)]
      omega
    have e2 : mirrorMate u v (u + (2*j+1+1)) = u + (2*j+1) := by
      unfold mirrorMate
      rw [ite_eq_right (show ¬ (u + (2*j+1+1)) % 2 = 0 by omega), ite_eq_right (show ¬ u + (2*j+1+1) = u by omega)]
      omega
    have m1 : mark (fun t => P (mirrorMate u v t)) (u + (2*j+1)) = mark P (u + (2*j+1+1)) := congrArg (mark P) e1
    have m2 : mark (fun t => P (mirrorMate u v t)) (u + (2*j+1+1)) = mark P (u + (2*j+1)) := congrArg (mark P) e2
    have s1 := tally_succ u (fun t => P (mirrorMate u v t)) (2*j+1)
    have s2 := tally_succ u (fun t => P (mirrorMate u v t)) (2*j+1+1)
    have s3 := tally_succ u P (2*j+1)
    have s4 := tally_succ u P (2*j+1+1)
    rw [show 2*(j+1)+1 = 2*j+1+1+1 by omega]
    omega

/-- **The mate count.** Over [u, v) a tally does not change if every lap is replaced by its mate. -/
private theorem mate_tally (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (P : Nat → Prop) :
    lapTally u (fun t => P (mirrorMate u v t)) (v-u) = lapTally u P (v-u) := by
  obtain ⟨j, hj⟩ : ∃ j, v = u + (2*j+1) + 1 := ⟨(v-u)/2 - 1, by omega⟩
  have k := mate_tally_partial u v hu P j (by omega)
  have e : mirrorMate u v (u + (2*j+1)) = u := by
    unfold mirrorMate
    rw [ite_eq_left (show (u + (2*j+1)) % 2 = 0 by omega), ite_eq_left hj.symm]
  have m : mark (fun t => P (mirrorMate u v t)) (u + (2*j+1)) = mark P u := congrArg (mark P) e
  rw [show v - u = 2*j+1+1 by omega, tally_succ u _ (2*j+1), tally_succ u P (2*j+1), m, k,
    show v - 1 = u + (2*j+1) by omega]


/-- The exchange preserves the tally over the first j pairs. -/
private theorem swap_tally_prefix (u : Nat) (hu : u % 2 = 1) (P : Nat → Prop) :
    ∀ j, lapTally u (fun t => P (swapLap t)) (2*j) = lapTally u P (2*j) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have e1 : swapLap (u + 2*j) = u + (2*j+1) := ite_eq_right (by omega)
    have e2 : swapLap (u + (2*j+1)) = u + 2*j := by
      have e : swapLap (u + (2*j+1)) = u + (2*j+1) - 1 := ite_eq_left (by omega)
      omega
    have m1 : mark (fun t => P (swapLap t)) (u + 2*j) = mark P (u + (2*j+1)) := congrArg (mark P) e1
    have m2 : mark (fun t => P (swapLap t)) (u + (2*j+1)) = mark P (u + 2*j) := congrArg (mark P) e2
    have s1 := tally_succ u (fun t => P (swapLap t)) (2*j)
    have s2 := tally_succ u (fun t => P (swapLap t)) (2*j+1)
    have s3 := tally_succ u P (2*j)
    have s4 := tally_succ u P (2*j+1)
    rw [show 2*(j+1) = 2*j+1+1 by omega]
    omega

private theorem swap_tally (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (P : Nat → Prop) :
    lapTally u (fun t => P (swapLap t)) (v-u) = lapTally u P (v-u) := by
  have k := swap_tally_prefix u hu P ((v-u)/2)
  rw [show 2*((v-u)/2) = v-u by omega] at k
  exact k

/-- **The tally.** Over [u, v) a tally does not change if every lap t is replaced by `tripleMate u v t`. -/
theorem tripleMate_tally (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v)
    (P : Nat → Prop) :
    lapTally u (fun t => P (tripleMate u v t)) (v-u) = lapTally u P (v-u) :=
  ((mate_tally u v hu hv huv fun s => P (mirrorMate u v (swapLap s))).trans
    (swap_tally u v hu hv fun s => P (mirrorMate u v s))).trans (mate_tally u v hu hv huv P)

/-! ## Residues, one lap and the cyclic step

This section and the next copy private declarations of PlateauSixteenLap/FourLapGroup.lean, where they are already independent
of the separation: `nextLap`, `res` with its three lemmas, the tile lemmas, `LapFacts`, `lap_facts`, the join and step
lemmas, `even_table` and `odd_table`. -/

/-- The cyclic successor in [u, v). -/
private def nextLap (u v s : Nat) : Nat := if s + 1 = v then u else s + 1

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

/-! ## The extra double visit -/

/-- The k-th cyclic successor of p in [u, v). It replaces `groupLap` of FourLapGroup.lean, which is for v = u + 16. -/
private def runLap (u v p : Nat) : Nat → Nat
  | 0 => p
  | k+1 => nextLap u v (runLap u v p k)

private theorem next_of_even (u v s : Nat) (hs : s % 2 = 0) : nextLap u v s = mirrorMate u v s := by
  unfold nextLap mirrorMate
  rw [ite_eq_left hs]

private theorem next_of_odd (u v s : Nat) (hv : v % 2 = 1) (hs : s % 2 = 1) : nextLap u v s = swapLap s := by
  unfold nextLap swapLap
  rw [ite_eq_right (show ¬ s + 1 = v by omega), ite_eq_right (show ¬ s % 2 = 0 by omega)]

/-- From an even lap p of the window the run is p, its mate, the exchange of that, and `tripleMate u v p`. -/
private theorem run_window (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (p : Nat) (hp : u ≤ p) (hpv : p < v) (h0 : p % 2 = 0) :
    runLap u v p 1 = mirrorMate u v p ∧ runLap u v p 2 = swapLap (mirrorMate u v p) ∧ runLap u v p 2 % 2 = 0 ∧
    runLap u v p 3 = tripleMate u v p := by
  obtain ⟨a1, a2, -, -, a5⟩ := mirrorMate_window u v hu hv huv p hp hpv
  have o := a5.mp h0
  have b4 := (swap_window u v hu hv _ a1 a2).2.2.2
  have e1 : runLap u v p 1 = mirrorMate u v p := next_of_even u v p h0
  have e2 : runLap u v p 2 = swapLap (mirrorMate u v p) := by
    show nextLap u v (runLap u v p 1) = _
    rw [e1, next_of_odd u v _ hv o]
  have p2 : runLap u v p 2 % 2 = 0 := by rw [e2]; omega
  refine ⟨e1, e2, p2, ?_⟩
  show nextLap u v (runLap u v p 2) = _
  rw [next_of_even u v _ p2, e2, triple_eq]

/-- The facts of four consecutive laps from an even lap p: one-lap facts, symbol steps and the two mirror pairs. -/
private theorem run_facts (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (b : Rotor)
    (p : Nat) (h0 : p % 2 = 0) (h2 : runLap u v p 2 % 2 = 0) :
    (∀ k, res b (lapIter (runLap u v p (k+1)) Parity.blank (0,0)) =
      (res b (lapIter (runLap u v p k) Parity.blank (0,0)) +
        visitCount (lapIter (runLap u v p k) Parity.blank) (0,0)) % 4) ∧
    (∀ k, res b (lapIter (runLap u v p (k+1)) Parity.blank (pairCell b)) =
      (res b (lapIter (runLap u v p k) Parity.blank (pairCell b)) +
        visitCount (lapIter (runLap u v p k) Parity.blank) (pairCell b)) % 4) ∧
    ind (runLap u v p 0) 0 ⟨pairCell b,Side.south⟩ = ind (runLap u v p 1) 0 ⟨pairCell b,Side.south⟩ ∧
    ind (runLap u v p 2) 0 ⟨pairCell b,Side.south⟩ = ind (runLap u v p 3) 0 ⟨pairCell b,Side.south⟩ := by
  have south : ∀ s, s % 2 = 0 → ind s 0 ⟨pairCell b,Side.south⟩ = ind (nextLap u v s) 0 ⟨pairCell b,Side.south⟩ := by
    obtain ⟨i, -, hi⟩ := pairCell_column b
    rw [hi]
    exact next_south u v h i
  exact ⟨fun k => next_res u v hu hv h b (0,0) ⟨0, Or.inl rfl, rfl⟩ _,
    fun k => next_res u v hu hv h b (pairCell b) (pairCell_column b) _, south p h0, south _ h2⟩

/-- Reading one slot of the table: O has residue 2 and is visited twice, X has a residue below 2 and is visited once. -/
private theorem slot_read (b : Rotor) (t : Nat)
    (ha : res b (lapIter t Parity.blank (0,0)) = 2) (hm : visitCount (lapIter t Parity.blank) (0,0) = 2)
    (hx : res b (lapIter t Parity.blank (pairCell b)) < 2) (hn : visitCount (lapIter t Parity.blank) (pairCell b) = 1) :
    blockDouble (0,0) (otherBlock b) t ∧ visitCount (lapIter t Parity.blank) (pairCell b) = 1 ∧
    OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩ := by
  refine ⟨⟨(res_table b _).2.2.1 (by omega), hm⟩, hn, (ind_one_iff t 0 _).mp ?_⟩
  have L := lap_facts b t
  unfold LapFacts at L
  omega

/-- **The extra double visit.** If t is a mark for b and its mate does not visit O twice from b, the lap `tripleMate u v t`
visits O twice from the other block, and visits `pairCell b` once, using its south side. -/
theorem single_mate_extra_double (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (b : Rotor) (t : Nat) (ht : u ≤ t) (htv : t < v)
    (hm : blockDouble (pairCell b) b t)
    (hs : ¬ blockDouble (0,0) b (mirrorMate u v t)) :
    blockDouble (0,0) (otherBlock b) (tripleMate u v t) ∧
    visitCount (lapIter (tripleMate u v t) Parity.blank) (pairCell b) = 1 ∧
    OnGamma (lapIter (tripleMate u v t) Parity.blank) ⟨pairCell b,Side.south⟩ := by
  obtain ⟨n1, n2, n3, n4⟩ := tripleMate_window u v hu hv huv t ht htv
  have markX := (res_table b (lapIter t Parity.blank (pairCell b))).2.2.2.1 hm.1
  by_cases h0 : t % 2 = 0
  · obtain ⟨e1, -, p2, e3⟩ := run_window u v hu hv huv t ht htv h0
    obtain ⟨stepO, stepX, s01, s23⟩ := run_facts u v hu hv h b t h0 p2
    rw [← e1] at hs
    obtain ⟨⟨-, -, -, o3⟩, -, -, -, x3⟩ := even_table _ _ _ _ _ _ (fun k => lap_facts b (runLap u v t k))
      stepO stepX s01 s23 markX hm.2 fun k => hs ⟨(res_table b _).2.1 k.1, k.2⟩
    rw [e3] at o3 x3
    exact slot_read b _ o3.1 o3.2 (by omega) x3.2
  · have p0 : tripleMate u v t % 2 = 0 := by omega
    obtain ⟨-, e2, p2, e3⟩ := run_window u v hu hv huv _ n1 n2 p0
    obtain ⟨stepO, stepX, s01, s23⟩ := run_facts u v hu hv h b _ p0 p2
    rw [n3] at e3
    have e : mirrorMate u v t = runLap u v (tripleMate u v t) 2 := by
      obtain ⟨a1, a2, -⟩ := mirrorMate_window u v hu hv huv _ n1 n2
      obtain ⟨b1, b2, -⟩ := swap_window u v hu hv _ a1 a2
      have k := (mirrorMate_window u v hu hv huv _ b1 b2).2.2.2.1
      rw [← triple_eq, n3] at k
      rw [e2, k]
    rw [e] at hs
    obtain ⟨⟨o0, -⟩, x0, -⟩ := odd_table _ _ _ _ _ _ (fun k => lap_facts b (runLap u v (tripleMate u v t) k))
      stepO stepX s01 s23 (by rw [e3]; exact markX) (by rw [e3]; exact hm.2)
      fun k => hs ⟨(res_table b _).2.1 k.1, k.2⟩
    exact slot_read b _ o0.1 o0.2 (Nat.lt_of_le_of_lt (Nat.le_of_eq x0.1) (by decide)) x0.2

/-! ## The three events -/

/-- The lap at t is a mark for one of the two blocks. -/
private def Marked (t : Nat) : Prop := ∃ b, blockDouble (pairCell b) b t

/-- The lap at t visits the origin twice. -/
private def OriginTwice (t : Nat) : Prop := visitCount (lapIter t Parity.blank) (0,0) = 2

/-- A mark whose mate visits the origin twice. -/
private def DoubleMate (u v t : Nat) : Prop := Marked t ∧ OriginTwice (mirrorMate u v t)

/-- A mark whose mate does not visit the origin twice. -/
private def LoneMark (u v t : Nat) : Prop := Marked t ∧ ¬ OriginTwice (mirrorMate u v t)

private theorem other_ne (b : Rotor) : otherBlock b ≠ b := by cases b <;> decide

/-- A lap uses the south side of at most one of the two neighbours. Compare `south_one_neighbour` in MarkedSpacing.lean. -/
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

private theorem double_south {t : Nat} {x : Cell} {b : Rotor} (h : blockDouble x b t) :
    OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩ := (visitCount_two_iff _ _).mp h.2 Side.south

/-- The events at t: t is a mark, the mate is a mark with t visiting O twice, or `tripleMate u v t` is a lone mark. Each
gives a double visit to O and the status of a neighbour whose south side is used. -/
private theorem event_facts (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (t : Nat) (ht : u ≤ t) (htv : t < v) :
    (Marked t → OriginTwice t ∧ ∃ b, blockDouble (pairCell b) b t) ∧
    (DoubleMate u v (mirrorMate u v t) → OriginTwice t ∧ ∃ b, blockDouble (pairCell b) (otherBlock b) t) ∧
    (LoneMark u v (tripleMate u v t) → OriginTwice t ∧ ∃ b, visitCount (lapIter t Parity.blank) (pairCell b) = 1 ∧
      OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩) := by
  refine ⟨fun ⟨b, hb⟩ => ⟨(marked_double_pair u v hu hv huv h b t ht htv hb).1.2, b, hb⟩, fun ⟨⟨b, hb⟩, hd⟩ => ?_,
    fun ⟨⟨b, hb⟩, hd⟩ => ?_⟩
  · obtain ⟨w1, w2, -, w4, -⟩ := mirrorMate_window u v hu hv huv t ht htv
    have k := (marked_double_pair u v hu hv huv h b _ w1 w2 hb).2.1
    rw [w4] at hd k
    exact ⟨hd, b, k⟩
  · obtain ⟨w1, w2, w3, -⟩ := tripleMate_window u v hu hv huv t ht htv
    obtain ⟨k1, k2, k3⟩ := single_mate_extra_double u v hu hv huv h b _ w1 w2 hb fun k => hd k.2
    rw [w3] at k1 k2 k3
    exact ⟨k1.2, b, k2, k3⟩

/-- The three events exclude each other, whatever the sides of their marks. -/
private theorem events_disjoint (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (t : Nat) (ht : u ≤ t) (htv : t < v) :
    ¬ (Marked t ∧ DoubleMate u v (mirrorMate u v t)) ∧ ¬ (Marked t ∧ LoneMark u v (tripleMate u v t)) ∧
    ¬ (DoubleMate u v (mirrorMate u v t) ∧ LoneMark u v (tripleMate u v t)) := by
  obtain ⟨f1, f2, f3⟩ := event_facts u v hu hv huv h t ht htv
  refine ⟨fun ⟨g1, g2⟩ => ?_, fun ⟨g1, g3⟩ => ?_, fun ⟨g2, g3⟩ => ?_⟩
  · obtain ⟨-, b, hb⟩ := f1 g1
    obtain ⟨-, c, hc⟩ := f2 g2
    obtain rfl := south_unique t b c (double_south hb) (double_south hc)
    exact other_ne b (hc.1.symm.trans hb.1)
  · obtain ⟨-, b, hb⟩ := f1 g1
    obtain ⟨-, c, hc, sc⟩ := f3 g3
    obtain rfl := south_unique t b c (double_south hb) sc
    exact absurd (hb.2.symm.trans hc) (by decide)
  · obtain ⟨-, b, hb⟩ := f2 g2
    obtain ⟨-, c, hc, sc⟩ := f3 g3
    obtain rfl := south_unique t b c (double_south hb) sc
    exact absurd (hb.2.symm.trans hc) (by decide)

/-! ## The inequality -/

private theorem mark_le_one (P : Nat → Prop) (t : Nat) : mark P t ≤ 1 := by
  by_cases h : P t
  · rw [mark_one h]; exact Nat.le_refl 1
  · rw [mark_zero h]; exact Nat.zero_le 1

/-- The indicator of a double visit to the origin is at most the sum of its two block indicators. -/
private theorem origin_marks (t : Nat) :
    mark OriginTwice t ≤ mark (blockDouble (0,0) .left) t + mark (blockDouble (0,0) .right) t := by
  by_cases h : OriginTwice t
  · have l := mark_le_one OriginTwice t
    cases r : rotorOf (lapIter t Parity.blank (0,0))
    · have k : mark (blockDouble (0,0) .left) t = 1 := mark_one ⟨r, h⟩
      omega
    · have k : mark (blockDouble (0,0) .right) t = 1 := mark_one ⟨r, h⟩
      omega
  · rw [mark_zero h]; exact Nat.zero_le _

/-- A lap is not a west mark and an east mark. -/
private theorem side_marks (t : Nat) :
    mark (blockDouble (-1,0) .left) t + mark (blockDouble (1,0) .right) t = mark Marked t := by
  by_cases hW : blockDouble (-1,0) .left t
  · have hE : ¬ blockDouble (1,0) .right t := fun hE =>
      absurd (south_unique t .left .right (double_south hW) (double_south hE)) (by decide)
    rw [mark_one hW, mark_zero hE, mark_one (show Marked t from ⟨.left, hW⟩)]
  · by_cases hE : blockDouble (1,0) .right t
    · rw [mark_zero hW, mark_one hE, mark_one (show Marked t from ⟨.right, hE⟩)]
    · have hn : ¬ Marked t := fun ⟨b, hb⟩ => by
        cases b
        · exact hW hb
        · exact hE hb
      rw [mark_zero hW, mark_zero hE, mark_zero hn]

/-- Every mark is of exactly one of the two kinds. -/
private theorem mate_split (u v t : Nat) : mark (DoubleMate u v) t + mark (LoneMark u v) t = mark Marked t := by
  by_cases h : Marked t
  · by_cases g : OriginTwice (mirrorMate u v t)
    · rw [mark_one h, mark_one (show DoubleMate u v t from ⟨h, g⟩), mark_zero fun k : LoneMark u v t => k.2 g]
    · rw [mark_one h, mark_zero fun k : DoubleMate u v t => g k.2, mark_one (show LoneMark u v t from ⟨h, g⟩)]
  · rw [mark_zero h, mark_zero fun k : DoubleMate u v t => h k.1, mark_zero fun k : LoneMark u v t => h k.1]

/-- **One lap.** The three indicators add up to at most the indicator of a double visit to the origin. -/
private theorem lap_charge (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (t : Nat) (ht : u ≤ t) (htv : t < v) :
    mark Marked t + mark (DoubleMate u v) (mirrorMate u v t) + mark (LoneMark u v) (tripleMate u v t) ≤
      mark OriginTwice t := by
  obtain ⟨f1, f2, f3⟩ := event_facts u v hu hv huv h t ht htv
  obtain ⟨d1, d2, d3⟩ := events_disjoint u v hu hv huv h t ht htv
  by_cases g1 : Marked t
  · rw [mark_one g1, mark_zero fun g => d1 ⟨g1, g⟩, mark_zero fun g => d2 ⟨g1, g⟩, mark_one (f1 g1).1]
    exact Nat.le_refl 1
  · by_cases g2 : DoubleMate u v (mirrorMate u v t)
    · rw [mark_zero g1, mark_one g2, mark_zero fun g => d3 ⟨g2, g⟩, mark_one (f2 g2).1]
      exact Nat.le_refl 1
    · by_cases g3 : LoneMark u v (tripleMate u v t)
      · rw [mark_zero g1, mark_zero g2, mark_one g3, mark_one (f3 g3).1]
        exact Nat.le_refl 1
      · rw [mark_zero g1, mark_zero g2, mark_zero g3]
        exact Nat.zero_le _

/-- The sum over the first n laps, with T counted once by `Marked` and once by the two kinds of marks. -/
private theorem prefix_charge (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) :
    ∀ n, u + n ≤ v →
    lapTally u (blockDouble (-1,0) .left) n + lapTally u (blockDouble (1,0) .right) n =
      lapTally u (DoubleMate u v) n + lapTally u (LoneMark u v) n ∧
    lapTally u (blockDouble (-1,0) .left) n + lapTally u (blockDouble (1,0) .right) n +
        lapTally u (fun t => DoubleMate u v (mirrorMate u v t)) n +
        lapTally u (fun t => LoneMark u v (tripleMate u v t)) n ≤
      lapTally u (blockDouble (0,0) .left) n + lapTally u (blockDouble (0,0) .right) n := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨rfl, Nat.le_refl 0⟩
  | succ n ih =>
    intro hn
    obtain ⟨k1, k2⟩ := ih (by omega)
    have c := lap_charge u v hu hv huv h (u+n) (by omega) (by omega)
    have o := origin_marks (u+n)
    have s := side_marks (u+n)
    have m := mate_split u v (u+n)
    have e1 : mark (fun t => DoubleMate u v (mirrorMate u v t)) (u+n) =
        mark (DoubleMate u v) (mirrorMate u v (u+n)) := rfl
    have e2 : mark (fun t => LoneMark u v (tripleMate u v t)) (u+n) =
        mark (LoneMark u v) (tripleMate u v (u+n)) := rfl
    simp only [tally_succ]
    rw [e1, e2]
    omega

/-- **The marked-double inequality** 2T ≤ d, for any odd u < v with equal return data. -/
theorem general_marked_double_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    2 * (lapTally u (blockDouble (-1,0) .left) (v-u) + lapTally u (blockDouble (1,0) .right) (v-u)) ≤
      lapTally u (blockDouble (0,0) .left) (v-u) + lapTally u (blockDouble (0,0) .right) (v-u) := by
  obtain ⟨k1, k2⟩ := prefix_charge u v hu hv huv h (v-u) (by omega)
  rw [mate_tally u v hu hv huv, tripleMate_tally u v hu hv huv] at k2
  omega

end TurmiteLean.Highways.PlateauBoundary
