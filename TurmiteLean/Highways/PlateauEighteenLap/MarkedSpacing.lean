import TurmiteLean.Highways.PlateauSixteenLap.MarkedPairs

/-!
# The spacing of marked double visits for arbitrary odd blank equal-data returns

**Setting.** `u < v` are odd returns of the actual blank LLRR history with equal return data. Laps are absolute and lie in
[u, v). O = (0, 0). For a rotor b let X = `pairCell b`, let Y be the other horizontal neighbour of O, and let a *mark* be a
lap that starts with X in the block b and visits X twice, that is `blockDouble (pairCell b) b t`. Write e(t) ∈ {0, 1} for
the number of outward sides (west of (-1, 0), east of (1, 0)) used by the lap t.

* `neighbourResidue b t` is F(t) = X + Y - O modulo 4 of the symbols before the lap t, with the block b renamed {0, 1}.
* `marked_pair_residue`: at a mark t, F(t) = 2 + t % 2, and F = 2 at the even lap of its cyclic mirror pair.
* `marked_double_spacing`: four times the number of marks for one b is at most the sum of the two outward weights.
* `west_marked_spacing`, `east_marked_spacing`: the two instances. They bound each number of marks separately. They do not
  bound the sum of the two numbers.

**Residue.** One lap adds e(t) to F modulo 4, because the two sides of O cancel the inward sides of its neighbours. At a
mark X is at the first symbol of the block b, O is at the first symbol of the other block and is visited twice, and the
south side of X is used. So the inward side of Y is used and its south side is not. The tile table puts Y in the block b,
and the counter of its north side gives its symbol the parity of t. Both laps of the pair use the outward side of X, so F is
2 on the even lap and 3 on the odd lap, whichever of the two is the mark.

**Counting.** Let I(t) ∈ {0, 1} count the marks among t and its mate, and let P(0, 1, 2, 3) = (2, 1, 0, 1). Then
2 I(t) + P(F(t)) ≤ e(t) + P(F(t + 1)) for every lap of [u, v). If I(t) = 0 this holds as P changes by at most 1. If I(t) = 1
it is 2 + 0 ≤ 1 + 1 or 2 + 1 ≤ 1 + 2. The sum over [u, v) cancels P(F(u)) = P(F(v)).

**The mate count.** The marks counted at the mates are as many as the marks. In offsets from u, the mate of 0 is the last
offset, and 1 and 2, 3 and 4, and so on are mates. After an odd number of laps the two partial tallies therefore differ only
in that the mate tally has the lap v - 1 where the other has the lap u. The last offset, whose mate is u, removes the
difference.

**The join.** The boundary pair is v - 1, u. The lap v - 1 is followed by the lap v and not by u. The only transfer is
F(v) = F(u), which holds because the symbols of O, X and Y at v and at u are equal, these cells being off the return mask.
The history is not assumed periodic.

**Scope.** No hypothesis on v - u, on weights or on the geometry of the return. It is not shown that a pair u < v with equal
return data exists or that marks occur. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

-- The symbols of `lapIter` are noncomputable, so the definition is too.
noncomputable section

/-- (-1, 0) + (1, 0) - (0, 0) modulo 4 for the symbols before the lap at t, shifted by 2 for b = `right`. This is the residue
X + Y - O after renaming the symbols so that the block b is {0, 1}. -/
def neighbourResidue (b : Rotor) (t : Nat) : Nat :=
  ((lapIter t Parity.blank (-1,0)).val + (lapIter t Parity.blank (1,0)).val +
   4 - (lapIter t Parity.blank (0,0)).val + (if b = .left then 0 else 2)) % 4

end

/-! ## One lap -/

/-- The number of outward sides of the two neighbours used by the lap at t. -/
private noncomputable def outward (t : Nat) : Nat :=
  ind t 0 ⟨(-1,0),Side.west⟩ + ind t 0 ⟨(1,0),Side.east⟩

private theorem symbol_val_step (t : Nat) (x : Cell) :
    (lapIter (t+1) Parity.blank x).val = ((lapIter t Parity.blank x).val + vis t 0 x) % 4 := by
  have e : lapIter (t+1) Parity.blank x = lapIter t Parity.blank x + increment (vis t 0 x) := symbol_step t 0 x
  rw [e]
  show ((lapIter t Parity.blank x).val + vis t 0 x % 4) % 4 = _
  omega

private theorem residue_lt (b : Rotor) (t : Nat) : neighbourResidue b t < 4 := Nat.mod_lt _ (by decide)

/-- One lap advances the residue by the number of outward sides used. -/
private theorem residue_step (b : Rotor) (t : Nat) :
    neighbourResidue b (t+1) = (neighbourResidue b t + outward t) % 4 := by
  have cW : ind t 0 ⟨(-1,0),Side.east⟩ = ind t 0 ⟨(0,0),Side.west⟩ := ind_cross t 0 ⟨(0,0),Side.west⟩
  have cE : ind t 0 ⟨(1,0),Side.west⟩ = ind t 0 ⟨(0,0),Side.east⟩ := ind_cross t 0 ⟨(0,0),Side.east⟩
  have e0 := ind_ew t 0 (0,0)
  have eW := ind_ew t 0 (-1,0)
  have eE := ind_ew t 0 (1,0)
  have l0 := (lapIter t Parity.blank (0,0)).isLt
  unfold neighbourResidue outward
  rw [symbol_val_step, symbol_val_step, symbol_val_step]
  generalize (if b = Rotor.left then 0 else 2) = c
  omega

/-- A lap does not use the south sides of both neighbours. -/
private theorem south_one_neighbour (t : Nat) (h1 : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (h2 : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩) : False := by
  obtain ⟨a, -, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have a1 := (hiff (-1)).mp h1
  have a2 := (hiff 1).mp h2
  omega

private theorem outward_le_one (t : Nat) : outward t ≤ 1 := by
  have l1 := ind_le_one t 0 ⟨(-1,0),Side.west⟩
  have l2 := ind_le_one t 0 ⟨(1,0),Side.east⟩
  unfold outward
  by_cases h1 : ind t 0 ⟨(-1,0),Side.west⟩ = 1
  · by_cases h2 : ind t 0 ⟨(1,0),Side.east⟩ = 1
    · exact (south_one_neighbour t (west_outward_forces_south t ((ind_one_iff t 0 _).mp h1))
        (east_outward_forces_south t ((ind_one_iff t 0 _).mp h2))).elim
    · omega
  · omega

private theorem outward_one (b : Rotor) (t : Nat)
    (h : OnGamma (lapIter t Parity.blank) ⟨pairCell b, pairSide b⟩) : outward t = 1 := by
  have l := outward_le_one t
  have i := (ind_one_iff t 0 _).mpr h
  unfold outward at l ⊢
  cases b
  · have i' : ind t 0 ⟨(-1,0),Side.west⟩ = 1 := i
    omega
  · have i' : ind t 0 ⟨(1,0),Side.east⟩ = 1 := i
    omega

/-! ## The residue at a mark -/

private theorem first_table : ∀ a : Symbol, parity a = 0 →
    (rotorOf a = .left → a.val = 0) ∧ (rotorOf a = .right → a.val = 2) := by decide

private theorem block_table : ∀ a : Symbol,
    (rotorOf a = .left → a.val < 2) ∧ (rotorOf a = .right → 2 ≤ a.val) := by decide

/-- A double visit starts at the first symbol of a block. -/
private theorem double_first (t : Nat) (x : Cell) (h : visitCount (lapIter t Parity.blank) x = 2) :
    (rotorOf (lapIter t Parity.blank x) = .left → (lapIter t Parity.blank x).val = 0) ∧
    (rotorOf (lapIter t Parity.blank x) = .right → (lapIter t Parity.blank x).val = 2) :=
  first_table _ (stageH1 Parity.blank blank_blockAligned t x h)

/-- A cell of row zero with a used horizontal side and an unused south side pairs that side with north, and its symbol has
the parity of the lap. -/
private theorem north_visit (t : Nat) (i : Int) (s : Side) (hs : s = Side.east ∨ s = Side.west)
    (hin : OnGamma (lapIter t Parity.blank) ⟨(i,0),s⟩)
    (hS : ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.south⟩) :
    rotorOf (lapIter t Parity.blank (i,0)) = rN (oddColour (i,0)) s ∧
    (lapIter t Parity.blank (i,0)).val % 2 = t % 2 := by
  have iS : ind t 0 ⟨(i,0),Side.south⟩ = 0 := (ind_zero_iff t 0 _).mpr hS
  obtain ⟨hv, hr⟩ := side_rotor t 0 (i,0) iS s hs ((ind_one_iff t 0 _).mpr hin)
  have ns := ind_ns t 0 (i,0)
  have hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ := (ind_one_iff t 0 _).mp (by omega)
  have cN := countAt_mod_two_on_gamma t _ hN
  have cS : countAt t ⟨(i,0),Side.south⟩ % 2 = 0 := axis_bit_off t i hS
  have tot := blankVisitTotal_eq_north_add_south t (i,0)
  rw [← countAt_eq, ← countAt_eq] at tot
  have val := blank_symbol_val_eq_visitTotal_mod_four t (i,0)
  exact ⟨hr, by omega⟩

/-- At a mark at which O is visited twice from the other block, the residue is 2 + t % 2. -/
private theorem residue_at_mark (b : Rotor) (t : Nat) (hX : blockDouble (pairCell b) b t)
    (hO : blockDouble (0,0) (otherBlock b) t) : neighbourResidue b t = 2 + t % 2 := by
  have sX := (visitCount_two_iff _ _).mp hX.2 Side.south
  cases b
  · have cE : cross ⟨(0,0),Side.east⟩ = ⟨(1,0),Side.west⟩ := rfl
    have oE := (onGamma_cross _ _).mpr ((visitCount_two_iff _ _).mp hO.2 Side.east)
    rw [cE] at oE
    obtain ⟨rY, pY⟩ := north_visit t 1 Side.west (Or.inr rfl) oE (fun g => south_one_neighbour t sX g)
    have vX : (lapIter t Parity.blank (-1,0)).val = 0 := (double_first t _ hX.2).1 hX.1
    have vO : (lapIter t Parity.blank (0,0)).val = 2 := (double_first t _ hO.2).2 hO.1
    have vY := (block_table _).1 (rY.trans (by decide))
    show (_ + _ + 4 - _ + 0) % 4 = _
    omega
  · have cW : cross ⟨(0,0),Side.west⟩ = ⟨(-1,0),Side.east⟩ := rfl
    have oW := (onGamma_cross _ _).mpr ((visitCount_two_iff _ _).mp hO.2 Side.west)
    rw [cW] at oW
    obtain ⟨rY, pY⟩ := north_visit t (-1) Side.east (Or.inl rfl) oW (fun g => south_one_neighbour t g sX)
    have vX : (lapIter t Parity.blank (1,0)).val = 2 := (double_first t _ hX.2).2 hX.1
    have vO : (lapIter t Parity.blank (0,0)).val = 0 := (double_first t _ hO.2).1 hO.1
    have vY := (block_table _).2 (rY.trans (by decide))
    have lY := (lapIter t Parity.blank (-1,0)).isLt
    show (_ + _ + 4 - _ + 2) % 4 = _
    omega

/-! ## The mirror pair and the join -/

/-- **The join.** The residues at u and v agree: O and its two neighbours are off the return mask. -/
private theorem residue_join (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (b : Rotor) :
    neighbourResidue b v = neighbourResidue b u := by
  have off : ∀ i : Int, (i = 0 ∨ i = 1 ∨ i = -1) →
      lapIter v Parity.blank (i,0) = lapIter u Parity.blank (i,0) := by
    intro i hi
    have hx : ¬ returnMask u v (i,0) := fun hm => by
      have := mask_ne u v hu hv h i hm
      omega
    rw [congrFun (field_eq_toggle u v hu hv h) (i,0), toggleOn_of_not _ hx]
  unfold neighbourResidue
  rw [off 0 (by omega), off 1 (by omega), off (-1) (by omega)]

/-- The lap after t, read cyclically: for even t the residue at the mate is the residue at t + 1, and for odd t the residue
at t is the residue after the mate. -/
private theorem residue_mate (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (b : Rotor) (t : Nat) :
    (t % 2 = 0 → neighbourResidue b (mirrorMate u v t) = neighbourResidue b (t+1)) ∧
    (t % 2 = 1 → neighbourResidue b t = neighbourResidue b (mirrorMate u v t + 1)) := by
  have j := residue_join u v hu hv h b
  constructor
  · intro h0
    unfold mirrorMate
    rw [ite_eq_left h0]
    by_cases h1 : t + 1 = v
    · rw [ite_eq_left h1, h1, j]
    · rw [ite_eq_right h1]
  · intro h0
    unfold mirrorMate
    rw [ite_eq_right (show ¬ t % 2 = 0 by omega)]
    by_cases h1 : t = u
    · rw [ite_eq_left h1, show v - 1 + 1 = v by omega, j, h1]
    · by_cases h2 : t = 0
      · omega
      · rw [ite_eq_right h1, show t - 1 + 1 = t by omega]

/-- **A mark and its mate.** Both laps use one outward side, the residue is 2 on the even lap and 3 on the odd lap, and the
mate is not a mark. -/
private theorem mark_pair (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (b : Rotor) (t : Nat) (ht : u ≤ t) (htv : t < v)
    (hm : blockDouble (pairCell b) b t) :
    outward t = 1 ∧ outward (mirrorMate u v t) = 1 ∧
    neighbourResidue b t = 2 + t % 2 ∧
    neighbourResidue b (mirrorMate u v t) = 2 + mirrorMate u v t % 2 ∧
    ¬ blockDouble (pairCell b) b (mirrorMate u v t) := by
  obtain ⟨hO, hX', -, g, g'⟩ := marked_double_pair u v hu hv huv h b t ht htv hm
  obtain ⟨-, -, -, -, wp⟩ := mirrorMate_window u v hu hv huv t ht htv
  have o := outward_one b t g
  have o' := outward_one b _ g'
  have r := residue_at_mark b t hm hO
  obtain ⟨m0, m1⟩ := residue_mate u v hu hv h b t
  have s := residue_step b t
  have s' := residue_step b (mirrorMate u v t)
  have l := residue_lt b (mirrorMate u v t)
  refine ⟨o, o', r, ?_, fun k => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one t with p | p
    · have := m0 p
      have := wp.mp p
      omega
    · have := m1 p
      have : mirrorMate u v t % 2 = 0 := by omega
      omega
  · have e : otherBlock b = b := hX'.1.symm.trans k.1
    revert e
    cases b <;> decide

/-- **The residue at a mark**, and at the even lap of its mirror pair. -/
theorem marked_pair_residue (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (b : Rotor) (t : Nat) (ht : u ≤ t) (htv : t < v)
    (hm : blockDouble (pairCell b) b t) :
    neighbourResidue b t = 2 + t % 2 ∧
    neighbourResidue b (if t % 2 = 0 then t else mirrorMate u v t) = 2 := by
  obtain ⟨-, -, r, r', -⟩ := mark_pair u v hu hv huv h b t ht htv hm
  obtain ⟨-, -, -, -, wp⟩ := mirrorMate_window u v hu hv huv t ht htv
  refine ⟨r, ?_⟩
  by_cases h0 : t % 2 = 0
  · rw [ite_eq_left h0]; omega
  · rw [ite_eq_right h0]; omega

/-! ## Tallies and the mate count -/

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

/-! ## The potential -/

/-- The potential 2, 1, 0, 1 at the residues 0, 1, 2, 3. -/
private def pot (n : Nat) : Nat := if n = 0 then 2 else if n = 2 then 0 else 1

private theorem pot_free : ∀ (f : Fin 4) (e : Fin 2), pot f.val ≤ e.val + pot ((f.val + e.val) % 4) := by decide

private theorem pot_marked : ∀ p : Fin 2, 2 + pot (2 + p.val) ≤ 1 + pot ((2 + p.val + 1) % 4) := by decide

/-- **One lap.** A lap that is a mark or the mate of a mark gains one unit of potential. Any other loses at most e(t). -/
private theorem lap_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (b : Rotor) (t : Nat) (ht : u ≤ t) (htv : t < v) :
    2 * (mark (blockDouble (pairCell b) b) t + mark (blockDouble (pairCell b) b) (mirrorMate u v t)) +
        pot (neighbourResidue b t) ≤ outward t + pot (neighbourResidue b (t+1)) := by
  have marked : outward t = 1 → neighbourResidue b t = 2 + t % 2 →
      2 + pot (neighbourResidue b t) ≤ outward t + pot (neighbourResidue b (t+1)) := by
    intro o r
    rw [residue_step, o, r]
    exact pot_marked ⟨t % 2, Nat.mod_lt _ (by decide)⟩
  obtain ⟨w1, w2, -, w4, -⟩ := mirrorMate_window u v hu hv huv t ht htv
  by_cases hm : blockDouble (pairCell b) b t
  · obtain ⟨o, -, r, -, n⟩ := mark_pair u v hu hv huv h b t ht htv hm
    rw [mark_one hm, mark_zero n]
    exact marked o r
  · by_cases hm' : blockDouble (pairCell b) b (mirrorMate u v t)
    · obtain ⟨-, o, -, r, -⟩ := mark_pair u v hu hv huv h b _ w1 w2 hm'
      rw [w4] at o r
      rw [mark_zero hm, mark_one hm']
      exact marked o r
    · rw [mark_zero hm, mark_zero hm', residue_step]
      have k := pot_free ⟨_, residue_lt b t⟩ ⟨_, Nat.lt_succ_of_le (outward_le_one t)⟩
      simpa using k

/-- The sum of the lap bounds over the first n laps. -/
private theorem sum_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (b : Rotor) : ∀ n, u + n ≤ v →
    2 * (lapTally u (blockDouble (pairCell b) b) n +
        lapTally u (fun t => blockDouble (pairCell b) b (mirrorMate u v t)) n) + pot (neighbourResidue b u) ≤
      indSum u ⟨(-1,0),Side.west⟩ n + indSum u ⟨(1,0),Side.east⟩ n + pot (neighbourResidue b (u+n)) := by
  intro n
  induction n with
  | zero =>
    intro _
    show 2 * (0 + 0) + _ ≤ 0 + 0 + pot (neighbourResidue b u)
    omega
  | succ n ih =>
    intro hn
    have k := ih (by omega)
    have l := lap_bound u v hu hv huv h b (u+n) (by omega) (by omega)
    have o : outward (u+n) = ind u n ⟨(-1,0),Side.west⟩ + ind u n ⟨(1,0),Side.east⟩ := rfl
    have sW : indSum u ⟨(-1,0),Side.west⟩ (n+1) = indSum u ⟨(-1,0),Side.west⟩ n + ind u n ⟨(-1,0),Side.west⟩ := rfl
    have sE : indSum u ⟨(1,0),Side.east⟩ (n+1) = indSum u ⟨(1,0),Side.east⟩ n + ind u n ⟨(1,0),Side.east⟩ := rfl
    have m : mark (fun t => blockDouble (pairCell b) b (mirrorMate u v t)) (u+n) =
        mark (blockDouble (pairCell b) b) (mirrorMate u v (u+n)) := rfl
    rw [tally_succ, tally_succ, sW, sE, m, ← Nat.add_assoc u n 1]
    omega

/-! ## The bounds -/

/-- **Spacing of the marks.** For one block b, four times the number of marks is at most the sum of the two outward weights. -/
theorem marked_double_spacing (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (b : Rotor) :
    4 * lapTally u (blockDouble (pairCell b) b) (v-u) ≤
      edgeWeight u v ⟨(-1,0),Side.west⟩ + edgeWeight u v ⟨(1,0),Side.east⟩ := by
  have hle := Nat.le_of_lt huv
  have k := sum_bound u v hu hv huv h b (v-u) (by omega)
  rw [mate_tally u v hu hv huv, Nat.add_sub_cancel' hle, residue_join u v hu hv h b] at k
  rw [edgeWeight_eq u v hle, edgeWeight_eq u v hle]
  omega

/-- The marks of the west neighbour in the block {0, 1}. -/
theorem west_marked_spacing (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    4 * lapTally u (blockDouble (-1,0) .left) (v-u) ≤
      edgeWeight u v ⟨(-1,0),Side.west⟩ + edgeWeight u v ⟨(1,0),Side.east⟩ :=
  marked_double_spacing u v hu hv huv h .left

/-- The marks of the east neighbour in the block {2, 3}. -/
theorem east_marked_spacing (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    4 * lapTally u (blockDouble (1,0) .right) (v-u) ≤
      edgeWeight u v ⟨(-1,0),Side.west⟩ + edgeWeight u v ⟨(1,0),Side.east⟩ :=
  marked_double_spacing u v hu hv huv h .right

end TurmiteLean.Highways.PlateauEighteenLap
