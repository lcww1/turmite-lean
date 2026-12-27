import TurmiteLean.Highways.PlateauEighteenLap.F1JUnits

/-!
# The light side of row one when the heavy neighbour has no outward use

**General helpers.** The private lemmas of the first three sections concern finite tables of rotors and symbols, one lap of
the actual blank history, or its counters at an arbitrary lap. They do not assume the case F1. Of them, `units_slots` uses
v = u + 18 for the change to offsets, and `balance` uses equal return data. `outward_of_crossing` holds on both rays, for any
lap whose second crossing of row zero is active or lies on the opposite ray at distance one. Of the later private lemmas,
`P_light` assumes only that Y does not use its outward side on the given lap, `masked_late` and `south_even` assume a pair of
odd returns with equal data but not the case F1, and `south_weights` assumes the links of F1.

**Conditional scope of the F1 results.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return
data. The conclusions are necessary conditions on such a hypothetical pair in the case where the outward weight of X is 0
(`ZeroOut18`), for both tables of that case and both physical orientations b. It is not shown that a pair exists or that
none does. No periodicity of the history is assumed, and no stage is evaluated. Nothing is assumed about w, about visits to
P' or about the symbols at u.

**Notation.** As in `F1Links`: b is the rotor of the heavy side of O = (0, 0), m = `pairSide b` points from O to the heavy
neighbour X, and Y is the light neighbour. U, V and Z lie above O, X and Y. P' = `cellP18 (otherBlock b)` lies beyond Y and
J' = `cellJ18 (otherBlock b)` above P'. Outward on the light ray is `m.opposite`. q is the weight of the link U-Z and z that
of the link Z-J'. s is the north weight of P' and a the outward weight of J'. E is the exceptional offset of `F1Table18`.

**F1 results.**
* `f1_light_outward`: every lap in [u, v) that uses the outward side of J' uses the outward side of P'.
* `f1_light_bound`: s ≤ 1, a ≤ s, z + a ≤ 2 (s + a) + 1 and z ≤ 4, and z = 4 only for s = a = 1.
* `f1_q_three_initial`: if q = 3, then U and Z are on the return mask and start at u in the block `otherBlock b` with odd
  symbols.
* `f1_q_three_z_four`: if q = 3, then z = 4. It is not shown that q = 3 occurs.

**Argument.** On an active lap, and at E, where the other crossing is X on the opposite ray, the signed column test applies to
the outward side of P'. All other laps are reflected loops and miss J'. Y never uses its outward side and P' never its south
side, so the outward and the north uses of P' agree. In the block `otherBlock b` the units of J' are south and outward uses,
hence at most s + a, and `block_balance` bounds the total z + a. For q = 3, the south weights 2 and 4 of U and Z and the
common weight 3 give the masks and the blocks at u, and the seven units of U an odd symbol. The first three laps do not visit
a masked cell, so the first south use of each cell is at the offset 0 or 10. It is even, and so is the south counter at u.
The pairings at U and Z and the shared side carry the parity to Z. Then 3 + z units between equal rotors, z even and
3 + z ≥ 4 force equality in the bound z ≤ 4.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The weight z of the link Z-J', the outward side of Z on the light ray. -/
noncomputable def z18 (u v : Nat) (b : Rotor) : Nat :=
  edgeWeight u v ⟨cellZ18 b,(pairSide b).opposite⟩

/-! ## Finite tables -/

private theorem rotor_cases (b r : Rotor) : r = b ∨ r = otherBlock b := by cases b <;> cases r <;> decide

private theorem other_ne (b : Rotor) : b ≠ otherBlock b := by cases b <;> decide

private theorem other_side (b : Rotor) : pairSide (otherBlock b) = (pairSide b).opposite := by cases b <;> rfl

/-- Seven units between equal rotors start from an odd symbol. -/
private theorem seven_odd : ∀ a c : Symbol, rotorOf c = rotorOf a → c.val = (a.val + 7) % 4 → a.val % 2 = 1 := by
  decide

/-- Between equal rotors and from an odd symbol, the number of units is 0 or 3 modulo 4. -/
private theorem odd_units : ∀ a c : Symbol, ∀ n : Fin 4, rotorOf c = rotorOf a → a.val % 2 = 1 →
    c.val = (a.val + n.val) % 4 → n.val = 0 ∨ n.val = 3 := by
  decide

/-! ## One lap of the blank history -/

private theorem used {t : Nat} {q : LatticeHalfEdge} (g : OnGamma (lapIter t Parity.blank) q) : ind t 0 q = 1 :=
  (ind_one_iff t 0 q).mpr g

private theorem unused {t : Nat} {q : LatticeHalfEdge} (g : ¬ OnGamma (lapIter t Parity.blank) q) : ind t 0 q = 0 :=
  (ind_zero_iff t 0 q).mpr g

private theorem ind_eq_ite {t : Nat} {q : LatticeHalfEdge} {C : Prop} [Decidable C]
    (h : OnGamma (lapIter t Parity.blank) q ↔ C) : ind t 0 q = if C then 1 else 0 := by
  by_cases c : C
  · rw [ite_eq_left c]; exact used (h.mpr c)
  · rw [ite_eq_right c]; exact unused fun g => c (h.mp g)

private theorem ind_le_ind {t : Nat} {q q' : LatticeHalfEdge}
    (h : OnGamma (lapIter t Parity.blank) q → OnGamma (lapIter t Parity.blank) q') : ind t 0 q ≤ ind t 0 q' := by
  by_cases g : OnGamma (lapIter t Parity.blank) q
  · rw [used g, used (h g)]
    exact Nat.le_refl 1
  · rw [unused g]
    exact Nat.zero_le _

/-- The side paired with s is used exactly when s is used. -/
private theorem ind_mate {t : Nat} {x : Cell} {c : Rotor} {s s' : Side}
    (hr : rotorOf (lapIter t Parity.blank x) = c) (hm : (Tile.ofRotor (oddColour x) c).mate s = s') :
    ind t 0 ⟨x,s'⟩ = ind t 0 ⟨x,s⟩ := by
  have k := onGamma_mate (lapIter t Parity.blank) x s
  rw [tiling_apply, hr, hm] at k
  exact Nat.le_antisymm (ind_le_ind k.mp) (ind_le_ind k.mpr)

/-- The units of the lap at t in the block c at x. -/
private noncomputable def unitAt (x : Cell) (c : Rotor) (t : Nat) : Nat :=
  lapBit (blockVisit x c) t + lapBit (blockDouble x c) t

private theorem unitAt_in {x : Cell} {c : Rotor} {t : Nat} (h : rotorOf (lapIter t Parity.blank x) = c) :
    unitAt x c t = visitCount (lapIter t Parity.blank) x := by
  unfold unitAt
  rcases visitCount_cases (lapIter t Parity.blank) x with e | e | e
  · rw [e, lapBit_of_not fun g => Nat.ne_of_gt g.2 e, lapBit_of_not fun g => by have := e.symm.trans g.2; omega]
  · rw [e, lapBit_of ⟨h, by omega⟩, lapBit_of_not fun g => by have := e.symm.trans g.2; omega]
  · rw [e, lapBit_of ⟨h, by omega⟩, lapBit_of ⟨h, e⟩]

private theorem unitAt_out {x : Cell} {c : Rotor} {t : Nat} (h : rotorOf (lapIter t Parity.blank x) ≠ c) :
    unitAt x c t = 0 := by
  unfold unitAt
  rw [lapBit_of_not fun g => h g.1, lapBit_of_not fun g => h g.1]

private theorem units_slots (u v p : Nat) (h18 : v = u + 18) (x : Cell) (c : Rotor) :
    blockUnits u v x c = slotSum (fun k => unitAt x c (lap18 u p k)) 18 := by
  unfold blockUnits
  rw [lapTally_slots u v p h18, lapTally_slots u v p h18]
  exact (slotSum_add _ _ _).symm

/-- Block balance for c and the other block. -/
private theorem balance (u v : Nat) (huv : u < v) (h : BlankReturnDataEq u v) (x : Cell) (c : Rotor) :
    blockUnits u v x (otherBlock c) ≤ blockUnits u v x c + 1 := by
  have k := block_balance u v (Nat.le_of_lt huv) x (h.2.1 x)
  cases c
  · exact k.2
  · exact k.1

/-- **One lap at J** on the ray of c. The units in the block c are at most the south and the outward uses, and the units of
both blocks are the uses of the two horizontal sides. -/
private theorem J_lap (t : Nat) (c : Rotor) :
    unitAt (cellJ18 c) c t ≤ ind t 0 ⟨cellJ18 c,Side.south⟩ + ind t 0 ⟨cellJ18 c,pairSide c⟩ ∧
    unitAt (cellJ18 c) c t + unitAt (cellJ18 c) (otherBlock c) t =
      ind t 0 ⟨cellJ18 c,(pairSide c).opposite⟩ + ind t 0 ⟨cellJ18 c,pairSide c⟩ := by
  have e1 : ind t 0 ⟨cellJ18 c,Side.north⟩ + ind t 0 ⟨cellJ18 c,Side.south⟩ =
    visitCount (lapIter t Parity.blank) (cellJ18 c) := ind_ns t 0 _
  have e2 : ind t 0 ⟨cellJ18 c,pairSide c⟩ + ind t 0 ⟨cellJ18 c,(pairSide c).opposite⟩ =
    visitCount (lapIter t Parity.blank) (cellJ18 c) := ind_opp t 0 _ _
  rcases rotor_cases c (rotorOf (lapIter t Parity.blank (cellJ18 c))) with r | r
  · have x : ind t 0 ⟨cellJ18 c,pairSide c⟩ = ind t 0 ⟨cellJ18 c,Side.north⟩ := ind_mate r (by cases c <;> decide)
    rw [unitAt_in r, unitAt_out fun g => other_ne c (r.symm.trans g)]
    omega
  · rw [unitAt_out fun g => other_ne c (g.symm.trans r), unitAt_in r]
    omega

/-- P lies in an even column, so no lap uses its south side. -/
private theorem P_south (t : Nat) (c : Rotor) : ¬ OnGamma (lapIter t Parity.blank) ⟨cellP18 c,Side.south⟩ := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  intro g
  cases c
  · have := (hc (-2)).mp g
    omega
  · have := (hc 2).mp g
    omega

/-- **Outward uses on the ray of c.** If the lap is active, or crosses row zero at the neighbour of the origin on the opposite
ray, then an outward use of J forces one of P. -/
private theorem outward_of_crossing (t : Nat) (c : Rotor)
    (h : ActiveLap t ∨ OnGamma (lapIter t Parity.blank) ⟨pairCell (otherBlock c),Side.south⟩)
    (g : OnGamma (lapIter t Parity.blank) ⟨cellJ18 c,pairSide c⟩) :
    OnGamma (lapIter t Parity.blank) ⟨cellP18 c,pairSide c⟩ := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  apply Classical.byContradiction
  intro n
  cases c
  · have far : a ≠ -1 := by
      rcases h with ⟨z, hz, gz⟩ | s
      · have := (hc z).mp gz
        omega
      · have := (hc 1).mp s
        omega
    exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (-2) (by decide) (by decide)).1
      (by unfold WestOK; omega) n g
  · have far : a ≠ 1 := by
      rcases h with ⟨z, hz, gz⟩ | s
      · have := (hc z).mp gz
        omega
      · have := (hc (-1)).mp s
        omega
    exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc 2 (by decide) (by decide)).2
      (by unfold EastOK; omega) n g

private theorem loop_or (c : Rotor) (t : Nat) (h : Loop18 c t) : WestLoopAt t ∨ EastLoopAt t := by
  cases c
  · exact Or.inl h
  · exact Or.inr h

/-! ## Counters of the blank history -/

/-- The counter of a side does not change over laps that do not use it. -/
private theorem countAt_silent (a : Nat) (q : LatticeHalfEdge) (n : Nat)
    (h : ∀ j, a ≤ j → j < a + n → ¬ OnGamma (lapIter j Parity.blank) q) : countAt (a+n) q = countAt a q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : countAt (a+(n+1)) q = countAt (a+n) q + ind (a+n) 0 q := countAt_step (a+n) q
    rw [e, unused (h (a+n) (Nat.le_add_right _ _) (by omega)), ih fun j h1 h2 => h j h1 (by omega)]
    rfl

/-- Up to and including the first use f of a side from u on, its counter at u has the parity of f. -/
private theorem countAt_first (u f : Nat) (q : LatticeHalfEdge) (hf : u ≤ f) (g : OnGamma (lapIter f Parity.blank) q)
    (h : ∀ j, u ≤ j → j < f → ¬ OnGamma (lapIter j Parity.blank) q) : countAt u q % 2 = f % 2 := by
  have k := countAt_silent u q (f-u) fun j h1 h2 => h j h1 (by omega)
  rw [Nat.add_sub_cancel' hf] at k
  rw [← k]
  exact countAt_mod_two_on_gamma f q g

/-- Paired sides have counters of the same parity. -/
private theorem countAt_mate (t : Nat) {x : Cell} {c : Rotor} {s s' : Side}
    (hr : rotorOf (lapIter t Parity.blank x) = c) (hm : (Tile.ofRotor (oddColour x) c).mate s = s') :
    countAt t ⟨x,s⟩ % 2 = countAt t ⟨x,s'⟩ % 2 := by
  have k : (tiling (lapIter t Parity.blank)).CurveConnected ⟨x,s⟩ ⟨x,(tiling (lapIter t Parity.blank) x).mate s⟩ :=
    .repairing (.refl _)
  rw [tiling_apply, hr, hm] at k
  exact history_constant_on_curve Parity.blank blank_blockAligned t k

private theorem countAt_cross (t : Nat) (q : LatticeHalfEdge) : countAt t (cross q) = countAt t q := by
  rw [countAt_eq, countAt_eq]
  exact blank_counters_crossConsistent t q

private theorem edgeWeight_cross (u v : Nat) (q : LatticeHalfEdge) : edgeWeight u v (cross q) = edgeWeight u v q := by
  unfold edgeWeight
  rw [countAt_cross, countAt_cross]

private theorem total_ns (t : Nat) (x : Cell) :
    blankVisitTotal t x = countAt t ⟨x,Side.north⟩ + countAt t ⟨x,Side.south⟩ := by
  rw [countAt_eq, countAt_eq]
  exact blankVisitTotal_eq_north_add_south t x

/-- The visit total is the sum of the counters of the two horizontal sides, in either orientation. -/
private theorem total_sides (t : Nat) (x : Cell) (b : Rotor) :
    blankVisitTotal t x = countAt t ⟨x,pairSide b⟩ + countAt t ⟨x,(pairSide b).opposite⟩ := by
  have e := blankVisitTotal_eq_count t x
  cases b
  · exact e.trans (Nat.add_comm _ _)
  · exact e

private theorem visits_sides {u v : Nat} (huv : u < v) (x : Cell) (b : Rotor) :
    visitTotal u v x = edgeWeight u v ⟨x,pairSide b⟩ + edgeWeight u v ⟨x,(pairSide b).opposite⟩ := by
  have e := visitTotal_eq_east_add_west (Nat.le_of_lt huv) x
  cases b
  · exact e.trans (Nat.add_comm _ _)
  · exact e

private theorem south_le_visits {u v : Nat} (huv : u < v) (x : Cell) :
    edgeWeight u v ⟨x,Side.south⟩ ≤ visitTotal u v x := by
  have a1 := total_ns u x
  have a2 := total_ns v x
  have a3 := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) x
  have a4 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨x,Side.south⟩
  have a5 := countAt_mono (Nat.le_of_lt huv) ⟨x,Side.north⟩
  omega

/-- The symbol at v in terms of the symbol at u and the visits in between. -/
private theorem symbol_total {u v : Nat} (huv : u < v) (x : Cell) :
    (lapIter v Parity.blank x).val = ((lapIter u Parity.blank x).val + visitTotal u v x) % 4 := by
  have tot := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) x
  rw [blank_symbol_val_eq_visitTotal_mod_four, blank_symbol_val_eq_visitTotal_mod_four]
  omega

/-! ## The outward uses on the light ray -/

/-- **The outward side of J'.** In [u, v) it is used only on laps that use the outward side of P'. On an active lap the signed
column test applies, and at E it applies because the other crossing is at X, on the opposite ray. The other laps are reflected
loops. -/
theorem f1_light_outward (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    ∀ t, u ≤ t → t < v →
      OnGamma (lapIter t Parity.blank) ⟨cellJ18 (otherBlock b),(pairSide b).opposite⟩ →
      OnGamma (lapIter t Parity.blank) ⟨cellP18 (otherBlock b),(pairSide b).opposite⟩ := by
  obtain ⟨E, slots, hl⟩ := f1_row_one_links u v hu hv huv h18 h b p hb hc hz
  intro t ht htv g
  obtain ⟨k, hk, ek, -⟩ := (lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.2 t ht htv
  obtain ⟨-, -, -, -, -, south, -, loops, -⟩ := hl.2 k hk
  rw [ek] at south loops
  have key : ActiveLap t ∨ OnGamma (lapIter t Parity.blank) ⟨pairCell (otherBlock (otherBlock b)),Side.south⟩ := by
    rw [show otherBlock (otherBlock b) = b by cases b <;> rfl]
    by_cases act : ActiveLap t
    · exact Or.inl act
    · by_cases e : k = E
      · exact Or.inr (south.mpr e).1
      · have hw := (loops e act).elim (loop_or _ _) (loop_or _ _)
        exact absurd g ((visitCount_zero_iff _ _).mp
          (reflected_loop_above_zero t hw (cellJ18 (otherBlock b)) (Int.le_refl 1)) _)
  rw [← other_side] at g ⊢
  exact outward_of_crossing t (otherBlock b) key g

/-! ## The light bound -/

/-- If the lap does not use the outward side of Y, then P' does not use its inward side. It never uses its south side, so its
outward and north uses agree. -/
private theorem P_light {u p k : Nat} {b : Rotor}
    (hc : ¬ OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨lightCell b,pairSide (otherBlock b)⟩) :
    ind (lap18 u p k) 0 ⟨cellP18 (otherBlock b),(pairSide (otherBlock b)).opposite⟩ = 0 ∧
    ind (lap18 u p k) 0 ⟨cellP18 (otherBlock b),pairSide (otherBlock b)⟩ =
      ind (lap18 u p k) 0 ⟨cellP18 (otherBlock b),Side.north⟩ := by
  have z : ind (lap18 u p k) 0 ⟨cellP18 (otherBlock b),(pairSide (otherBlock b)).opposite⟩ = 0 := by
    have e : cross ⟨lightCell b,pairSide (otherBlock b)⟩ =
      ⟨cellP18 (otherBlock b),(pairSide (otherBlock b)).opposite⟩ := by cases b <;> rfl
    rw [← e, ind_cross]
    exact unused hc
  have s := unused (P_south (lap18 u p k) (otherBlock b))
  have e1 := ind_opp (lap18 u p k) 0 (cellP18 (otherBlock b)) (pairSide (otherBlock b))
  have e2 := ind_ns (lap18 u p k) 0 (cellP18 (otherBlock b))
  exact ⟨z, by omega⟩

/-- **The light bound.** s is the north weight of P' and a the outward weight of J'. Both are at most one, and the balance of
the two blocks of J' bounds z. -/
theorem f1_light_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    let s := edgeWeight u v ⟨cellP18 (otherBlock b),Side.north⟩
    let a := o18 u v (otherBlock b)
    s ≤ 1 ∧ a ≤ s ∧ z18 u v b + a ≤ 2 * (s + a) + 1 ∧ z18 u v b ≤ 4 ∧
      (z18 u v b = 4 → s = 1 ∧ a = 1) := by
  intro s a
  have out := f1_light_outward u v hu hv huv h18 h b p hb hc hz
  rw [← other_side] at out
  have win := (lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.1
  have PL := fun k hk => P_light (u := u) (p := p) (b := b) (k := k) (hc.2.2.2 k hk).2.2.2.2.2.1
  -- the inward weight of P' is zero, which excludes the large weights
  have s1 : s ≤ 1 := by
    have z : edgeWeight u v ⟨cellP18 (otherBlock b),(pairSide (otherBlock b)).opposite⟩ = 0 := by
      rw [edgeWeight_slots u v p h18]
      exact Nat.le_zero.mp (slotSum_mono _ (fun _ => 0) 18 fun k hk => Nat.le_of_eq (PL k hk).1)
    cases b
    · have z' : edgeWeight u v ⟨(2,0),Side.west⟩ = 0 := z
      have d := even_column_dichotomy u v hu hv huv h 2 (by decide) (by decide)
      show edgeWeight u v ⟨(2,0),Side.north⟩ ≤ 1
      omega
    · have z' : edgeWeight u v ⟨(-2,0),Side.east⟩ = 0 := z
      have d := even_column_dichotomy u v hu hv huv h (-2) (by decide) (by decide)
      show edgeWeight u v ⟨(-2,0),Side.north⟩ ≤ 1
      omega
  have es : s = _ := edgeWeight_slots u v p h18 ⟨cellP18 (otherBlock b),Side.north⟩
  have ea : a = _ := edgeWeight_slots u v p h18 ⟨cellJ18 (otherBlock b),pairSide (otherBlock b)⟩
  have as : a ≤ s := by
    rw [es, ea]
    exact slotSum_mono _ _ 18 fun k hk =>
      Nat.le_trans (ind_le_ind (out _ (win k hk).1 (win k hk).2.1)) (Nat.le_of_eq (PL k hk).2)
  -- the link Z-J' and the side shared by J' and P', seen from J'
  have ez : z18 u v b = _ := (edgeWeight_cross u v ⟨cellZ18 b,(pairSide b).opposite⟩).symm.trans
    ((congrArg (edgeWeight u v) (show cross ⟨cellZ18 b,(pairSide b).opposite⟩ =
      ⟨cellJ18 (otherBlock b),(pairSide (otherBlock b)).opposite⟩ by cases b <;> rfl)).trans (edgeWeight_slots u v p h18 _))
  have south : slotSum (fun k => ind (lap18 u p k) 0 ⟨cellJ18 (otherBlock b),Side.south⟩) 18 = s := by
    rw [es]
    refine slotSum_congr _ _ 18 fun k _ => ?_
    have e : cross ⟨cellP18 (otherBlock b),Side.north⟩ = ⟨cellJ18 (otherBlock b),Side.south⟩ := by cases b <;> rfl
    show ind (lap18 u p k) 0 ⟨cellJ18 (otherBlock b),Side.south⟩ = ind (lap18 u p k) 0 ⟨cellP18 (otherBlock b),Side.north⟩
    rw [← e, ind_cross]
  -- the units of J'
  have inner := slotSum_mono (fun k => unitAt (cellJ18 (otherBlock b)) (otherBlock b) (lap18 u p k)) _ 18
    fun k _ => (J_lap (lap18 u p k) (otherBlock b)).1
  have all := slotSum_congr _ _ 18 fun k _ => (J_lap (lap18 u p k) (otherBlock b)).2
  rw [slotSum_add] at inner
  rw [slotSum_add, slotSum_add] at all
  rw [← units_slots u v p h18] at inner
  rw [← units_slots u v p h18, ← units_slots u v p h18] at all
  have bal := balance u v huv h (cellJ18 (otherBlock b)) (otherBlock b)
  rw [south, ← ea] at inner
  rw [← ez, ← ea] at all
  have bound : z18 u v b + a ≤ 2 * (s + a) + 1 := by omega
  exact ⟨s1, as, bound, by omega, fun e => by omega⟩

/-! ## The start for q = 3 -/

/-- In the block `otherBlock b`, U pairs south with the side towards V. -/
private theorem U_other (b : Rotor) :
    (Tile.ofRotor (oddColour cellU18) (otherBlock b)).mate Side.south = pairSide b := by cases b <;> decide

private theorem U_same (b : Rotor) :
    (Tile.ofRotor (oddColour cellU18) b).mate Side.south = (pairSide b).opposite := by cases b <;> decide

/-- In the block `otherBlock b`, Z pairs north with the side towards U and south with the side towards J'. -/
private theorem Z_other (b : Rotor) :
    (Tile.ofRotor (oddColour (cellZ18 b)) (otherBlock b)).mate Side.north = pairSide b ∧
    (Tile.ofRotor (oddColour (cellZ18 b)) (otherBlock b)).mate Side.south = (pairSide b).opposite := by
  cases b <;> decide

private theorem Z_same (b : Rotor) :
    (Tile.ofRotor (oddColour (cellZ18 b)) b).mate Side.south = pairSide b := by cases b <;> decide

private theorem link_UZ (b : Rotor) : cross ⟨cellU18,(pairSide b).opposite⟩ = ⟨cellZ18 b,pairSide b⟩ := by
  cases b <;> rfl

/-- The south weights of U and Z are 2 and 4. -/
private theorem south_weights {u v p E : Nat} {b : Rotor} {slots : List Nat} (h18 : v = u + 18)
    (hl : F1LinksAt u p b E slots) :
    edgeWeight u v ⟨cellU18,Side.south⟩ = 2 ∧ edgeWeight u v ⟨cellZ18 b,Side.south⟩ = 4 := by
  rw [edgeWeight_slots u v p h18, edgeWeight_slots u v p h18]
  constructor
  · exact (slotSum_congr _ (fun k => if k = 0 ∨ k = 3 then 1 else 0) 18 fun k hk => ind_eq_ite (hl.2 k hk).1).trans
      (by decide)
  · exact (slotSum_congr _ (fun k => if k ∈ [0,3,10,11] then 1 else 0) 18 fun k hk =>
      ind_eq_ite (hl.2 k hk).2.2.1).trans (by decide)

/-- A lap that uses a side of a masked cell is at least u + 3. -/
private theorem masked_late {u v : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) {x : Cell}
    (mask : returnMask u v x) {t : Nat} (ht : u ≤ t) {s : Side} (g : OnGamma (lapIter t Parity.blank) ⟨x,s⟩) :
    u + 3 ≤ t := by
  refine Nat.le_of_not_lt fun l => ?_
  rcases (show t = u ∨ t = u + 1 ∨ t = u + 2 by omega) with k | k | k <;> rw [k] at g
  · exact (visitCount_zero_iff _ _).mp (returnMask_visitCount_zero u v hu hv h x mask) s g
  · exact (visitCount_zero_iff _ _).mp (returnMask_visitCount_one_zero u v hu hv h x mask) s g
  · exact (visitCount_zero_iff _ _).mp (returnMask_visitCount_two_zero u v hu hv h x mask) s g

/-- **An even south counter.** If the south side of a masked cell is used at 0 and 3, possibly at 10 and 11 together, and at no
other offset, then its first use from u on is at 0 or at 10, and its counter at u is even. -/
private theorem south_even {u v p : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (h18 : v = u + 18)
    (h : BlankReturnDataEq u v) (hp : u ≤ p) (hpv : p < v) (he : p % 2 = 0) {x : Cell} (mask : returnMask u v x)
    (h0 : OnGamma (lapIter (lap18 u p 0) Parity.blank) ⟨x,Side.south⟩)
    (h3 : OnGamma (lapIter (lap18 u p 3) Parity.blank) ⟨x,Side.south⟩)
    (h10 : OnGamma (lapIter (lap18 u p 10) Parity.blank) ⟨x,Side.south⟩ ↔
      OnGamma (lapIter (lap18 u p 11) Parity.blank) ⟨x,Side.south⟩)
    (only : ∀ k, k < 18 → OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨x,Side.south⟩ →
      k = 0 ∨ k = 3 ∨ k = 10 ∨ k = 11) :
    countAt u ⟨x,Side.south⟩ % 2 = 0 := by
  obtain ⟨-, win, sur⟩ := lap18_window u v p h18 hp hpv he
  have l3 := masked_late hu hv h mask (win 3 (by decide)).1 h3
  have w0 := win 0 (by decide)
  have w10 := win 10 (by decide)
  by_cases g : OnGamma (lapIter (lap18 u p 10) Parity.blank) ⟨x,Side.south⟩ ∧ lap18 u p 10 < lap18 u p 0
  · obtain ⟨g10, lt⟩ := g
    have l11 := masked_late hu hv h mask (win 11 (by decide)).1 (h10.mp g10)
    refine (countAt_first u (lap18 u p 10) _ w10.1 g10 fun j hj hjf gj => ?_).trans w10.2.2
    obtain ⟨k, hk, ek, -⟩ := sur j hj (by omega)
    rw [← ek] at gj hjf
    rcases only k hk gj with rfl | rfl | rfl | rfl <;> unfold lap18 at * <;> omega
  · refine (countAt_first u (lap18 u p 0) _ w0.1 h0 fun j hj hjf gj => ?_).trans w0.2.2
    obtain ⟨k, hk, ek, -⟩ := sur j hj (by omega)
    rw [← ek] at gj hjf
    rcases only k hk gj with rfl | rfl | rfl | rfl
    · omega
    · unfold lap18 at *
      omega
    · exact g ⟨gj, hjf⟩
    · have l11 := masked_late hu hv h mask (win 11 (by decide)).1 gj
      have n : ¬ lap18 u p 10 < lap18 u p 0 := fun l => g ⟨h10.mpr gj, l⟩
      unfold lap18 at *
      omega

/-- **The start for q = 3.** U and Z are on the return mask and start at u in the block `otherBlock b` with odd symbols. -/
theorem f1_q_three_initial (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hq : q18 u v b = 3) :
    returnMask u v cellU18 ∧ returnMask u v (cellZ18 b) ∧
    rotorOf (lapIter u Parity.blank cellU18) = otherBlock b ∧
    rotorOf (lapIter u Parity.blank (cellZ18 b)) = otherBlock b ∧
    (lapIter u Parity.blank cellU18).val % 2 = 1 ∧
    (lapIter u Parity.blank (cellZ18 b)).val % 2 = 1 := by
  obtain ⟨E, slots, hl⟩ := f1_row_one_links u v hu hv huv h18 h b p hb hc hz
  have r4 : edgeWeight u v ⟨cellU18,pairSide b⟩ = 4 := (f1_four_uses u v hu hv huv h18 h b p hb hc hz).1
  have qU : edgeWeight u v ⟨cellU18,(pairSide b).opposite⟩ = 3 := hq
  have qZ : edgeWeight u v ⟨cellZ18 b,pairSide b⟩ = 3 := by rw [← link_UZ, edgeWeight_cross]; exact hq
  obtain ⟨sU, sZ⟩ := south_weights h18 hl
  obtain ⟨maskU, apartU⟩ := unequal_weight_parities_mask u v hu hv huv h cellU18 Side.south (pairSide b).opposite
    (by rw [sU, qU]; decide)
  obtain ⟨maskZ, apartZ⟩ := unequal_weight_parities_mask u v hu hv huv h (cellZ18 b) Side.south (pairSide b)
    (by rw [sZ, qZ]; decide)
  have rotU := (rotor_cases b (rotorOf (lapIter u Parity.blank cellU18))).resolve_left fun r => apartU (by
    rw [tiling_apply, r]; exact U_same b)
  have rotZ := (rotor_cases b (rotorOf (lapIter u Parity.blank (cellZ18 b)))).resolve_left fun r => apartZ (by
    rw [tiling_apply, r]; exact Z_same b)
  have oddU : (lapIter u Parity.blank cellU18).val % 2 = 1 := by
    refine seven_odd _ _ (h.2.1 cellU18) ?_
    have e := symbol_total huv cellU18
    rwa [visits_sides huv cellU18 b, r4, qU] at e
  have evenU : countAt u ⟨cellU18,Side.south⟩ % 2 = 0 :=
    south_even hu hv h18 h hc.1 hc.2.1 hc.2.2.1 maskU ((hl.2 0 (by decide)).1.mpr (by decide))
      ((hl.2 3 (by decide)).1.mpr (by decide))
      ⟨fun g => absurd ((hl.2 10 (by decide)).1.mp g) (by decide),
        fun g => absurd ((hl.2 11 (by decide)).1.mp g) (by decide)⟩
      fun k hk g => by have := (hl.2 k hk).1.mp g; omega
  have evenZ : countAt u ⟨cellZ18 b,Side.south⟩ % 2 = 0 :=
    south_even hu hv h18 h hc.1 hc.2.1 hc.2.2.1 maskZ ((hl.2 0 (by decide)).2.2.1.mpr (by decide))
      ((hl.2 3 (by decide)).2.2.1.mpr (by decide))
      ⟨fun _ => (hl.2 11 (by decide)).2.2.1.mpr (by decide), fun _ => (hl.2 10 (by decide)).2.2.1.mpr (by decide)⟩
      fun k hk g => by
        have m := (hl.2 k hk).2.2.1.mp g
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        exact m
  refine ⟨maskU, maskZ, rotU, rotZ, oddU, ?_⟩
  -- the odd counter of the link U-Z becomes the north counter of Z
  have c1 := countAt_mate u rotU (U_other b)
  have c2 := total_sides u cellU18 b
  have c3 : countAt u ⟨cellZ18 b,pairSide b⟩ = countAt u ⟨cellU18,(pairSide b).opposite⟩ := by
    rw [← link_UZ, countAt_cross]
  have c4 := countAt_mate u rotZ (Z_other b).1
  have c5 := total_ns u (cellZ18 b)
  rw [blank_symbol_val_eq_visitTotal_mod_four] at oddU ⊢
  omega

/-- **The weight z for q = 3.** Z has 3 + z units from an odd symbol to the same rotor. As z is even and 3 + z is at least the
south weight 4, z is a positive multiple of 4, and the light bound gives z = 4. -/
theorem f1_q_three_z_four (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hq : q18 u v b = 3) :
    z18 u v b = 4 := by
  obtain ⟨E, slots, hl⟩ := f1_row_one_links u v hu hv huv h18 h b p hb hc hz
  obtain ⟨-, -, -, rotZ, -, oddZ⟩ := f1_q_three_initial u v hu hv huv h18 h b p hb hc hz hq
  have z4 := (f1_light_bound u v hu hv huv h18 h b p hb hc hz).2.2.2.1
  have sZ := (south_weights h18 hl).2
  have qZ : edgeWeight u v ⟨cellZ18 b,pairSide b⟩ = 3 := by rw [← link_UZ, edgeWeight_cross]; exact hq
  have tot : visitTotal u v (cellZ18 b) = 3 + z18 u v b := by rw [visits_sides huv (cellZ18 b) b, qZ]; rfl
  have low := south_le_visits huv (cellZ18 b)
  have even : z18 u v b % 2 = 0 := by
    apply Classical.byContradiction
    intro o
    refine (unequal_weight_parities_mask u v hu hv huv h (cellZ18 b) Side.south (pairSide b).opposite ?_).2 ?_
    · have o' : edgeWeight u v ⟨cellZ18 b,(pairSide b).opposite⟩ % 2 ≠ 0 := o
      omega
    · rw [tiling_apply, rotZ]
      exact (Z_other b).2
  have e := symbol_total huv (cellZ18 b)
  have m := odd_units _ _ ⟨visitTotal u v (cellZ18 b) % 4, Nat.mod_lt _ (by decide)⟩ (h.2.1 (cellZ18 b)) oddZ
    (by rw [e]; show _ = (_ + _ % 4) % 4; omega)
  have m' : visitTotal u v (cellZ18 b) % 4 = 0 ∨ visitTotal u v (cellZ18 b) % 4 = 3 := m
  omega

end TurmiteLean.Highways.PlateauEighteenLap
