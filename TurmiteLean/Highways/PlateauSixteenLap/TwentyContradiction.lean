import TurmiteLean.Highways.PlateauSixteenLap.YBlockOrder

/-!
# The starting symbol of X at the group R, and the exclusion of W = 20 at separation sixteen

**Setting.** `u` and `v` = u + 16 are odd returns of the actual blank history with equal return data, and W is the sum of the
two horizontal weights of O = (0, 0) over [u, v). As in `YBlockOrder`, b is the rotor of the heavier side of O, A the block
b, B the block `otherBlock b` and X = `pairCell b`. p is the mark with a double mate and P its pair, r the mark with a single
mate and R its four-lap group. No periodicity or symmetry of the history, occurrence, first contact or terminality is
assumed, and no stage is evaluated.

**Index.** `prLap u v p k` is the lap k places after the even lap of P in the cyclic order of [u, v), where u follows v - 1.
P has the offsets 0 and 1, with p at p % 2. Put a = `splitStart p`, which is 2 for even p and 4 for odd p. R has the offsets
a + 4, ..., a + 7. The laps strictly between P and R have the offsets 2, ..., a + 3. They may run through the join.

**First calculation, conditional on the displayed inputs.** Let the outward side of X be used at most at p, r and their
mates, and let O have the schedule `FiveBBlocks`. Between P and R the outward side is then not used and O is visited once per
lap. X is visited once if O starts in A and not at all if O starts in B, which is at a and a + 1. With the two double visits
to X on P this gives its symbols. A₀, A₁, B₀ are the first and second symbol of A and the first symbol of B, read before the
lap, and d is a double visit.

  offset      0    1    2    3    4    5    6    7    8
  even p      A₀d  B₀d  A₀   A₀   A₀   A₁   B₀               visits at 2, ..., 5: 0 0 1 1
  odd p       B₀d  A₀d  B₀   B₁   A₀   A₀   A₀   A₁   B₀     visits at 2, ..., 7: 1 1 0 0 1 1

In both cases X starts R at B₀ (`x_starts_group_other`). The parity of p, not the direction b, selects the row.

**Second calculation, conditional on the table of R.** `FourLapGroup` has X at A₀ before the first lap of R, for either
parity of r (`x_group_requires_same`). The first calculation does not use this table, and the second does not use the first.

**The join.** The symbol of X at v is that at u, because X lies in row zero off the return mask. Only this is used there.

**Excluded.** `sixteen_lap_w20_exclusion`: two odd returns with equal return data and v = u + 16 do not have W = 20. The
layout results supply one b, p and r for which both calculations apply, and B₀ and A₀ are in different blocks.

**Open.** The case W = 16 at this separation is not treated. So separation sixteen is not excluded here, and the general
bound on the separation is unchanged.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- Before lap t the cell X = `pairCell b` has the first symbol of the block c. -/
def XFirst (b c : Rotor) (t : Nat) : Prop :=
  rotorOf (lapIter t Parity.blank (pairCell b)) = c ∧
  (lapIter t Parity.blank (pairCell b)).val % 2 = 0

/-- Outward uses of X in [u, v) can occur only at p, r and their mates. That they occur there is not claimed. -/
def XOutwardOnly (u v : Nat) (b : Rotor) (p r : Nat) : Prop :=
  ∀ t, u ≤ t → t < v →
    OnGamma (lapIter t Parity.blank) ⟨pairCell b, pairSide b⟩ →
    t = p ∨ t = mirrorMate u v p ∨ t = r ∨ t = mirrorMate u v r

/-- The visits to X at the offsets 2, ..., `splitStart p` + 3, strictly between P and R: none outward, none at all at the
offsets `splitStart p` and `splitStart p` + 1, and one inward visit at each of the others. -/
def XBetween (u v : Nat) (b : Rotor) (p : Nat) : Prop :=
  ∀ k, 2 ≤ k → k < splitStart p + 4 →
    let σ := lapIter (prLap u v p k) Parity.blank
    ¬OnGamma σ ⟨pairCell b, pairSide b⟩ ∧
    (OnGamma σ ⟨pairCell b, (pairSide b).opposite⟩ ↔ visitCount σ (pairCell b) = 1) ∧
    visitCount σ (pairCell b) = (if k = splitStart p ∨ k = splitStart p + 1 then 0 else 1)

/-! ## Finite tables -/

private theorem other_ne (b : Rotor) : otherBlock b ≠ b := by cases b <;> decide

private theorem block_cases (a b : Rotor) : a = b ∨ a = otherBlock b := by cases a <;> cases b <;> decide

/-- In the block b the south side of O is paired with the side towards X. -/
private theorem origin_same (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) b).mate Side.south = pairSide b := by cases b <;> decide

/-- In the other block it is paired with the side away from X. -/
private theorem origin_other (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) (otherBlock b)).mate Side.south = (pairSide b).opposite := by cases b <;> decide

private theorem common_edge (b : Rotor) :
    cross ⟨(0,0), pairSide b⟩ = ⟨pairCell b, (pairSide b).opposite⟩ := by cases b <;> rfl

private theorem pair_column (b : Rotor) : ∃ i : Int, (i = 1 ∨ i = -1) ∧ pairCell b = (i,0) := by
  cases b
  · exact ⟨-1, Or.inr rfl, rfl⟩
  · exact ⟨1, Or.inl rfl, rfl⟩

/-- The symbol relative to the block b: 0, 1 stand for A₀, A₁ and 2, 3 for B₀, B₁. -/
private def res (b : Rotor) (a : Symbol) : Nat := (a.val + (if b = .left then 0 else 2)) % 4

private theorem res_same : ∀ (b : Rotor) (a : Symbol), res b a = 0 ↔ rotorOf a = b ∧ a.val % 2 = 0 := by
  intro b
  cases b <;> decide

private theorem res_other : ∀ (b : Rotor) (a : Symbol), res b a = 2 ↔ rotorOf a = otherBlock b ∧ a.val % 2 = 0 := by
  intro b
  cases b <;> decide

private theorem res_add : ∀ (b : Rotor) (a : Symbol) (m : Fin 3),
    res b (a + increment m.val) = (res b a + m.val) % 4 := by
  intro b
  cases b <;> decide

/-! ## Between P and R -/

/-- The four laps at which the outward side of X may be used have offsets outside 2, ..., a + 3. -/
private theorem no_outward (u v : Nat) (hu : u % 2 = 1) (h16 : v = u + 16)
    (b : Rotor) (p : Nat) (hp : u ≤ p) (hpv : p < v) (r : Nat) (hr : u ≤ r) (hrv : r < v)
    (ho : XOutwardOnly u v b p r) (hG : ∀ j, j < 4 → groupLap u r j = prLap u v p (splitStart p + 4 + j))
    (k : Nat) (h2 : 2 ≤ k) (hk : k < splitStart p + 4) :
    ¬ OnGamma (lapIter (prLap u v p k) Parity.blank) ⟨pairCell b, pairSide b⟩ := by
  intro g
  obtain ⟨win, inj, -, -, Lp, Lm⟩ := prLap_window u v hu h16 p hp hpv
  obtain ⟨-, -, -, -, -, wE, wO⟩ := groupLap_window u v hu h16 r hr hrv
  have a4 : splitStart p ≤ 4 := by unfold splitStart; omega
  have group : ∀ j, j < 4 → prLap u v p k ≠ groupLap u r j := by
    intro j hj e
    have := inj k (splitStart p + 4 + j) (by omega) (by omega) (e.trans (hG j hj))
    omega
  rcases ho _ (win k).1 (win k).2 g with e | e | e | e
  · have := inj k (p % 2) (by omega) (by omega) (e.trans Lp.symm)
    omega
  · have := inj k (1 - p % 2) (by omega) (by omega) (e.trans Lm.symm)
    omega
  · rcases Nat.mod_two_eq_zero_or_one r with c | c
    · exact group 0 (by decide) (e.trans (wE c).1.symm)
    · exact group 3 (by decide) (e.trans (wO c).1.symm)
  · rcases Nat.mod_two_eq_zero_or_one r with c | c
    · exact group 1 (by decide) (e.trans (wE c).2.symm)
    · exact group 2 (by decide) (e.trans (wO c).2.symm)

/-- The side of O paired with south is used on every lap. -/
private theorem origin_side {t : Nat} {c : Rotor} {s : Side} (hr : rotorOf (lapIter t Parity.blank (0,0)) = c)
    (hm : (Tile.ofRotor (oddColour (0,0)) c).mate Side.south = s) : ind t 0 ⟨(0,0),s⟩ = 1 := by
  have k := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  rw [tiling_apply, hr, hm] at k
  exact (ind_one_iff t 0 _).mpr (k.mpr ((ind_one_iff t 0 _).mp (origin_south_one t 0)))

/-- The use of the edge between O and X on a lap with at most one visit to O. -/
private theorem inward_ind (b : Rotor) (t : Nat) (hc : visitCount (lapIter t Parity.blank) (0,0) ≠ 2) :
    (rotorOf (lapIter t Parity.blank (0,0)) = b → ind t 0 ⟨pairCell b, (pairSide b).opposite⟩ = 1) ∧
    (rotorOf (lapIter t Parity.blank (0,0)) = otherBlock b →
      ind t 0 ⟨pairCell b, (pairSide b).opposite⟩ = 0) := by
  have e : ind t 0 ⟨pairCell b, (pairSide b).opposite⟩ = ind t 0 ⟨(0,0), pairSide b⟩ := by
    rw [← common_edge]
    exact ind_cross t 0 _
  have eO : ind t 0 ⟨(0,0),pairSide b⟩ + ind t 0 ⟨(0,0),(pairSide b).opposite⟩ =
    visitCount (lapIter t Parity.blank) (0,0) := ind_opp t 0 _ _
  have le := visitCount_le_two (lapIter t Parity.blank) (0,0)
  rw [e]
  refine ⟨fun h => origin_side h (origin_same b), fun h => ?_⟩
  have := origin_side h (origin_other b)
  omega

/-- **X between P and R.** O is visited once on each of these laps, through the side towards X exactly when it starts in A.
X is not used from outside, so its visits are the uses of the common edge. -/
theorem x_between_pair_and_group (u v : Nat) (hu : u % 2 = 1) (h16 : v = u + 16)
    (b : Rotor) (p : Nat) (hp : u ≤ p) (hpv : p < v) (r : Nat) (hr : u ≤ r) (hrv : r < v)
    (ho : XOutwardOnly u v b p r) (hB : FiveBBlocks u v b p r) :
    XBetween u v b p := by
  obtain ⟨hG, -, -, -, -, -, -, -, hs⟩ := hB
  intro k h2 hk σ
  have a4 : splitStart p ≤ 4 := by unfold splitStart; omega
  have out := no_outward u v hu h16 b p hp hpv r hr hrv ho hG k h2 hk
  have sB : rotorOf (lapIter (prLap u v p k) Parity.blank (0,0)) = otherBlock b ↔
      k = p % 2 ∨ k = splitStart p ∨ k = splitStart p + 1 ∨ k = splitStart p + 4 ∨ k = splitStart p + 7 ∨
        k = splitStart p + 10 ∨ k = splitStart p + 11 := (hs k (by omega)).1
  have sD : visitCount (lapIter (prLap u v p k) Parity.blank) (0,0) = 2 ↔
      k = 0 ∨ k = 1 ∨ k = splitStart p + 4 ∨ k = splitStart p + 7 := (hs k (by omega)).2
  have hc : visitCount (lapIter (prLap u v p k) Parity.blank) (0,0) ≠ 2 := by
    intro d
    have := sD.mp d
    omega
  obtain ⟨inA, inB⟩ := inward_ind b (prLap u v p k) hc
  have z : ind (prLap u v p k) 0 ⟨pairCell b, pairSide b⟩ = 0 := (ind_zero_iff _ 0 _).mpr out
  have eX : ind (prLap u v p k) 0 ⟨pairCell b, pairSide b⟩ +
      ind (prLap u v p k) 0 ⟨pairCell b, (pairSide b).opposite⟩ =
    visitCount (lapIter (prLap u v p k) Parity.blank) (pairCell b) := ind_opp _ 0 _ _
  have one := ind_one_iff (prLap u v p k) 0 ⟨pairCell b, (pairSide b).opposite⟩
  rw [z, Nat.zero_add] at eX
  rw [eX] at one inA inB
  refine ⟨out, one.symm, ?_⟩
  show visitCount (lapIter (prLap u v p k) Parity.blank) (pairCell b) = _
  by_cases c : k = splitStart p ∨ k = splitStart p + 1
  · rw [ite_eq_left c]
    exact inB (sB.mpr (by omega))
  · rw [ite_eq_right c]
    rcases block_cases (rotorOf (lapIter (prLap u v p k) Parity.blank (0,0))) b with h | h
    · exact inA h
    · have := sB.mp h
      omega

/-! ## The symbols of X from P to R -/

/-- At the cyclic successor the residue of X advances by its visit count. At the join the symbol at v is that at u. -/
private theorem x_next (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hp : u ≤ p) (hpv : p < v) (k : Nat) :
    res b (lapIter (prLap u v p (k+1)) Parity.blank (pairCell b)) =
      (res b (lapIter (prLap u v p k) Parity.blank (pairCell b)) +
        visitCount (lapIter (prLap u v p k) Parity.blank) (pairCell b)) % 4 := by
  have step : ∀ t, res b (lapIter (t+1) Parity.blank (pairCell b)) =
      (res b (lapIter t Parity.blank (pairCell b)) + visitCount (lapIter t Parity.blank) (pairCell b)) % 4 := by
    intro t
    have e : lapIter (t+1) Parity.blank (pairCell b) = lapIter t Parity.blank (pairCell b) +
        increment (visitCount (lapIter t Parity.blank) (pairCell b)) := symbol_step t 0 _
    rw [e]
    exact res_add b _ ⟨_, Nat.lt_succ_of_le (visitCount_le_two _ _)⟩
  have join : lapIter v Parity.blank (pairCell b) = lapIter u Parity.blank (pairCell b) := by
    obtain ⟨i, hi, e⟩ := pair_column b
    rw [e, field_eq_toggle u v hu hv h]
    refine toggleOn_of_not _ fun hx => ?_
    have := mask_ne u v hu hv h i hx
    omega
  rw [(prLap_window u v hu h16 p hp hpv).2.2.2.1 k]
  generalize prLap u v p k = s
  split
  · next e => rw [← join, ← e]; exact step _
  · exact step _

/-- **Even p.** A₀ and B₀ with double visits on P, A₀ at offset 2, and B₀ at offset 6 after the visits 0, 0, 1, 1. -/
theorem x_after_even_mark (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hp : u ≤ p) (hpv : p < v) (he : p % 2 = 0)
    (hpX : GroupVisit (pairCell b) b 0 2 p)
    (hmX : GroupVisit (pairCell b) (otherBlock b) 0 2 (mirrorMate u v p))
    (hx : XBetween u v b p) :
    XFirst b b (prLap u v p 2) ∧
    XFirst b (otherBlock b) (prLap u v p 6) := by
  obtain ⟨-, -, -, -, L0, L1⟩ := prLap_window u v hu h16 p hp hpv
  have next := x_next u v hu hv h16 h b p hp hpv
  have ha : splitStart p = 2 := by unfold splitStart; omega
  rw [he] at L0 L1
  rw [← L0] at hpX
  rw [← L1] at hmX
  have r0 := (res_same b _).mpr ⟨hpX.1, hpX.2.1⟩
  have c0 := hpX.2.2
  have c1 : visitCount (lapIter (prLap u v p 1) Parity.blank) (pairCell b) = 2 := hmX.2.2
  have c2 := (hx 2 (by omega) (by omega)).2.2
  have c3 := (hx 3 (by omega) (by omega)).2.2
  have c4 := (hx 4 (by omega) (by omega)).2.2
  have c5 := (hx 5 (by omega) (by omega)).2.2
  rw [ha] at c2 c3 c4 c5
  have r1 := next 0
  rw [r0, c0] at r1
  have r2 := next 1
  rw [r1, c1] at r2
  have r3 := next 2
  rw [r2, c2] at r3
  have r4 := next 3
  rw [r3, c3] at r4
  have r5 := next 4
  rw [r4, c4] at r5
  have r6 := next 5
  rw [r5, c5] at r6
  exact ⟨(res_same b _).mp r2, (res_other b _).mp r6⟩

/-- **Odd p.** B₀ and A₀ with double visits on P, B₀ at offset 2, and B₀ at offset 8 after the visits 1, 1, 0, 0, 1, 1. -/
theorem x_after_odd_mark (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hp : u ≤ p) (hpv : p < v) (he : p % 2 = 1)
    (hpX : GroupVisit (pairCell b) b 0 2 p)
    (hmX : GroupVisit (pairCell b) (otherBlock b) 0 2 (mirrorMate u v p))
    (hx : XBetween u v b p) :
    XFirst b (otherBlock b) (prLap u v p 2) ∧
    XFirst b (otherBlock b) (prLap u v p 8) := by
  obtain ⟨-, -, -, -, L1, L0⟩ := prLap_window u v hu h16 p hp hpv
  have next := x_next u v hu hv h16 h b p hp hpv
  have ha : splitStart p = 4 := by unfold splitStart; omega
  rw [he] at L0 L1
  rw [← L1] at hpX
  rw [← L0] at hmX
  have r0 : res b (lapIter (prLap u v p 0) Parity.blank (pairCell b)) = 2 :=
    (res_other b _).mpr ⟨hmX.1, hmX.2.1⟩
  have c0 : visitCount (lapIter (prLap u v p 0) Parity.blank) (pairCell b) = 2 := hmX.2.2
  have c1 := hpX.2.2
  have c2 := (hx 2 (by omega) (by omega)).2.2
  have c3 := (hx 3 (by omega) (by omega)).2.2
  have c4 := (hx 4 (by omega) (by omega)).2.2
  have c5 := (hx 5 (by omega) (by omega)).2.2
  have c6 := (hx 6 (by omega) (by omega)).2.2
  have c7 := (hx 7 (by omega) (by omega)).2.2
  rw [ha] at c2 c3 c4 c5 c6 c7
  have r1 := next 0
  rw [r0, c0] at r1
  have r2 := next 1
  rw [r1, c1] at r2
  have r3 := next 2
  rw [r2, c2] at r3
  have r4 := next 3
  rw [r3, c3] at r4
  have r5 := next 4
  rw [r4, c4] at r5
  have r6 := next 5
  rw [r5, c5] at r6
  have r7 := next 6
  rw [r6, c6] at r7
  have r8 := next 7
  rw [r7, c7] at r8
  exact ⟨(res_other b _).mp r2, (res_other b _).mp r8⟩

/-- **X starts R at B₀**, for either parity of p. The table of X on R is not an input. -/
theorem x_starts_group_other (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hp : u ≤ p) (hpv : p < v) (r : Nat) (hr : u ≤ r) (hrv : r < v)
    (hpX : GroupVisit (pairCell b) b 0 2 p)
    (hmX : GroupVisit (pairCell b) (otherBlock b) 0 2 (mirrorMate u v p))
    (ho : XOutwardOnly u v b p r) (hB : FiveBBlocks u v b p r) :
    XFirst b (otherBlock b) (groupLap u r 0) := by
  have hx := x_between_pair_and_group u v hu h16 b p hp hpv r hr hrv ho hB
  have e : groupLap u r 0 = prLap u v p (splitStart p + 4 + 0) := hB.1 0 (by decide)
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one p with c | c
  · have ha : splitStart p + 4 + 0 = 6 := by unfold splitStart; omega
    rw [ha]
    exact (x_after_even_mark u v hu hv h16 h b p hp hpv c hpX hmX hx).2
  · have ha : splitStart p + 4 + 0 = 8 := by unfold splitStart; omega
    rw [ha]
    exact (x_after_odd_mark u v hu hv h16 h b p hp hpv c hpX hmX hx).2

/-! ## The requirement of R and the exclusion -/

/-- **R needs X at A₀.** Both rows of X in the table of R start with the first symbol of the block b. -/
theorem x_group_requires_same (u : Nat) (b : Rotor) (r : Nat) (hR : FourLapGroup u b r) :
    XFirst b b (groupLap u r 0) := by
  obtain ⟨-, -, -, -, ⟨-, x, -⟩ | ⟨-, x, -⟩⟩ := hR
  · exact ⟨x.1, x.2.1⟩
  · exact ⟨x.1, x.2.1⟩

/-- **W = 20 is impossible at separation sixteen.** Before the first lap of R the cell X would be both at B₀ and at A₀. -/
theorem sixteen_lap_w20_exclusion (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v) :
    edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ ≠ 20 := by
  intro hW
  obtain ⟨b, i, j, p, r, -, -, hf, hpr, hl, -, -, -, hB⟩ := twenty_y_block_order u v hu hv huv h16 h hW
  obtain ⟨⟨p1, p2, -⟩, ⟨r1, r2, -⟩, -, -, hpX, hmX, hR, -⟩ := hl
  have ho : XOutwardOnly u v b p r := by
    intro t ht htv g
    have k := (hf t ht htv).1.mp g
    rcases hpr with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    · exact k
    · rcases k with k | k | k | k
      · exact Or.inr (Or.inr (Or.inl k))
      · exact Or.inr (Or.inr (Or.inr k))
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
  have atB := x_starts_group_other u v hu hv h16 h b p p1 p2 r r1 r2 hpX hmX ho hB
  have atA := x_group_requires_same u b r hR
  exact other_ne b (atB.1.symm.trans atA.1)

end TurmiteLean.Highways.PlateauSixteenLap
