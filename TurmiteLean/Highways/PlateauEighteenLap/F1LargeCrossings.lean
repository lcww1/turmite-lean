import TurmiteLean.Highways.PlateauEighteenLap.F1Immediate

/-!
# The crossings of R and T when the north weight of T is at least 7

**General helpers.** `south_silent18` gives the absence of south uses at T on either ray. When the lap uses T.north,
`north_res_parity` gives the parity of T's residue. Both apply to any lap of the actual blank history. `lap_R18`, `lap_T18` describe one arbitrary lap. The lemmas on sequences are arithmetic: they assume the
listed relations on functions of the index and mention no stage. `ind_side18` and `side_of_ind18` only translate between offsets
and indices, for u at the offset 5.

**Conditional scope of the F1 result.** The premises of `f1_large_crossings` are those of `F1OuterSplit`: odd returns `u` and
`v` = u + 18 of the actual blank history with equal return data, `ZeroOut18`, w = 4, q = 4, the exceptional offset E = 0, no visit
to V at E, some double visit to J in [u, v) at no prescribed lap, and u at the offset 5. In addition T has north weight at least 7.
None of these premises is derived here, and the last one is an extra assumption: the case of weight at most 1 is not treated. The
conclusions are necessary conditions on such a hypothetical pair, for both physical orientations b. It is not shown that such a
pair occurs, or that none does. No schedule of B and no separation is excluded. No stage is evaluated.

**Notation.** As in `F1OuterSplit`. The index i is the lap u + i, so the offsets 8, 9, 10, 11, 16, 17, 0, 1, 2, 3, 4 are the
indices 3, 4, 5, 6, 11, ..., 17. D is the offset of the only north use of R.

**Argument.** R has five visits, so some visit is from the block b. If R were in the other block at the offset 2, its inward and
north sides would be used up there and no visit from b would remain. So the inward side is paired with south at 2. The north use is
paired with the outward side, hence T is entered through its inward side, which needs a crossing at X or at R: D is 0 or 2. T is
silent at the other of these two offsets. The seven or eight visits to T are single, with the last two from b. The residues at T
then follow backwards, and the parity of the counter decides which lap is missing when the weight is 7.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

/-- The uses of R and T by offsets, with D the offset of the north use of R, and the tile pairings of R at D and at 2. -/
def F1LargeRT18 (u v p : Nat) (b : Rotor) (D : Nat) : Prop :=
  let m := pairSide b
  let r := cellR18 b
  let x := cellT18 b
  let h := edgeWeight u v ⟨x,Side.north⟩
  (D = 0 ∨ D = 2) ∧
  F1Side18 u p r Side.south [10,11,2,3] ∧
  F1Side18 u p r Side.north [D] ∧
  F1Side18 u p x m.opposite [10,11,D,3] ∧
  ((h = 7 ∧ F1Side18 u p x m [9,16,17]) ∨
   (h = 8 ∧ F1Side18 u p x m [8,9,16,17])) ∧
  (tiling (lapIter (lap18 u p D) Parity.blank) r).mate Side.north = m ∧
  (tiling (lapIter (lap18 u p 2) Parity.blank) r).mate m.opposite = Side.south

/-! ## Offsets and indices -/

/-- The value at the lap u + i of a side with listed offsets. -/
theorem ind_side18 {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) (hcut : lap18 u p 5 = u) {x : Cell} {s : Side}
    {ks : List Nat} (g : F1Side18 u p x s ks) (i : Nat) (hi : i < 18) :
    ind (u+i) 0 ⟨x,s⟩ = if (i+5) % 18 ∈ ks then 1 else 0 := by
  have k := g ((i+5) % 18) (Nat.mod_lt _ (by decide))
  rw [(cut_at18 hc hcut _).2, show ((i+5) % 18 + 13) % 18 = i by omega] at k
  split
  · next h => exact ind_used18 (k.mpr h)
  · next h => exact ind_unused18 fun o => h (k.mp o)

/-- The listed offsets of a side with known values at the laps u + i. -/
theorem side_of_ind18 {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) (hcut : lap18 u p 5 = u) {x : Cell} {s : Side}
    {ks : List Nat} (f : Nat → Nat) (g : ∀ i, i < 18 → ind (u+i) 0 ⟨x,s⟩ = f i)
    (hf : ∀ k, k < 18 → (f ((k+13) % 18) = 1 ↔ k ∈ ks)) : F1Side18 u p x s ks := by
  intro k hk
  have e := cut_at18 hc hcut k
  rw [e.2, ← hf k hk, ← g _ e.1]
  exact (ind_one_iff (u + (k+13) % 18) 0 _).symm

/-! ## One lap at R and at T -/

theorem lap_R18 (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (cellR18 b) t) (ind t 0 ⟨cellR18 b,Side.north⟩) (ind t 0 ⟨cellR18 b,Side.south⟩)
      (ind t 0 ⟨cellT18 b,(pairSide b).opposite⟩) (ind t 0 ⟨cellR18 b,(pairSide b).opposite⟩) := by
  have k := cell_lap18 t (cellR18 b) b (pairSide b) (pairSide b).opposite
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e : cross ⟨cellR18 b,pairSide b⟩ = ⟨cellT18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross]
  exact k

theorem south_silent18 (b : Rotor) (t : Nat) : ind t 0 ⟨cellT18 b,Side.south⟩ = 0 := by
  cases b
  · exact ind_axis_even t 0 (-4) (by decide) (by decide)
  · exact ind_axis_even t 0 4 (by decide) (by decide)

theorem lap_T18 (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (cellT18 b) t) (ind t 0 ⟨cellT18 b,Side.north⟩) 0
      (ind t 0 ⟨cellT18 b,(pairSide b).opposite⟩) (ind t 0 ⟨cellT18 b,pairSide b⟩) := by
  have k := cell_lap18 t (cellT18 b) b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  rwa [south_silent18] at k

/-- On a lap with a visit to T the residue of T has the parity of the lap. -/
theorem north_res_parity (b : Rotor) (t : Nat) (h : ind t 0 ⟨cellT18 b,Side.north⟩ = 1) :
    relRes18 b (cellT18 b) t % 2 = t % 2 := by
  have c := countAt_mod_two_on_gamma t _ (used_ind18 h)
  have e : blankVisitTotal t (cellT18 b) = countAt t ⟨cellT18 b,Side.north⟩ := by
    cases b
    · exact even_column_total_eq_north t (-4) (by decide) (by decide)
    · exact even_column_total_eq_north t 4 (by decide) (by decide)
  have s := blank_symbol_val_eq_visitTotal_mod_four t (cellT18 b)
  have s' : (lapIter t Parity.blank (cellT18 b)).val = blankVisitTotal t (cellT18 b) % 4 := s
  unfold relRes18
  split <;> omega

/-! ## Sequences: arithmetic only -/

private theorem some_term (f : Nat → Nat) (n : Nat) (h : slotSum f n = 1) : ∃ d, d < n ∧ f d = 1 := by
  induction n with
  | zero =>
    have e : (0 : Nat) = 1 := h
    exact absurd e (by decide)
  | succ n ih =>
    have e : slotSum f n + f n = 1 := h
    by_cases k : f n = 1
    · exact ⟨n, Nat.lt_succ_self n, k⟩
    · obtain ⟨d, h1, h2⟩ := ih (by omega)
      exact ⟨d, by omega, h2⟩

theorem term_le18 (f : Nat → Nat) (n i : Nat) (hi : i < n) : f i ≤ slotSum f n := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    show f i ≤ slotSum f n + f n
    by_cases e : i = n
    · rw [e]; exact Nat.le_add_left _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem others_zero18 (f : Nat → Nat) (n j : Nat) (h : slotSum f n = 1) (hj : j < n) (h1 : f j = 1) :
    ∀ i, i < n → i ≠ j → f i = 0 := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro i hi ne
    have h' : slotSum f n + f n = 1 := h
    by_cases e : j = n
    · subst e
      have := term_le18 f j i (by omega)
      omega
    · have := term_le18 f n j (by omega)
      by_cases e' : i = n
      · subst e'; omega
      · exact ih (by omega) (by omega) i (by omega) ne

/-- The last two visits to T, for the first of them at 13. -/
private theorem T_end {x n i o x' n' i' o' y z w n15 n17 : Nat}
    (f : x < 4 ∧ n ≤ 1 ∧ ((x < 2 ∧ o = 0 ∧ i = n) ∨ (2 ≤ x ∧ i = 0 ∧ o = n)))
    (f' : x' < 4 ∧ n' ≤ 1 ∧ ((x' < 2 ∧ o' = 0 ∧ i' = n') ∨ (2 ≤ x' ∧ i' = 0 ∧ o' = n')))
    (h : i = 1) (h' : i' = 1) (s : x' = y % 4) (s1 : y = (x + n) % 4) (s2 : z = (x' + n') % 4) (s3 : w = (z + n17) % 4)
    (q17 : n17 = 0) (q : n15 = 0) :
    n' = 1 ∧ x' = 1 ∧ w = 2 ∧ n + n15 = 1 ∧ x = 0 := by
  omega

/-- The last two visits to T, for the first of them at 15. -/
private theorem T_end' {x n i o r m k l x' n' i' o' x14 z w n14 n17 : Nat}
    (f0 : x < 4 ∧ n ≤ 1 ∧ ((x < 2 ∧ o = 0 ∧ i = n) ∨ (2 ≤ x ∧ i = 0 ∧ o = n)))
    (f : r < 4 ∧ m ≤ 1 ∧ ((r < 2 ∧ l = 0 ∧ k = m) ∨ (2 ≤ r ∧ k = 0 ∧ l = m)))
    (f' : x' < 4 ∧ n' ≤ 1 ∧ ((x' < 2 ∧ o' = 0 ∧ i' = n') ∨ (2 ≤ x' ∧ i' = 0 ∧ o' = n')))
    (h : k = 1) (h' : i' = 1) (s0 : x14 = (x + n) % 4) (s1 : r = (x14 + n14) % 4) (s : x' = (r + m) % 4)
    (s2 : z = (x' + n') % 4) (s3 : w = (z + n17) % 4) (q14 : n14 = 0) (q17 : n17 = 0) (q : n = 0) :
    n' = 1 ∧ x' = 1 ∧ w = 2 ∧ n + m = 1 ∧ x = 0 := by
  subst q q14 q17
  have e : r = 0 ∧ m = 1 := by clear f0 s0 s1; omega
  omega

set_option maxHeartbeats 600000 in
/-- **The word of T.** Eight laps are left for seven or eight single visits, the last two from the block b. -/
private theorem T_word {a n i o : Nat → Nat} {d W : Nat} (L : ∀ j, CellLap18 (a j) (n j) 0 (i j) (o j))
    (S : ∀ j, a (j+1) = (a j + n j) % 4) (hd : d = 13 ∨ d = 15) (ends : a 0 < 2 ↔ a 18 < 2)
    (iD : i d = 1) (i16 : i 16 = 1)
    (quiet : ∀ j, j < 18 → (j < 3 ∨ (7 ≤ j ∧ j ≤ 10) ∨ j = 14 ∨ j = 17 ∨ (j = 13 ∧ d = 15) ∨ (j = 15 ∧ d = 13)) → n j = 0)
    (sum : slotSum n 18 = W) (hW : W = 7 ∨ W = 8) (par : n 3 = 1 → a 3 % 2 = 0) :
    ∀ j, j < 18 → i j = (if j = 5 ∨ j = 6 ∨ j = d ∨ j = 16 then 1 else 0) ∧
      o j = (if j = 4 ∨ j = 11 ∨ j = 12 ∨ (j = 3 ∧ W = 8) then 1 else 0) := by
  have F : ∀ j, a j < 4 ∧ n j ≤ 1 ∧ ((a j < 2 ∧ o j = 0 ∧ i j = n j) ∨ (2 ≤ a j ∧ i j = 0 ∧ o j = n j)) := fun j => by
    have l := L j
    unfold CellLap18 at l
    omega
  clear L
  rw [slotSum_expand18] at sum
  have q0 := quiet 0 (by decide) (by omega)
  have q1 := quiet 1 (by decide) (by omega)
  have q2 := quiet 2 (by decide) (by omega)
  have q7 := quiet 7 (by decide) (by omega)
  have q8 := quiet 8 (by decide) (by omega)
  have q9 := quiet 9 (by decide) (by omega)
  have q10 := quiet 10 (by decide) (by omega)
  have q14 := quiet 14 (by decide) (by omega)
  have q17 := quiet 17 (by decide) (by omega)
  have s0 := S 0
  have s1 := S 1
  have s2 := S 2
  have s7 := S 7
  have s8 := S 8
  have s9 := S 9
  have s10 := S 10
  have s14 := S 14
  have s17 := S 17
  have s3 := S 3
  have s4 := S 4
  have s5 := S 5
  have s6 := S 6
  have s11 := S 11
  have s12 := S 12
  have s13 := S 13
  have s15 := S 15
  have s16 := S 16
  simp only [Nat.reduceAdd] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17
  have f16 := F 16
  have f0 := (F 0).1
  -- the last two visits
  have last : n 16 = 1 ∧ a 16 = 1 ∧ a 18 = 2 ∧ n 13 + n 15 = 1 ∧ a 13 = 0 := by
    have f13 := F 13
    have f15 := F 15
    rcases hd with rfl | rfl
    · have q := quiet 15 (by decide) (by omega)
      exact T_end f13 f16 iD i16 (y := a 14) (by rw [s15, q, s14, q14]; omega) s13 s16 s17 q17 q
    · have q := quiet 13 (by decide) (by omega)
      exact T_end' f13 f15 f16 iD i16 s13 s14 s15 s16 s17 q14 q17 q
  have pair : ((d = 13 → i 13 = 1) ∧ (d ≠ 13 → i 13 = 0) ∧ o 13 = 0) ∧ ((d = 15 → i 15 = 1) ∧ (d ≠ 15 → i 15 = 0) ∧ o 15 = 0) := by
    have f13 := F 13
    have f15 := F 15
    clear s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 S F sum ends par
    rcases hd with rfl | rfl
    · have q := quiet 15 (by decide) (by omega)
      omega
    · have q := quiet 13 (by decide) (by omega)
      omega
  obtain ⟨n16, a16, a18, nd, a13⟩ := last
  have b3 := (F 3).2.1
  have b4 := (F 4).2.1
  have b5 := (F 5).2.1
  have b6 := (F 6).2.1
  have b11 := (F 11).2.1
  have b12 := (F 12).2.1
  have a3 : a 3 = a 0 := by
    have g1 := (F 1).1
    have g2 := (F 2).1
    clear s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 f16 S F quiet sum ends par
    omega
  have sum' : n 3 + n 4 + n 5 + n 6 + n 11 + n 12 = W - 2 := by omega
  have a11 : a 11 = a 7 := by
    have g7 := (F 7).1
    clear s0 s1 s2 s3 s4 s5 s6 s11 s12 s13 s14 s15 s16 s17 f16 S F quiet sum ends par
    omega
  have a0 : 2 ≤ a 0 := by clear s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 S F quiet sum; omega
  have tot : (a 3 + (n 3 + n 4 + n 5 + n 6 + n 11 + n 12)) % 4 = 0 := by
    clear s0 s1 s2 s7 s8 s9 s10 s13 s14 s15 s16 s17 f16 S F quiet sum ends par
    omega
  have g12 := (F 12).1
  have g11 := (F 11).1
  have g6 := (F 6).1
  have g5 := (F 5).1
  have g4 := (F 4).1
  clear s0 s1 s2 s7 s8 s9 s10 s13 s14 s15 s16 s17 S sum
  have three : n 3 = (if W = 8 then 1 else 0) ∧ n 4 = 1 ∧ n 5 = 1 ∧ n 6 = 1 ∧ n 11 = 1 ∧ n 12 = 1 := by
    rcases hW with rfl | rfl
    · have : n 3 = 0 := by
        by_cases e : n 3 = 1
        · have := par e; omega
        · omega
      simp only [Nat.reduceEqDiff, ite_false]
      omega
    · simp only [ite_true]
      omega
  obtain ⟨n3, n4, n5, n6, n11, n12⟩ := three
  have res : a 12 = 3 ∧ a 11 = 2 ∧ a 6 = 1 ∧ a 5 = 0 ∧ a 4 = 3 ∧ 2 ≤ a 3 := by
    clear quiet F par sum' tot f16
    have r12 : a 12 = 3 := by omega
    have r11 : a 11 = 2 := by omega
    have r6 : a 6 = 1 := by omega
    omega
  intro j hj
  have fj := F j
  by_cases c : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 15 ∨ j = 16
  · clear F quiet s3 s4 s5 s6 s11 s12 tot sum'
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by omega)]
      rcases hW with rfl | rfl
      · rw [ite_eq_right (by omega)]; simp only [Nat.reduceEqDiff, ite_false] at n3; omega
      · rw [ite_eq_left (by omega)]; simp only [ite_true] at n3; omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · have m := pair.1
      refine ⟨?_, by rw [ite_eq_right (by omega)]; exact m.2.2⟩
      by_cases e : d = 13
      · rw [ite_eq_left (by omega)]; exact m.1 e
      · rw [ite_eq_right (by omega)]; exact m.2.1 e
    · have m := pair.2
      refine ⟨?_, by rw [ite_eq_right (by omega)]; exact m.2.2⟩
      by_cases e : d = 15
      · rw [ite_eq_left (by omega)]; exact m.1 e
      · rw [ite_eq_right (by omega)]; exact m.2.1 e
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
  · have q := quiet j hj (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

/-- **The words of R and T.** -/
private theorem large_word {aR rn rs ri ti aT tn o : Nat → Nat} {W : Nat}
    (LR : ∀ i, CellLap18 (aR i) (rn i) (rs i) (ti i) (ri i)) (LT : ∀ i, CellLap18 (aT i) (tn i) 0 (ti i) (o i))
    (ST : ∀ i, aT (i+1) = (aT i + tn i) % 4) (ends : aT 0 < 2 ↔ aT 18 < 2)
    (some : ¬ ∀ i, i < 18 → aR i < 2 → rn i + rs i = 0)
    (inR : ∀ i, i < 18 → ri i = if i = 15 then 1 else 0) (one : slotSum rn 18 = 1)
    (loop : ∀ i, i < 18 → (i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17) → tn i = 0)
    (x13 : rs 13 = 0 ∧ o 13 = 0) (x15 : rs 15 = 1 → o 15 = 0) (cr : ∀ i, i < 18 → i ≠ 13 → ti i = 1 → rs i = 1)
    (mir : rs 15 = 1 → rs 16 = 1) (sum : slotSum tn 18 = W) (hW : W = 7 ∨ W = 8) (par : tn 3 = 1 → aT 3 % 2 = 0) :
    ∃ d, (d = 13 ∨ d = 15) ∧ aR d < 2 ∧ aR 15 < 2 ∧ ∀ i, i < 18 →
      rn i = (if i = d then 1 else 0) ∧ rs i = (if i = 5 ∨ i = 6 ∨ i = 15 ∨ i = 16 then 1 else 0) ∧
      ti i = (if i = 5 ∨ i = 6 ∨ i = d ∨ i = 16 then 1 else 0) ∧
      o i = (if i = 4 ∨ i = 11 ∨ i = 12 ∨ (i = 3 ∧ W = 8) then 1 else 0) := by
  have i15 : ri 15 = 1 := inR 15 (by decide)
  have off : ∀ i, i < 18 → i ≠ 15 → ri i = 0 := fun i hi ne => (inR i hi).trans (ite_eq_right ne)
  have l15 := LR 15
  have k15 : aR 15 < 2 := Nat.lt_of_not_le fun g => some fun i hi r => by
    have ne : i ≠ 15 := fun e => by rw [e] at r; omega
    have n15 : rn 15 = 1 := by unfold CellLap18 at l15; omega
    have z := others_zero18 rn 18 15 one (by decide) n15 i hi ne
    have l := LR i
    have := off i hi ne
    unfold CellLap18 at l
    omega
  have s15 : rs 15 = 1 := by unfold CellLap18 at l15; omega
  have s16 := mir s15
  obtain ⟨d, d18, nd⟩ := some_term rn 18 one
  have ld := LR d
  have kd : aR d < 2 := Nat.lt_of_not_le fun g => by
    by_cases e : d = 15
    · rw [e] at g; omega
    · have := off d d18 e
      unfold CellLap18 at ld
      omega
  have td : ti d = 1 := by unfold CellLap18 at ld; omega
  have hd : d = 13 ∨ d = 15 := by
    by_cases e : d = 13
    · exact Or.inl e
    · refine Or.inr (Classical.byContradiction fun e' => ?_)
      have := cr d d18 e td
      have := off d d18 e'
      unfold CellLap18 at ld
      omega
  have rest := others_zero18 rn 18 d one d18 nd
  have t16 : ti 16 = 1 := by
    have l := LR 16
    have := off 16 (by decide) (by decide)
    unfold CellLap18 at l
    omega
  have o15 := x15 s15
  have word := T_word LT ST hd ends td t16 (fun j hj c => by
    by_cases c' : j < 3 ∨ (7 ≤ j ∧ j ≤ 10) ∨ j = 14 ∨ j = 17
    · exact loop j hj c'
    · have nj := rest j hj (by omega)
      have l := LR j
      have l' := LT j
      rcases (show (j = 13 ∧ d = 15) ∨ (j = 15 ∧ d = 13) by omega) with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · have := x13.1
        have := x13.2
        unfold CellLap18 at l l'
        omega
      · unfold CellLap18 at l l'
        omega) sum hW par
  refine ⟨d, hd, kd, k15, fun i hi => ⟨?_, ?_, word i hi⟩⟩
  · split
    · next e => rw [e]; exact nd
    · next e => exact rest i hi e
  · by_cases e13 : i = 13
    · subst e13; exact x13.1
    by_cases e15 : i = 15
    · subst e15; exact s15
    have w := (word i hi).1
    have := rest i hi (by omega)
    have := off i hi e15
    have l := LR i
    have e : rs i = ti i := by unfold CellLap18 at l; omega
    rw [e, w]
    by_cases c : i = 5 ∨ i = 6 ∨ i = 16
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## The premises by indices -/

/-- At the laps without an active crossing other than the offset 0 there is a reflected loop. -/
theorem loop_at18 {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) (hcut : lap18 u p 5 = u) {slots : List Nat}
    (hl : F1LinksAt u p b 0 slots) (i : Nat) (hi : i < 18) (h13 : i ≠ 13) :
    (ActiveLap (u+i) ∧ ¬ (i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17)) ∨ WestLoopAt (u+i) ∨ EastLoopAt (u+i) := by
  have hk : (i+5) % 18 < 18 := Nat.mod_lt _ (by decide)
  have e : lap18 u p ((i+5) % 18) = u + i := by
    rw [(cut_at18 hc hcut _).2, show ((i+5) % 18 + 13) % 18 = i by omega]
  obtain ⟨-, -, -, -, -, -, act, loops, -⟩ := hl.2 _ hk
  have tab : slots = [2,3,8,9,16,17] := by
    rcases hl.1 with ⟨-, g⟩ | ⟨g, -⟩
    · exact g
    · exact absurd g (by decide)
  rw [tab, e] at act
  rw [e] at loops
  simp only [List.mem_cons, List.not_mem_nil, or_false] at act
  by_cases a : ActiveLap (u+i)
  · have := act.mp a
    exact Or.inl ⟨a, by omega⟩
  · have := loops (by omega) a
    cases b
    · exact Or.inr this
    · exact Or.inr this.symm

/-- **The crossings for large T.** -/
theorem f1_large_crossings (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (ht : 7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩) :
    ∃ D, F1LargeRT18 u v p b D := by
  obtain ⟨inR, -⟩ := f1_outer_links u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  obtain ⟨-, -, wN, -, split⟩ := f1_outer_split u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  obtain ⟨-, top, -, -, five⟩ := split.resolve_left fun g => absurd (Nat.le_trans ht g.1) (by decide)
  have top' : edgeWeight u v ⟨cellT18 b,Side.north⟩ ≤ 8 := top
  have hW : edgeWeight u v ⟨cellT18 b,Side.north⟩ = 7 ∨ edgeWeight u v ⟨cellT18 b,Side.north⟩ = 8 := by omega
  have step := fun t => outer_row_step t b
  have x13 : OnGamma (lapIter (u+13) Parity.blank) ⟨pairCell b,Side.south⟩ := by
    have k := ((hl.2 0 (by decide)).2.2.2.2.2.1.mpr rfl).1
    rwa [(cut_at18 hc hcut 0).2] at k
  have word := large_word (W := edgeWeight u v ⟨cellT18 b,Side.north⟩)
    (fun i => lap_R18 b (u+i)) (fun i => lap_T18 b (u+i))
    (fun i => by
      have s := relRes18_step b (cellT18 b) (u+i)
      rwa [south_silent18] at s)
    (by
      show relRes18 b (cellT18 b) u < 2 ↔ relRes18 b (cellT18 b) (u+18) < 2
      rw [← relRes18_same, ← relRes18_same, ← h18, h.2.1 (cellT18 b)])
    (fun quiet => by
      have t := total_le_one h18 h b (cellR18 b) quiet
      omega)
    (fun i hi => by
      rw [ind_side18 hc hcut inR i hi]
      by_cases e : i = 15
      · subst e; rfl
      · rw [ite_eq_right e, ite_eq_right]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega)
    ((edgeWeight_window18 h18 _).symm.trans wN)
    (fun i hi c => by
      rcases loop_at18 hc hcut hl i hi (by omega) with g | g
      · exact absurd c g.2
      · exact ind_unused18 (loop_far_silent g b _).2)
    ⟨ind_unused18 fun g => (step _).2.2.1 g x13, ind_unused18 fun g => ((step _).2.1 g).2 x13⟩
    (fun s => ind_unused18 fun g => ((step _).2.1 g).1 (used_ind18 s))
    (fun i hi ne s => ind_used18 (by
      rcases loop_at18 hc hcut hl i hi ne with g | g
      · exact ((step _).1 (used_ind18 s)).resolve_right fun x => (step _).2.2.2 x g.1
      · exact absurd (used_ind18 s) (loop_far_silent g b _).2))
    (fun s => ind_used18 (by
      have s' := used_ind18 s
      cases b
      · exact (mirror_pairing (u+15) (by omega) (-3)).mp s'
      · exact (mirror_pairing (u+15) (by omega) 3).mp s'))
    (edgeWeight_window18 h18 _).symm hW
    (fun s => by
      have := north_res_parity b (u+3) s
      omega)
  obtain ⟨d, hd', kd, k15, w⟩ := word
  have mN : ∀ t, relRes18 b (cellR18 b) t < 2 →
      (tiling (lapIter t Parity.blank) (cellR18 b)).mate Side.north = pairSide b :=
    fun t r => tiling_mate18 ((relRes18_same b _ _).mpr r) (by cases b <;> decide)
  have mI : (tiling (lapIter (lap18 u p 2) Parity.blank) (cellR18 b)).mate (pairSide b).opposite = Side.south := by
    rw [(cut_at18 hc hcut 2).2]
    exact tiling_mate18 ((relRes18_same b _ _).mpr k15) (by cases b <;> decide)
  have out : (edgeWeight u v ⟨cellT18 b,Side.north⟩ = 7 ∧ F1Side18 u p (cellT18 b) (pairSide b) [9,16,17]) ∨
      (edgeWeight u v ⟨cellT18 b,Side.north⟩ = 8 ∧ F1Side18 u p (cellT18 b) (pairSide b) [8,9,16,17]) := by
    rcases hW with e | e
    · rw [e] at w
      exact Or.inl ⟨e, side_of_ind18 hc hcut _ (fun i hi => (w i hi).2.2.2) (by decide)⟩
    · rw [e] at w
      exact Or.inr ⟨e, side_of_ind18 hc hcut _ (fun i hi => (w i hi).2.2.2) (by decide)⟩
  have south : F1Side18 u p (cellR18 b) Side.south [10,11,2,3] :=
    side_of_ind18 hc hcut _ (fun i hi => (w i hi).2.1) (by decide)
  rcases hd' with rfl | rfl
  · exact ⟨0, Or.inl rfl, south, side_of_ind18 hc hcut _ (fun i hi => (w i hi).1) (by decide),
      side_of_ind18 hc hcut _ (fun i hi => (w i hi).2.2.1) (by decide), out,
      by rw [(cut_at18 hc hcut 0).2]; exact mN _ kd, mI⟩
  · exact ⟨2, Or.inr rfl, south, side_of_ind18 hc hcut _ (fun i hi => (w i hi).1) (by decide),
      side_of_ind18 hc hcut _ (fun i hi => (w i hi).2.2.1) (by decide), out,
      by rw [(cut_at18 hc hcut 2).2]; exact mN _ kd, mI⟩

end TurmiteLean.Highways.PlateauEighteenLap
