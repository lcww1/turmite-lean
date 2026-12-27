import TurmiteLean.Highways.PlateauEighteenLap.F1LargeCrossings

/-!
# The four double visits to Q when the north weight of T is at least 7

**General helpers.** `no_quick_repeat` holds for every side and lap of the actual blank history. If R, T, S and Q all have block b,
`large_square18` excludes use of the R–S link on that lap. `lap_S18` and `lap_Q18` describe one arbitrary lap. The lemmas on sequences are
arithmetic: they assume the listed relations on functions of the index and mention no stage.

**Conditional scope of the F1 results.** The premises are those of `f1_large_crossings`: odd returns `u` and `v` = u + 18 of the
actual blank history with equal return data, `ZeroOut18`, w = 4, q = 4, the exceptional offset E = 0, no visit to V at E, some
double visit to J in [u, v), u at the offset 5, and the extra assumption that T has north weight at least 7. In
`f1_Q_four_doubles` the offset D with `F1LargeRT18` is a further premise, which `f1_large_outer_schedule` supplies from
`f1_large_crossings`. The other premises are not derived here. The conclusions are necessary conditions on such a hypothetical
pair, for both physical orientations b. It is not shown that such a pair occurs, or that none does. No schedule of B and no
separation is excluded. No stage is evaluated.

**Notation.** As in `F1OuterSplit` and `F1LargeCrossings`. The index i is the lap u + i, so the offsets 8, 9, 10, 11, 16, 17, 0, 2,
3 are the indices 3, 4, 5, 6, 11, 12, 13, 15, 16.

**Argument.** S pairs south with its outward side at D and its inward side with north at 2. Otherwise all visits to S would be from
the other block, S would have one visit, and Q would have three consecutive single visits from the other block at 9, 10, 11. At D
the block b at Q would close a square on a used side, so Q has a double visit from the other block there. The other uses of the
link S-Q come from single visits to S from the other block, at most two before D. The residues at Q then follow backwards from D.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

/-- The uses of S and Q by offsets, the visit counts of Q, and the block of Q at its visits. -/
def F1LargeSQ18 (u v p : Nat) (b : Rotor) (D : Nat) : Prop :=
  let m := pairSide b
  let s := cellS18 b
  let q := cellQ18 b
  let h := edgeWeight u v ⟨cellT18 b,Side.north⟩
  F1Side18 u p s Side.south [D] ∧
  F1Side18 u p s m.opposite [2] ∧
  F1Side18 u p s m [10,17,D,3] ∧
  F1Side18 u p s Side.north [10,17,2,3] ∧
  F1Side18 u p q Side.north [10,17,D,3] ∧
  F1Side18 u p q m.opposite [10,17,D,3] ∧
  (∀ k, k < 18 →
    let σ := lapIter (lap18 u p k) Parity.blank
    (visitCount σ q = 2 ↔ k ∈ [10,17,D,3]) ∧
    (visitCount σ q = 1 ↔ (k = 8 ∧ h = 8) ∨ k ∈ [9,11,16]) ∧
    (0 < visitCount σ q → (rotorOf (σ q) = b ↔ k ∈ [10,17,3])))

/-! ## One lap at S and at Q -/

theorem lap_S18 (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (cellS18 b) t) (ind t 0 ⟨cellS18 b,Side.north⟩) (ind t 0 ⟨cellR18 b,Side.north⟩)
      (ind t 0 ⟨cellS18 b,(pairSide b).opposite⟩) (ind t 0 ⟨cellQ18 b,(pairSide b).opposite⟩) := by
  have k := cell_lap18 t (cellS18 b) b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e : cross ⟨cellS18 b,pairSide b⟩ = ⟨cellQ18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  have e' : ind t 0 ⟨cellS18 b,Side.south⟩ = ind t 0 ⟨cellR18 b,Side.north⟩ := ind_cross t 0 ⟨cellR18 b,Side.north⟩
  rw [← e, ind_cross, ← e']
  exact k

theorem lap_Q18 (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (cellQ18 b) t) (ind t 0 ⟨cellQ18 b,Side.north⟩) (ind t 0 ⟨cellT18 b,Side.north⟩)
      (ind t 0 ⟨cellQ18 b,pairSide b⟩) (ind t 0 ⟨cellQ18 b,(pairSide b).opposite⟩) := by
  have k := cell_lap18 t (cellQ18 b) b (pairSide b) (pairSide b).opposite
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e' : ind t 0 ⟨cellQ18 b,Side.south⟩ = ind t 0 ⟨cellT18 b,Side.north⟩ := ind_cross t 0 ⟨cellT18 b,Side.north⟩
  rw [← e']
  exact k

/-- A side used at t and not at t + 1 is not used at t + 2. -/
theorem no_quick_repeat (t : Nat) (q : LatticeHalfEdge) (h : ind t 0 q = 1) (h1 : ind (t+1) 0 q = 0) : ind (t+2) 0 q = 0 := by
  have l := ind_le_one (t+2) 0 q
  refine Classical.byContradiction fun g => ?_
  have c := countAt_mod_two_on_gamma t q (used_ind18 h)
  have c' := countAt_mod_two_on_gamma (t+2) q (used_ind18 (by omega))
  have s := countAt_step t q
  have s' : countAt (t+2) q = countAt (t+1) q + ind (t+1) 0 q := countAt_step (t+1) q
  omega

/-- **The square.** If R, T, S and Q are in the block b, the link R-S is not used. -/
theorem large_square18 (b : Rotor) (t : Nat) (hR : relRes18 b (cellR18 b) t < 2) (hT : relRes18 b (cellT18 b) t < 2)
    (hS : relRes18 b (cellS18 b) t < 2) (hQ : relRes18 b (cellQ18 b) t < 2) : ind t 0 ⟨cellR18 b,Side.north⟩ = 0 := by
  have r := (relRes18_same b _ _).mpr hR
  have x := (relRes18_same b _ _).mpr hT
  have s := (relRes18_same b _ _).mpr hS
  have q := (relRes18_same b _ _).mpr hQ
  refine ind_unused18 ?_
  cases b
  · exact square_above_exclusion _ (-4) 0 (by decide)
      ⟨tiling_mate18 x (by decide), tiling_mate18 r (by decide), tiling_mate18 s (by decide), tiling_mate18 q (by decide)⟩
      _ (by decide)
  · exact square_above_exclusion _ 3 0 (by decide)
      ⟨tiling_mate18 r (by decide), tiling_mate18 x (by decide), tiling_mate18 q (by decide), tiling_mate18 s (by decide)⟩
      _ (by decide)

/-! ## Sequences: arithmetic only -/

/-- The transitions of Q on a lap with a south use. -/
private theorem Q_south {a n s o i a' : Nat} (h : CellLap18 a n s o i) (st : a' = (a + (n + s)) % 4)
    (ev : n + s = 2 → a % 2 = 0) (h1 : s = 1) :
    (i = 0 ∧ n = 0 ∧ ((a = 2 ∧ a' = 3) ∨ (a = 3 ∧ a' = 0))) ∨
    (i = 1 ∧ n = 0 ∧ ((a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 2))) ∨
    (i = 1 ∧ n = 1 ∧ ((a = 0 ∧ a' = 2) ∨ (a = 2 ∧ a' = 0))) := by
  unfold CellLap18 at h; omega

/-- A lap at S without a south and an inward use. -/
private theorem S_other {a n s i o a' : Nat} (h : CellLap18 a n s i o) (st : a' = (a + (n + s)) % 4)
    (h1 : s = 0) (h2 : i = 0) : o = n ∧ a < 4 ∧ n ≤ 1 ∧ a' = (a + n) % 4 ∧ (a < 2 → n = 0) := by
  unfold CellLap18 at h; omega

/-- A silent lap. -/
private theorem no_visit {a n s a' : Nat} (l : a < 4) (st : a' = (a + (n + s)) % 4) (h1 : n = 0) (h2 : s = 0) : a' = a := by
  omega

section words
variable {aS sN sS sI j aQ qN qS qO : Nat → Nat} {d W : Nat}

/-- **S at D and at 2.** Both visits are from the block b. -/
private theorem S_word (LS : ∀ i, CellLap18 (aS i) (sN i) (sS i) (sI i) (j i))
    (LQ : ∀ i, CellLap18 (aQ i) (qN i) (qS i) (qO i) (j i)) (SQ : ∀ i, aQ (i+1) = (aQ i + (qN i + qS i)) % 4)
    (evQ : ∀ i, qN i + qS i = 2 → aQ i % 2 = 0) (hd : d = 13 ∨ d = 15)
    (south : ∀ i, i < 18 → sS i = if i = d then 1 else 0) (inw : ∀ i, i < 18 → sI i = if i = 15 then 1 else 0)
    (one : (∀ i, i < 18 → aS i < 2 → sN i + sS i = 0) → slotSum (fun i => sN i + sS i) 18 ≤ 1)
    (q4 : qS 4 = 1) (q5 : qS 5 = 1) (q6 : qS 6 = 1) (alt : j 13 = 1 → j 15 = 0) :
    aS d < 2 ∧ j d = 1 ∧ sN 15 = 1 ∧ sN 13 = 0 ∧ j (28-d) = 0 := by
  have l13 := LS 13
  have l15 := LS 15
  have i13 : sI 13 = 0 := inw 13 (by decide)
  have i15 : sI 15 = 1 := inw 15 (by decide)
  rcases hd with rfl | rfl
  · have s13 : sS 13 = 1 := south 13 (by decide)
    have s15 : sS 15 = 0 := south 15 (by decide)
    unfold CellLap18 at l13 l15
    simp only [Nat.reduceSub]
    omega
  · have s13 : sS 13 = 0 := south 13 (by decide)
    have s15 : sS 15 = 1 := south 15 (by decide)
    have k : aS 15 < 2 := Nat.lt_of_not_le fun g => by
      have off : ∀ i, i < 18 → i ≠ 15 → sS i = 0 ∧ sI i = 0 := fun i hi ne =>
        ⟨(south i hi).trans (ite_eq_right ne), (inw i hi).trans (ite_eq_right ne)⟩
      have le := one fun i hi r => by
        have ne : i ≠ 15 := fun e => by rw [e] at r; omega
        have l := LS i
        have := off i hi ne
        unfold CellLap18 at l
        omega
      have ge := term_le18 (fun i => sN i + sS i) 18 15 (by decide)
      have n15 : sN 15 = 0 := by
        have ge' : sN 15 + sS 15 ≤ _ := ge
        omega
      have z := others_zero18 (fun i => sN i + sS i) 18 15 (by
        have ge' : sN 15 + sS 15 ≤ _ := ge
        omega) (by decide) (by show sN 15 + sS 15 = 1; omega)
      have jz : ∀ i, i < 18 → i ≠ 15 → j i = 0 := fun i hi ne => by
        have z' : sN i + sS i = 0 := z i hi ne
        have l := LS i
        unfold CellLap18 at l
        omega
      have t4 := Q_south (LQ 4) (SQ 4) (evQ 4) q4
      have t5 := Q_south (LQ 5) (SQ 5) (evQ 5) q5
      have t6 := Q_south (LQ 6) (SQ 6) (evQ 6) q6
      have := jz 4 (by decide) (by decide)
      have := jz 5 (by decide) (by decide)
      have := jz 6 (by decide) (by decide)
      simp only [Nat.reduceAdd] at t4 t5 t6
      omega
    have j13 : j 13 = 0 := by
      have j15 : j 15 = 1 := by unfold CellLap18 at l15; omega
      have := l13.2.1
      by_cases e : j 13 = 1
      · have := alt e; omega
      · unfold CellLap18 at l13; omega
    unfold CellLap18 at l13 l15
    simp only [Nat.reduceSub]
    omega

/-- **The words of S and Q.** -/
private theorem SQ_word (LS : ∀ i, CellLap18 (aS i) (sN i) (sS i) (sI i) (j i))
    (SS : ∀ i, aS (i+1) = (aS i + (sN i + sS i)) % 4)
    (LQ : ∀ i, CellLap18 (aQ i) (qN i) (qS i) (qO i) (j i)) (SQ : ∀ i, aQ (i+1) = (aQ i + (qN i + qS i)) % 4)
    (evQ : ∀ i, qN i + qS i = 2 → aQ i % 2 = 0) (ends : aQ 0 < 2 ↔ aQ 18 < 2) (hd : d = 13 ∨ d = 15)
    (south : ∀ i, i < 18 → sS i = if i = d then 1 else 0) (inw : ∀ i, i < 18 → sI i = if i = 15 then 1 else 0)
    (one : (∀ i, i < 18 → aS i < 2 → sN i + sS i = 0) → slotSum (fun i => sN i + sS i) 18 ≤ 1)
    (qs : ∀ i, i < 18 → qS i =
      if (i = 3 ∧ W = 8) ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 11 ∨ i = 12 ∨ i = d ∨ i = 16 then 1 else 0)
    (loop : ∀ i, i < 18 → (i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17) → sN i = 0 ∧ qN i = 0)
    (alt : j 13 = 1 → j 15 = 0) (altO : qO 13 = 1 → qO 15 = 0) (sq : aS d < 2 → 2 ≤ aQ d) :
    ∀ i, i < 18 → sN i = (if i = 5 ∨ i = 12 ∨ i = 15 ∨ i = 16 then 1 else 0) ∧
      j i = (if i = 5 ∨ i = 12 ∨ i = d ∨ i = 16 then 1 else 0) ∧
      qN i = (if i = 5 ∨ i = 12 ∨ i = d ∨ i = 16 then 1 else 0) ∧
      (0 < qN i + qS i → (aQ i < 2 ↔ i = 5 ∨ i = 12 ∨ i = 16)) := by
  have on : ∀ i, i < 18 → ((i = 3 ∧ W = 8) ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 11 ∨ i = 12 ∨ i = d ∨ i = 16) → qS i = 1 :=
    fun i hi c => (qs i hi).trans (ite_eq_left c)
  have off : ∀ i, i < 18 → ¬ ((i = 3 ∧ W = 8) ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 11 ∨ i = 12 ∨ i = d ∨ i = 16) → qS i = 0 :=
    fun i hi c => (qs i hi).trans (ite_eq_right c)
  obtain ⟨kS, jd, n15, n13, je⟩ := S_word LS LQ SQ evQ hd south inw one (on 4 (by decide) (by omega))
    (on 5 (by decide) (by omega)) (on 6 (by decide) (by omega)) alt
  have k' := sq kS
  -- S away from D and 2
  have FS : ∀ i, i < 18 → i ≠ 13 → i ≠ 15 →
      j i = sN i ∧ aS i < 4 ∧ sN i ≤ 1 ∧ aS (i+1) = (aS i + sN i) % 4 ∧ (aS i < 2 → sN i = 0) := fun i hi h1 h2 =>
    S_other (LS i) (SS i) ((south i hi).trans (ite_eq_right (by omega))) ((inw i hi).trans (ite_eq_right h2))
  have two : j 3 + j 4 + j 5 + j 6 + j 11 + j 12 ≤ 2 := by
    have f3 := FS 3 (by decide) (by decide) (by decide)
    have f4 := FS 4 (by decide) (by decide) (by decide)
    have f5 := FS 5 (by decide) (by decide) (by decide)
    have f6 := FS 6 (by decide) (by decide) (by decide)
    have f7 := FS 7 (by decide) (by decide) (by decide)
    have f8 := FS 8 (by decide) (by decide) (by decide)
    have f9 := FS 9 (by decide) (by decide) (by decide)
    have f10 := FS 10 (by decide) (by decide) (by decide)
    have f11 := FS 11 (by decide) (by decide) (by decide)
    have f12 := FS 12 (by decide) (by decide) (by decide)
    have z7 := (loop 7 (by decide) (by omega)).1
    have z8 := (loop 8 (by decide) (by omega)).1
    have z9 := (loop 9 (by decide) (by omega)).1
    have z10 := (loop 10 (by decide) (by omega)).1
    simp only [Nat.reduceAdd] at f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
    have gap : aS 11 = aS 7 := by clear f3 f4 f5 f6 f11 f12; omega
    clear f7 f8 f9 f10
    omega
  -- silent laps of Q
  have hush : ∀ i, i < 18 → (i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17) → aQ (i+1) = aQ i := fun i hi c =>
    no_visit (LQ i).1 (SQ i) (loop i hi c).2 (off i hi (by omega))
  have h0 : aQ 1 = aQ 0 := hush 0 (by decide) (by omega)
  have h1 : aQ 2 = aQ 1 := hush 1 (by decide) (by omega)
  have h2 : aQ 3 = aQ 2 := hush 2 (by decide) (by omega)
  have h7 : aQ 8 = aQ 7 := hush 7 (by decide) (by omega)
  have h8 : aQ 9 = aQ 8 := hush 8 (by decide) (by omega)
  have h9 : aQ 10 = aQ 9 := hush 9 (by decide) (by omega)
  have h10 : aQ 11 = aQ 10 := hush 10 (by decide) (by omega)
  have h14 : aQ 15 = aQ 14 := hush 14 (by decide) (by omega)
  have h17 : aQ 18 = aQ 17 := hush 17 (by decide) (by omega)
  have early : aQ 3 = aQ 0 := by omega
  have gap : aQ 11 = aQ 7 := by omega
  -- Q at D, and at the other one of the offsets 0 and 2
  have qd := on d (by omega) (by omega)
  have dbl : qN d = 1 ∧ aQ d = 2 ∧ qO d = 1 := by
    have l := LQ d
    have e := evQ d
    unfold CellLap18 at l
    omega
  have around : aQ 13 = 2 ∧ aQ 16 = 0 ∧ qN (28-d) = 0 ∧ qS (28-d) = 0 := by
    have s13 := SQ 13
    have s15 := SQ 15
    have l13 := LQ 13
    have l15 := LQ 15
    rcases hd with rfl | rfl
    · have q15 := off 15 (by decide) (by omega)
      have o15 := altO dbl.2.2
      simp only [Nat.reduceSub] at je ⊢
      unfold CellLap18 at l15
      simp only [Nat.reduceAdd] at s13 s15
      omega
    · have q13 := off 13 (by decide) (by omega)
      have o13 : qO 13 = 0 := by
        by_cases e : qO 13 = 1
        · have := altO e; omega
        · unfold CellLap18 at l13; omega
      simp only [Nat.reduceSub] at je ⊢
      unfold CellLap18 at l13
      simp only [Nat.reduceAdd] at s13 s15
      omega
  obtain ⟨a13, a16, ne, se⟩ := around
  -- backwards from D
  have t4 := Q_south (LQ 4) (SQ 4) (evQ 4) (on 4 (by decide) (by omega))
  have t5 := Q_south (LQ 5) (SQ 5) (evQ 5) (on 5 (by decide) (by omega))
  have t6 := Q_south (LQ 6) (SQ 6) (evQ 6) (on 6 (by decide) (by omega))
  have t11 := Q_south (LQ 11) (SQ 11) (evQ 11) (on 11 (by decide) (by omega))
  have t12 := Q_south (LQ 12) (SQ 12) (evQ 12) (on 12 (by decide) (by omega))
  have t16 := Q_south (LQ 16) (SQ 16) (evQ 16) (on 16 (by decide) (by omega))
  simp only [Nat.reduceAdd] at t4 t5 t6 t11 t12 t16
  have j12 : j 12 = 1 := by clear t4 t5 t6 t11 t16; omega
  have mid : j 4 + j 5 + j 6 = 1 ∧ j 11 = 0 ∧ j 3 = 0 := by
    have some : 1 ≤ j 4 + j 5 + j 6 := by clear t11 t12 t16; omega
    omega
  have r12 : aQ 12 = 0 ∧ qN 12 = 1 ∧ aQ 11 = 3 ∧ qN 11 = 0 := by clear t4 t5 t6 t16; omega
  have r6 : j 6 = 0 ∧ aQ 6 = 2 ∧ qN 6 = 0 := by clear t4 t5 t11 t12 t16; omega
  have r5 : j 5 = 1 ∧ j 4 = 0 := by clear t4 t6 t11 t12 t16; omega
  have r4 : aQ 5 = 0 ∧ qN 5 = 1 ∧ aQ 4 = 3 ∧ qN 4 = 0 := by clear t6 t11 t12 t16; omega
  have r3 : 2 ≤ aQ 3 ∧ qN 3 = 0 := by
    have l := LQ 3
    have s := SQ 3
    have e := evQ 3
    simp only [Nat.reduceAdd] at s
    unfold CellLap18 at l
    clear t4 t5 t6 t11 t12 t16
    omega
  have r16 : j 16 = 1 ∧ qN 16 = 1 := by clear t4 t5 t6 t11 t12; omega
  have n : ∀ i, i < 18 → i ≠ 13 → i ≠ 15 → sN i = j i := fun i hi x y => (FS i hi x y).1.symm
  clear t4 t5 t6 t11 t12 t16 SS LS LQ SQ evQ alt altO sq one FS
  intro i hi
  by_cases c : i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17
  · have z := loop i hi c
    have q := off i hi (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have := n i hi (by omega) (by omega)
    omega
  · have m := n i hi
    rcases (show i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 11 ∨ i = 12 ∨ i = 16 ∨ i = d ∨ i = 28-d by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | e | e
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; omega
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; omega
    · rw [← e] at jd dbl
      rw [ite_eq_left (c := i = 5 ∨ i = 12 ∨ i = d ∨ i = 16) (by omega)]
      rcases hd with rfl | rfl
      · subst e; rw [ite_eq_right (by omega)]; omega
      · subst e; rw [ite_eq_left (by omega)]; omega
    · rw [← e] at je ne se
      rw [ite_eq_right (c := i = 5 ∨ i = 12 ∨ i = d ∨ i = 16) (by omega)]
      rcases hd with rfl | rfl
      · simp only [Nat.reduceSub] at e
        subst e; rw [ite_eq_left (by omega)]; omega
      · simp only [Nat.reduceSub] at e
        subst e; rw [ite_eq_right (by omega)]; omega

end words

/-! ## The schedule of Q -/

/-- **Four double visits to Q.** -/
theorem f1_Q_four_doubles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (ht : 7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩)
    (D : Nat) (hD : F1LargeRT18 u v p b D) :
    F1LargeSQ18 u v p b D := by
  have _ := ht
  obtain ⟨-, inS, -⟩ := f1_outer_links u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  obtain ⟨hD', -, nR, inT, outT, mR, -⟩ := hD
  obtain ⟨d, hd', eD⟩ : ∃ d, (d = 13 ∨ d = 15) ∧ (D = 0 ∧ d = 13 ∨ D = 2 ∧ d = 15) := by
    rcases hD' with rfl | rfl
    · exact ⟨13, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨15, Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hW : edgeWeight u v ⟨cellT18 b,Side.north⟩ = 7 ∨ edgeWeight u v ⟨cellT18 b,Side.north⟩ = 8 :=
    outT.imp And.left And.left
  have lapD : lap18 u p D = u + d := by
    rw [(cut_at18 hc hcut D).2]
    omega
  have north : ∀ i, i < 18 → ind (u+i) 0 ⟨cellR18 b,Side.north⟩ = if i = d then 1 else 0 := fun i hi => by
    rw [ind_side18 hc hcut nR i hi]
    rcases eD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert i <;> decide
  have inw : ∀ i, i < 18 → ind (u+i) 0 ⟨cellS18 b,(pairSide b).opposite⟩ = if i = 15 then 1 else 0 := fun i hi => by
    rw [ind_side18 hc hcut inS i hi]
    revert i
    decide
  have tT : ∀ i, ind (u+i) 0 ⟨cellT18 b,Side.north⟩ =
      ind (u+i) 0 ⟨cellT18 b,(pairSide b).opposite⟩ + ind (u+i) 0 ⟨cellT18 b,pairSide b⟩ := fun i => by
    have l := lap_T18 b (u+i)
    unfold CellLap18 at l
    omega
  have qs : ∀ i, i < 18 → ind (u+i) 0 ⟨cellT18 b,Side.north⟩ =
      if (i = 3 ∧ edgeWeight u v ⟨cellT18 b,Side.north⟩ = 8) ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 11 ∨ i = 12 ∨ i = d ∨ i = 16
        then 1 else 0 := fun i hi => by
    rw [tT i, ind_side18 hc hcut inT i hi]
    rcases outT with ⟨e, o⟩ | ⟨e, o⟩ <;> rw [e, ind_side18 hc hcut o i hi] <;>
      rcases eD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert i <;> decide
  have two : ∀ b r : Rotor, r = b ∨ r = otherBlock b := by
    intro b r
    cases b <;> cases r <;> decide
  have kR : relRes18 b (cellR18 b) (u+d) < 2 := (relRes18_same b _ _).mp ((two b _).resolve_right fun e => by
    rw [lapD, tiling_mate18 e (s' := (pairSide b).opposite) (by cases b <;> decide)] at mR
    cases b <;> exact absurd mR (by decide))
  have kT : relRes18 b (cellT18 b) (u+d) < 2 := by
    have l := lap_T18 b (u+d)
    have i : ind (u+d) 0 ⟨cellT18 b,(pairSide b).opposite⟩ = 1 := by
      rw [ind_side18 hc hcut inT d (by omega)]
      rcases eD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    unfold CellLap18 at l
    omega
  have high : ∀ i, i < 18 → (i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17) →
      ∀ x : Cell, 1 ≤ x.2 → ∀ s, ind (u+i) 0 ⟨x,s⟩ = 0 := fun i hi c x hx s => by
    rcases loop_at18 hc hcut hl i hi (by omega) with g | g
    · exact absurd c g.2
    · exact ind_unused18 ((visitCount_zero_iff _ _).mp (reflected_loop_above_zero (u+i) g x hx) s)
  have hS : 1 ≤ (cellS18 b).2 := by cases b <;> decide
  have hQ : 1 ≤ (cellQ18 b).2 := by cases b <;> decide
  have w := SQ_word (W := edgeWeight u v ⟨cellT18 b,Side.north⟩) (d := d)
    (fun i => lap_S18 b (u+i))
    (fun i => by
      have s := relRes18_step b (cellS18 b) (u+i)
      rwa [show ind (u+i) 0 ⟨cellS18 b,Side.south⟩ = ind (u+i) 0 ⟨cellR18 b,Side.north⟩ from
        ind_cross (u+i) 0 ⟨cellR18 b,Side.north⟩] at s)
    (fun i => lap_Q18 b (u+i))
    (fun i => by
      have s := relRes18_step b (cellQ18 b) (u+i)
      rwa [show ind (u+i) 0 ⟨cellQ18 b,Side.south⟩ = ind (u+i) 0 ⟨cellT18 b,Side.north⟩ from
        ind_cross (u+i) 0 ⟨cellT18 b,Side.north⟩] at s)
    (fun i e => relRes18_double b (cellQ18 b) (u+i) (by
      rwa [show ind (u+i) 0 ⟨cellQ18 b,Side.south⟩ = ind (u+i) 0 ⟨cellT18 b,Side.north⟩ from
        ind_cross (u+i) 0 ⟨cellT18 b,Side.north⟩]))
    (by
      show relRes18 b (cellQ18 b) u < 2 ↔ relRes18 b (cellQ18 b) (u+18) < 2
      rw [← relRes18_same, ← relRes18_same, ← h18, h.2.1 (cellQ18 b)])
    hd' north inw
    (fun quiet => by
      have e : ∀ i, ind (u+i) 0 ⟨cellS18 b,Side.south⟩ = ind (u+i) 0 ⟨cellR18 b,Side.north⟩ := fun i =>
        ind_cross (u+i) 0 ⟨cellR18 b,Side.north⟩
      have t := total_le_one h18 h b (cellS18 b) fun i hi r => by rw [e i]; exact quiet i hi r
      rw [← (weights_balance18 h18 (cellS18 b) b).1, edgeWeight_window18 h18, edgeWeight_window18 h18, ← slotSum_add] at t
      simp only [e] at t
      exact t)
    qs (fun i hi c => ⟨high i hi c _ hS _, high i hi c _ hQ _⟩)
    (fun g => no_quick_repeat (u+13) _ g (high 14 (by decide) (by omega) _ hQ _))
    (fun g => no_quick_repeat (u+13) _ g (high 14 (by decide) (by omega) _ hQ _))
    (fun g => Nat.le_of_not_lt fun g' => by
      have z := large_square18 b (u+d) kR kT g g'
      rw [north d (by omega), ite_eq_left rfl] at z
      exact absurd z (by decide))
  have cS : F1Side18 u p (cellS18 b) Side.south [D] := fun k hk =>
    (onGamma_cross _ ⟨cellR18 b,Side.north⟩).trans (nR k hk)
  have cQ : ∀ i, ind (u+i) 0 ⟨cellS18 b,pairSide b⟩ = ind (u+i) 0 ⟨cellQ18 b,(pairSide b).opposite⟩ := fun i => by
    have e : cross ⟨cellS18 b,pairSide b⟩ = ⟨cellQ18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
    rw [← e, ind_cross]
  have count : ∀ k, visitCount (lapIter (lap18 u p k) Parity.blank) (cellQ18 b) =
      ind (u + (k+13) % 18) 0 ⟨cellQ18 b,Side.north⟩ + ind (u + (k+13) % 18) 0 ⟨cellT18 b,Side.north⟩ := fun k => by
    rw [(cut_at18 hc hcut k).2, ← ind_cross _ 0 ⟨cellT18 b,Side.north⟩]
    exact (ind_ns (u + (k+13) % 18) 0 (cellQ18 b)).symm
  have rot : ∀ k, k < 18 → 0 < visitCount (lapIter (lap18 u p k) Parity.blank) (cellQ18 b) →
      (rotorOf (lapIter (lap18 u p k) Parity.blank (cellQ18 b)) = b ↔ k ∈ [10,17,3]) := fun k hk g => by
    have e := cut_at18 hc hcut k
    rw [count k] at g
    rw [e.2, relRes18_same]
    refine ((w _ e.1).2.2.2 g).trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have num : ∀ k, k < 18 → visitCount (lapIter (lap18 u p k) Parity.blank) (cellQ18 b) = _ := fun k hk => by
    have e := (cut_at18 hc hcut k).1
    rw [count k, (w _ e).2.2.1, qs _ e]
  have full : ∀ k, k < 18 →
      (visitCount (lapIter (lap18 u p k) Parity.blank) (cellQ18 b) = 2 ↔ k ∈ [10,17,D,3]) ∧
      (visitCount (lapIter (lap18 u p k) Parity.blank) (cellQ18 b) = 1 ↔
        (k = 8 ∧ edgeWeight u v ⟨cellT18 b,Side.north⟩ = 8) ∨ k ∈ [9,11,16]) := fun k hk => by
    rw [num k hk]
    rcases hW with e | e <;> rw [e] <;> rcases eD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear num <;> revert k <;> decide
  refine ⟨cS, inS, ?_, ?_, ?_, ?_, fun k hk => ⟨(full k hk).1, (full k hk).2, rot k hk⟩⟩
  · refine side_of_ind18 hc hcut _ (fun i hi => (cQ i).trans (w i hi).2.1) ?_
    rcases eD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · exact side_of_ind18 hc hcut _ (fun i hi => (w i hi).1) (by decide)
  · refine side_of_ind18 hc hcut _ (fun i hi => (w i hi).2.2.1) ?_
    rcases eD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · refine side_of_ind18 hc hcut _ (fun i hi => (w i hi).2.1) ?_
    rcases eD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- **The outer schedule for large T**, with the south uses of the cells above S and Q. -/
theorem f1_large_outer_schedule (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (ht : 7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩) :
    ∃ D, F1LargeRT18 u v p b D ∧ F1LargeSQ18 u v p b D ∧
      F1Side18 u p (above18 (cellS18 b)) Side.south [10,17,2,3] ∧
      F1Side18 u p (above18 (cellQ18 b)) Side.south [10,17,D,3] := by
  obtain ⟨D, hD⟩ := f1_large_crossings u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
  have g := f1_Q_four_doubles u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht D hD
  exact ⟨D, hD, g, fun k hk => (onGamma_cross _ ⟨cellS18 b,Side.north⟩).trans (g.2.2.2.1 k hk),
    fun k hk => (onGamma_cross _ ⟨cellQ18 b,Side.north⟩).trans (g.2.2.2.2.1 k hk)⟩

end TurmiteLean.Highways.PlateauEighteenLap
