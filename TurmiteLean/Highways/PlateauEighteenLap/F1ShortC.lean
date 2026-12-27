import TurmiteLean.Highways.PlateauEighteenLap.F1FRestriction

/-!
# The short schedule of V₂-J₂ determines the link J₂-S₂ when the north weight of T is at least 7

**General helpers.** `lap_J2_C` and `lap_S2_C` describe one arbitrary lap of the actual blank history at J₂ and at S₂. The lemmas on
sequences are arithmetic: they assume the listed relations on functions of the index and mention no stage.

**Conditional scope of the F1 result.** The premises of `f1_large_short_B_C` are those of `f1_large_F_restriction`, together with the
schedule 2, 3 of the link V₂-J₂. The premises concern a hypothetical pair of odd returns `u` and `v` = u + 18, and none of them is
derived here. Both physical orientations b, both values 0 and 2 of the offset D, and both weights 7 and 8 of T are covered.

**Notation.** As in `F1OuterSplit`, with m = `pairSide b`. V₂, J₂, S₂, Q₂ are the cells of row two above V, J, S, Q. The links are
B = V₂-J₂, C = J₂-S₂ and F = S₂-Q₂. The index i is the lap u + i, so the offsets 8, 9, 10, 11, 16, 17, 0, 2, 3 are the indices 3, 4,
5, 6, 11, 12, 13, 15, 16. K is the block b (residues 0, 1), and K' is the other block (residues 2, 3).

**Argument.** At offsets 16 and 17 J₂ uses south without B, giving two single visits from K. It then has residue 2.
It is silent at 0 and 1, so its residue is 2 on entry to offset 2. At 2 and 3 it has either two singles or two doubles,
since a double requires an even residue.
* Two singles would end in K. Then J₂ would start in K and have no use of C before 16. By the bound for F, S₂ would have
  no visit before 10 and would use south without C at 10, so it would start in K'. At 2 and 3 it would take two singles
  from K' and end in K, contradicting equality of its endpoint blocks.
* Thus both visits are doubles. J₂ starts in K', and one or two uses of C precede 16. Without C at 10, S₂ would have
  at least three successive singles from K' through 16. So C is used at 10. The requirements at 16 and 17 force S₂ to
  enter 16 in residue 3. No transition using both south and C at 10 leaves residue 3, so C must also be used at 11.
  These are the two earlier uses.

**Limitations.** The conclusion is necessary for such a hypothetical pair. It is not shown that a pair occurs, or that none does.
Neither schedule of B is excluded, and the long schedule is not treated. The conclusion gives the C schedule and J₂ visit counts.
It does not specify an exact F schedule or initial symbols. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

/-! ## One lap at J₂ and at S₂ -/

/-- One lap at J₂. From b south is paired with C and north with B, from the other block south with B and north with C. -/
theorem lap_J2_C (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (above18 (cellJ18 b)) t) (ind t 0 ⟨above18 (cellJ18 b),Side.north⟩)
      (ind t 0 ⟨above18 (cellJ18 b),Side.south⟩) (ind t 0 ⟨above18 (cellV18 b),pairSide b⟩)
      (ind t 0 ⟨above18 (cellJ18 b),pairSide b⟩) := by
  have k := cell_lap18 t (above18 (cellJ18 b)) b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e : cross ⟨above18 (cellV18 b),pairSide b⟩ = ⟨above18 (cellJ18 b),(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross] at k
  exact k

/-- One lap at S₂. From b south is paired with C and north with F, from the other block south with F and north with C. -/
theorem lap_S2_C (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (above18 (cellS18 b)) t) (ind t 0 ⟨above18 (cellS18 b),Side.north⟩)
      (ind t 0 ⟨above18 (cellS18 b),Side.south⟩) (ind t 0 ⟨above18 (cellS18 b),pairSide b⟩)
      (ind t 0 ⟨above18 (cellJ18 b),pairSide b⟩) := by
  have k := cell_lap18 t (above18 (cellS18 b)) b (pairSide b) (pairSide b).opposite
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e : cross ⟨above18 (cellJ18 b),pairSide b⟩ = ⟨above18 (cellS18 b),(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross] at k
  exact k

/-! ## Sequences: arithmetic only -/

/-- Without the uses s and m, a visit is a single one from the other block and uses z. -/
private theorem step_plain {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (h1 : s = 0) (h2 : m = 0) :
    (n = 0 ∧ z = 0 ∧ a' = a) ∨ (n = 1 ∧ z = 1 ∧ ((a = 2 ∧ a' = 3) ∨ (a = 3 ∧ a' = 0))) := by
  unfold CellLap18 at h; omega

/-- A south use without m is a single visit from the block b and uses z. -/
private theorem step_low {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (h1 : s = 1) (h2 : m = 0) : a < 2 ∧ n = 0 ∧ z = 1 ∧ a' = a + 1 := by
  unfold CellLap18 at h; omega

/-- A south use without z is a single visit from the other block. -/
private theorem step_high {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (h1 : s = 1) (h2 : z = 0) : (a = 2 ∧ a' = 3) ∨ (a = 3 ∧ a' = 0) := by
  unfold CellLap18 at h; omega

/-- South and z together: a single or double visit from b, or a double visit from the residue 2. -/
private theorem step_turn {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (ev : n + s = 2 → a % 2 = 0) (h1 : s = 1) (h2 : z = 1) :
    (a = 0 ∧ (a' = 1 ∨ a' = 2)) ∨ (a = 1 ∧ a' = 2) ∨ (a = 2 ∧ a' = 0) := by
  unfold CellLap18 at h; omega

/-- South and m together, from the residue 0, 2 or 3. -/
private theorem step_pair {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (ev : n + s = 2 → a % 2 = 0) (h1 : s = 1) (h2 : m = 1) (ne : a ≠ 1) :
    (a = 0 ∧ n = 1 ∧ z = 1 ∧ a' = 2) ∨ (a = 2 ∧ n = 1 ∧ z = 1 ∧ a' = 0) ∨ (a = 2 ∧ z = 0 ∧ a' = 3) ∨ (a = 3 ∧ z = 0 ∧ a' = 0) := by
  unfold CellLap18 at h; omega

/-- A silent lap. -/
private theorem step_none {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (h1 : n = 0) (h2 : s = 0) : a' = a := by
  unfold CellLap18 at h; omega

/-- **J₂ before 11.** From the block b there is no visit. From the other block one or two single visits lead to the residue 0. -/
private theorem J_early {a3 a4 a5 a6 a7 n3 n4 n5 n6 c3 c4 c5 c6 : Nat}
    (h3 : (n3 = 0 ∧ c3 = 0 ∧ a4 = a3) ∨ (n3 = 1 ∧ c3 = 1 ∧ ((a3 = 2 ∧ a4 = 3) ∨ (a3 = 3 ∧ a4 = 0))))
    (h4 : (n4 = 0 ∧ c4 = 0 ∧ a5 = a4) ∨ (n4 = 1 ∧ c4 = 1 ∧ ((a4 = 2 ∧ a5 = 3) ∨ (a4 = 3 ∧ a5 = 0))))
    (h5 : (n5 = 0 ∧ c5 = 0 ∧ a6 = a5) ∨ (n5 = 1 ∧ c5 = 1 ∧ ((a5 = 2 ∧ a6 = 3) ∨ (a5 = 3 ∧ a6 = 0))))
    (h6 : (n6 = 0 ∧ c6 = 0 ∧ a7 = a6) ∨ (n6 = 1 ∧ c6 = 1 ∧ ((a6 = 2 ∧ a7 = 3) ∨ (a6 = 3 ∧ a7 = 0))))
    (h7 : a7 = 0) :
    n3 = c3 ∧ n4 = c4 ∧ n5 = c5 ∧ n6 = c6 ∧ c3 + c4 + c5 + c6 ≤ 2 ∧
      (a3 < 2 → c3 = 0 ∧ c4 = 0 ∧ c5 = 0) ∧ (2 ≤ a3 → 1 ≤ c3 + c4 + c5 + c6) := by
  omega

/-- **S₂ before 11.** If it leaves with the residue 3, and C is used at one of 3 to 6, then C is used at 5 and at 6. -/
private theorem S_early {a3 a4 a5 a6 a7 n3 n4 n6 c3 c4 c5 c6 : Nat}
    (h3 : (n3 = 0 ∧ c3 = 0 ∧ a4 = a3) ∨ (n3 = 1 ∧ c3 = 1 ∧ ((a3 = 2 ∧ a4 = 3) ∨ (a3 = 3 ∧ a4 = 0))))
    (h4 : (n4 = 0 ∧ c4 = 0 ∧ a5 = a4) ∨ (n4 = 1 ∧ c4 = 1 ∧ ((a4 = 2 ∧ a5 = 3) ∨ (a4 = 3 ∧ a5 = 0))))
    (h5 : c5 = 0 → (a5 = 2 ∧ a6 = 3) ∨ (a5 = 3 ∧ a6 = 0))
    (h5' : c5 = 1 → (a5 = 0 ∧ (a6 = 1 ∨ a6 = 2)) ∨ (a5 = 1 ∧ a6 = 2) ∨ (a5 = 2 ∧ a6 = 0))
    (h6 : (n6 = 0 ∧ c6 = 0 ∧ a7 = a6) ∨ (n6 = 1 ∧ c6 = 1 ∧ ((a6 = 2 ∧ a7 = 3) ∨ (a6 = 3 ∧ a7 = 0))))
    (h7 : a7 = 3) (z5 : c5 = 0 ∨ c5 = 1) (some : 1 ≤ c3 + c4 + c5 + c6) : c5 = 1 ∧ c6 = 1 := by
  rcases z5 with z | z
  · have k := h5 z
    omega
  · have k := h5' z
    omega

section words
variable {aJ nJ sJ B C aS nS sS F : Nat → Nat}

/-- **J₂ from 11 on.** Two single visits from b, and then two single or two double visits. -/
private theorem J_late (LJ : ∀ i, CellLap18 (aJ i) (nJ i) (sJ i) (B i) (C i))
    (SJ : ∀ i, aJ (i+1) = (aJ i + (nJ i + sJ i)) % 4) (evJ : ∀ i, nJ i + sJ i = 2 → aJ i % 2 = 0)
    (south : ∀ i, i < 18 → sJ i = if i = 11 ∨ i = 12 ∨ i = 15 ∨ i = 16 then 1 else 0)
    (inw : ∀ i, i < 18 → B i = if i = 15 ∨ i = 16 then 1 else 0)
    (c13 : C 13 = 0) (n14 : nJ 14 = 0) (n17 : nJ 17 = 0) :
    aJ 11 = 0 ∧ C 11 = 1 ∧ nJ 11 = 0 ∧ C 12 = 1 ∧ nJ 12 = 0 ∧ nJ 13 = 0 ∧
      ((C 15 = 0 ∧ C 16 = 0 ∧ aJ 18 = 0) ∨ (C 15 = 1 ∧ nJ 15 = 1 ∧ C 16 = 1 ∧ nJ 16 = 1 ∧ aJ 18 = 2)) := by
  have h11 := step_low (LJ 11) (SJ 11) (south 11 (by decide)) (inw 11 (by decide))
  have h12 := step_low (LJ 12) (SJ 12) (south 12 (by decide)) (inw 12 (by decide))
  have h13 := step_plain (LJ 13) (SJ 13) (south 13 (by decide)) (inw 13 (by decide))
  have h14 := step_none (LJ 14) (SJ 14) n14 (south 14 (by decide))
  have h17 := step_none (LJ 17) (SJ 17) n17 (south 17 (by decide))
  have h15 := step_pair (LJ 15) (SJ 15) (evJ 15) (south 15 (by decide)) (inw 15 (by decide))
  have h16 := step_pair (LJ 16) (SJ 16) (evJ 16) (south 16 (by decide)) (inw 16 (by decide))
  clear LJ SJ evJ south inw
  simp only [Nat.reduceAdd] at h11 h12 h13 h14 h15 h16 h17
  have r15 : aJ 15 = 2 := by omega
  have k15 := h15 (by omega)
  have k16 := h16 (by omega)
  omega

/-- **The word of C.** The uses of C and the visits of J₂ at all 18 indices. -/
private theorem C_word (LJ : ∀ i, CellLap18 (aJ i) (nJ i) (sJ i) (B i) (C i))
    (SJ : ∀ i, aJ (i+1) = (aJ i + (nJ i + sJ i)) % 4) (evJ : ∀ i, nJ i + sJ i = 2 → aJ i % 2 = 0)
    (endJ : aJ 0 < 2 ↔ aJ 18 < 2)
    (LS : ∀ i, CellLap18 (aS i) (nS i) (sS i) (F i) (C i))
    (SS : ∀ i, aS (i+1) = (aS i + (nS i + sS i)) % 4) (evS : ∀ i, nS i + sS i = 2 → aS i % 2 = 0)
    (endS : aS 0 < 2 ↔ aS 18 < 2)
    (southJ : ∀ i, i < 18 → sJ i = if i = 11 ∨ i = 12 ∨ i = 15 ∨ i = 16 then 1 else 0)
    (inw : ∀ i, i < 18 → B i = if i = 15 ∨ i = 16 then 1 else 0)
    (southS : ∀ i, i < 18 → sS i = if i = 5 ∨ i = 12 ∨ i = 15 ∨ i = 16 then 1 else 0)
    (c13 : C 13 = 0) (f3 : F 3 = 0) (f4 : F 4 = 0) (f6 : F 6 = 0) (f11 : F 11 = 0)
    (loop : ∀ i, i < 18 → (i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17) → C i = 0 ∧ nJ i = 0 ∧ nS i = 0) :
    ∀ i, i < 18 → C i = (if i = 5 ∨ i = 6 ∨ i = 11 ∨ i = 12 ∨ i = 15 ∨ i = 16 then 1 else 0) ∧
      nJ i + sJ i = (if i = 15 ∨ i = 16 then 2 else if i = 5 ∨ i = 6 ∨ i = 11 ∨ i = 12 then 1 else 0) := by
  obtain ⟨r11, c11, n11, c12, n12, n13, late⟩ := J_late LJ SJ evJ southJ inw c13
    (loop 14 (by decide) (by omega)).2.1 (loop 17 (by decide) (by omega)).2.1
  -- the silent laps
  have hJ : ∀ i, i < 18 → (i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17) → aJ (i+1) = aJ i := fun i hi c =>
    step_none (LJ i) (SJ i) (loop i hi c).2.1 ((southJ i hi).trans (ite_eq_right (by omega)))
  have hS : ∀ i, i < 18 → (i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17) → aS (i+1) = aS i := fun i hi c =>
    step_none (LS i) (SS i) (loop i hi c).2.2 ((southS i hi).trans (ite_eq_right (by omega)))
  have J3 : aJ 3 = aJ 0 :=
    (hJ 2 (by decide) (by omega)).trans ((hJ 1 (by decide) (by omega)).trans (hJ 0 (by decide) (by omega)))
  have S3 : aS 3 = aS 0 :=
    (hS 2 (by decide) (by omega)).trans ((hS 1 (by decide) (by omega)).trans (hS 0 (by decide) (by omega)))
  have J7 : aJ 11 = aJ 7 := (hJ 10 (by decide) (by omega)).trans ((hJ 9 (by decide) (by omega)).trans
    ((hJ 8 (by decide) (by omega)).trans (hJ 7 (by decide) (by omega))))
  have S7 : aS 11 = aS 7 := (hS 10 (by decide) (by omega)).trans ((hS 9 (by decide) (by omega)).trans
    ((hS 8 (by decide) (by omega)).trans (hS 7 (by decide) (by omega))))
  have S18 : aS 18 = aS 17 := hS 17 (by decide) (by omega)
  -- J₂ before 11
  have j3 := step_plain (LJ 3) (SJ 3) (southJ 3 (by decide)) (inw 3 (by decide))
  have j4 := step_plain (LJ 4) (SJ 4) (southJ 4 (by decide)) (inw 4 (by decide))
  have j5 := step_plain (LJ 5) (SJ 5) (southJ 5 (by decide)) (inw 5 (by decide))
  have j6 := step_plain (LJ 6) (SJ 6) (southJ 6 (by decide)) (inw 6 (by decide))
  -- S₂ before 11, and at 11
  have s3 := step_plain (LS 3) (SS 3) (southS 3 (by decide)) f3
  have s4 := step_plain (LS 4) (SS 4) (southS 4 (by decide)) f4
  have s6 := step_plain (LS 6) (SS 6) (southS 6 (by decide)) f6
  have s11 := step_plain (LS 11) (SS 11) (southS 11 (by decide)) f11
  have high5 := step_high (LS 5) (SS 5) (southS 5 (by decide))
  have turn5 := step_turn (LS 5) (SS 5) (evS 5) (southS 5 (by decide))
  have turn12 := step_turn (LS 12) (SS 12) (evS 12) (southS 12 (by decide)) c12
  have high15 := step_high (LS 15) (SS 15) (southS 15 (by decide))
  have high16 := step_high (LS 16) (SS 16) (southS 16 (by decide))
  clear LJ SJ evJ LS SS evS hJ hS inw southS
  simp only [Nat.reduceAdd] at j3 j4 j5 j6 s3 s4 s6 s11 high5 turn5 turn12 high15 high16
  have early := J_early j3 j4 j5 j6 (J7.symm.trans r11)
  have z5 : C 5 = 0 ∨ C 5 = 1 := j5.imp (fun g => g.2.1) fun g => g.2.1
  clear j3 j4 j5 j6
  -- two single visits at 15 and 16 are impossible
  have dbl : C 15 = 1 ∧ nJ 15 = 1 ∧ C 16 = 1 ∧ nJ 16 = 1 ∧ aJ 18 = 2 := late.resolve_left fun g => by
    have none := early.2.2.2.2.2.1 (by rw [J3]; exact endJ.mpr (by rw [g.2.2]; decide))
    have k5 := high5 none.2.2
    have k15 := high15 g.1
    have k16 := high16 g.2.1
    have e4 : aS 4 = aS 3 := (s3.resolve_right fun x => by have := x.2.1; omega).2.2
    have e5 : aS 5 = aS 4 := (s4.resolve_right fun x => by have := x.2.1; omega).2.2
    clear s3 s4 s6 s11 turn5 turn12 high5 high15 high16 early late
    omega
  have start : 2 ≤ aJ 3 := by
    rw [J3]
    exact Nat.le_of_not_lt fun g => absurd (endJ.mp g) (by rw [dbl.2.2.2.2]; decide)
  -- S₂ enters 11 with the residue 3
  have r : aS 7 = 3 := by
    rw [← S7]
    clear s3 s4 s6 turn5 high5 high15 high16 early late
    omega
  obtain ⟨on5, on6⟩ := S_early s3 s4 high5 turn5 s6 r z5 (early.2.2.2.2.2.2 start)
  have rest : C 3 = 0 ∧ C 4 = 0 ∧ nJ 3 = 0 ∧ nJ 4 = 0 ∧ nJ 5 = 1 ∧ nJ 6 = 1 := by
    clear s3 s4 s6 s11 turn5 turn12 high5 high15 high16 late
    omega
  obtain ⟨o3, o4, n3, n4, n5, n6⟩ := rest
  obtain ⟨o15, n15, o16, n16, -⟩ := dbl
  clear early late s3 s4 s6 s11 turn5 turn12 high5 high15 high16
  intro i hi
  have s := southJ i hi
  by_cases c : i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17
  · have z := loop i hi c
    rw [ite_eq_right (by omega)] at s
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  · rcases (show i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 15 ∨ i = 16 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨o3, by rw [n3, s]; rfl⟩
    · exact ⟨o4, by rw [n4, s]; rfl⟩
    · exact ⟨on5, by rw [n5, s]; rfl⟩
    · exact ⟨on6, by rw [n6, s]; rfl⟩
    · exact ⟨c11, by rw [n11, s]; rfl⟩
    · exact ⟨c12, by rw [n12, s]; rfl⟩
    · exact ⟨c13, by rw [n13, s]; rfl⟩
    · exact ⟨o15, by rw [n15, s]; rfl⟩
    · exact ⟨o16, by rw [n16, s]; rfl⟩

end words

/-! ## The schedule of C -/

/-- The blocks at u and v are equal. -/
private theorem equal_blocks {u v : Nat} (h18 : v = u + 18) (h : BlankReturnDataEq u v) (b : Rotor) (x : Cell) :
    relRes18 b x u < 2 ↔ relRes18 b x (u+18) < 2 := by
  rw [← relRes18_same, ← relRes18_same, ← h18, h.2.1 x]

/-- **The exact schedule of C for the short schedule of B.** The link J₂-S₂ is used exactly at the offsets 10, 11, 16, 17, 2, 3. J₂
has double visits at 2 and 3, single visits at 10, 11, 16 and 17, and no other visits. -/
theorem f1_large_short_B_C (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (ht : 7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩)
    (hB : F1BOffsets18 u p b [2,3]) :
    F1Side18 u p (above18 (cellJ18 b)) (pairSide b) [10,11,16,17,2,3] ∧
    ∀ k, k < 18 →
      visitCount (lapIter (lap18 u p k) Parity.blank) (above18 (cellJ18 b)) =
        if k ∈ [2,3] then 2 else if k ∈ [10,11,16,17] then 1 else 0 := by
  have hF := f1_large_F_restriction u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
  obtain ⟨_, -, -, sS, -⟩ := f1_large_outer_schedule u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
  have row := f1_row_two_pattern_II u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd
  have sJ : F1Side18 u p (above18 (cellJ18 b)) Side.south [2,3,16,17] := fun k hk => (row k hk).2.2.2.2.1
  have hB' : F1Side18 u p (above18 (cellV18 b)) (pairSide b) [2,3] := hB
  have lapAt : ∀ i, i < 18 → lap18 u p ((i+5) % 18) = u + i := fun i hi => by
    rw [(cut_at18 hc hcut _).2, show ((i+5) % 18 + 13) % 18 = i by omega]
  have noF : ∀ i, i < 18 → (i+5) % 18 ∉ [10,17,0,2,3] → ind (u+i) 0 ⟨above18 (cellS18 b),pairSide b⟩ = 0 :=
    fun i hi ne => ind_unused18 fun g => ne (hF _ (Nat.mod_lt _ (by decide)) (by rw [lapAt i hi]; exact g))
  have high : ∀ i, i < 18 → (i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17) →
      ∀ x : Cell, 1 ≤ x.2 → ∀ s, ind (u+i) 0 ⟨x,s⟩ = 0 := fun i hi c x hx s => by
    rcases loop_at18 hc hcut hl i hi (by omega) with g | g
    · exact absurd c g.2
    · exact ind_unused18 ((visitCount_zero_iff _ _).mp (reflected_loop_above_zero (u+i) g x hx) s)
  have hJ2 : 1 ≤ (above18 (cellJ18 b)).2 := by cases b <;> decide
  have hS2 : 1 ≤ (above18 (cellS18 b)).2 := by cases b <;> decide
  have word := C_word (fun i => lap_J2_C b (u+i)) (fun i => relRes18_step b (above18 (cellJ18 b)) (u+i))
    (fun i => relRes18_double b (above18 (cellJ18 b)) (u+i)) (equal_blocks h18 h b _)
    (fun i => lap_S2_C b (u+i)) (fun i => relRes18_step b (above18 (cellS18 b)) (u+i))
    (fun i => relRes18_double b (above18 (cellS18 b)) (u+i)) (equal_blocks h18 h b _)
    (fun i hi => (ind_side18 hc hcut sJ i hi).trans (by revert i; decide))
    (fun i hi => (ind_side18 hc hcut hB' i hi).trans (by revert i; decide))
    (fun i hi => (ind_side18 hc hcut sS i hi).trans (by revert i; decide))
    (ind_unused18 (by rw [← lapAt 13 (by decide)]; exact (row 0 (by decide)).2.2.2.2.2 rfl))
    (noF 3 (by decide) (by decide)) (noF 4 (by decide) (by decide)) (noF 6 (by decide) (by decide))
    (noF 11 (by decide) (by decide))
    (fun i hi c => ⟨high i hi c _ hJ2 _, high i hi c _ hJ2 _, high i hi c _ hS2 _⟩)
  refine ⟨side_of_ind18 hc hcut _ (fun i hi => (word i hi).1) (by decide), fun k hk => ?_⟩
  have e := cut_at18 hc hcut k
  rw [e.2]
  refine (ind_ns (u + (k+13) % 18) 0 _).symm.trans ((word _ e.1).2.trans ?_)
  clear e word
  revert k
  decide

end TurmiteLean.Highways.PlateauEighteenLap
