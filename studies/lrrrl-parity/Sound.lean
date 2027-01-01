import Rules
namespace Parity
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem sound0 : r0.sound = true := by decide +kernel
theorem sound1 : r1.sound = true := by decide +kernel
theorem sound2 : r2.sound = true := by decide +kernel
theorem sound3 : r3.sound = true := by decide +kernel
theorem sound4 : r4.sound = true := by decide +kernel
theorem sound5 : r5.sound = true := by decide +kernel
theorem sound6 : r6.sound = true := by decide +kernel
theorem sound7 : r7.sound = true := by decide +kernel
theorem sound8 : r8.sound = true := by decide +kernel
theorem sound9 : r9.sound = true := by decide +kernel
theorem sound10 : r10.sound = true := by decide +kernel
theorem sound11 : r11.sound = true := by decide +kernel
theorem sound12 : r12.sound = true := by decide +kernel
theorem sound13 : r13.sound = true := by decide +kernel
theorem sound14 : r14.sound = true := by decide +kernel
theorem sound15 : r15.sound = true := by decide +kernel
theorem sound16 : r16.sound = true := by decide +kernel
theorem sound17 : r17.sound = true := by decide +kernel
theorem sound18 : r18.sound = true := by decide +kernel
theorem sound19 : r19.sound = true := by decide +kernel
theorem soundIf {a b : Rule} (p : Prop) [Decidable p]
    (l : a.sound = true) (r : b.sound = true) : (if p then a else b).sound = true := by
  by_cases h : p
  · rw [ite_eq_left h]; exact l
  · rw [ite_eq_right h]; exact r

theorem soundAt (j : Nat) : (ruleAt j).sound = true := by
  unfold ruleAt
  refine soundIf _ sound0 ?_
  refine soundIf _ sound1 ?_
  refine soundIf _ sound2 ?_
  refine soundIf _ sound3 ?_
  refine soundIf _ sound4 ?_
  refine soundIf _ sound5 ?_
  refine soundIf _ sound6 ?_
  refine soundIf _ sound7 ?_
  refine soundIf _ sound8 ?_
  refine soundIf _ sound9 ?_
  refine soundIf _ sound10 ?_
  refine soundIf _ sound11 ?_
  refine soundIf _ sound12 ?_
  refine soundIf _ sound13 ?_
  refine soundIf _ sound14 ?_
  refine soundIf _ sound15 ?_
  refine soundIf _ sound16 ?_
  refine soundIf _ sound17 ?_
  refine soundIf _ sound18 ?_
  exact sound19

-- Each part translates a masked set of source indices by a fixed
-- nonnegative displacement. Offset 18 also permits negative net shifts.
theorem transfer {src dest i j : Nat} {part : Nat × Nat}
    (hp : part.1.testBit i = true) (hs : src.testBit i = true)
    (eq : i+part.2 = j+18)
    (h : (((src &&& part.1) <<< part.2) &&& (dest <<< 18)) =
      ((src &&& part.1) <<< part.2)) :
    dest.testBit j = true := by
  have v := congrArg (fun n : Nat => n.testBit (i+part.2)) h
  have a : ((src &&& part.1) <<< part.2).testBit (i+part.2) = true := by
    rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel, Nat.testBit_and, hp, hs]
    simp
  have b : (dest <<< 18).testBit (i+part.2) = dest.testBit j := by
    rw [eq,Nat.testBit_shiftLeft,Nat.add_sub_cancel]
    simp
  rw [Nat.testBit_and,a,b] at v
  simpa using v

theorem moveBit {src dest p d c h : Nat} {t : Tally}
    (support : (ruleFor t).supports t = true)
    (cov : (ruleFor t).covers src dest = true)
    (hp : p+t.cost ≤ 8) (hd : d+t.opp ≤ 1) (hc : c < 3) (hh : h < 6)
    (bitIn : src.testBit (index p d c h) = true) :
    dest.testBit (index (p+t.cost) (d+t.opp) (cls (c+t.c)) ((h+diff t)%6)) = true := by
  have chk : (ruleFor t).sound = true := soundAt _
  unfold Rule.sound at chk
  have cp := List.all_eq_true.mp chk p (List.mem_range.mpr (by omega))
  simp only [Rule.supports,Bool.and_eq_true, beq_iff_eq] at support
  obtain ⟨⟨⟨e1,e2⟩,e3⟩,e4⟩ := support
  simp only [e1,e2,e3,e4,Bool.or_eq_true,decide_eq_true_eq] at cp
  have cd := List.all_eq_true.mp (cp.resolve_left (by omega)) d
    (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at cd
  have cc := List.all_eq_true.mp (cd.resolve_left (by omega)) c (List.mem_range.mpr hc)
  have ch := List.all_eq_true.mp cc h (List.mem_range.mpr hh)
  obtain ⟨part,mem,v⟩ := List.any_eq_true.mp ch
  simp only [Bool.and_eq_true, beq_iff_eq] at v
  have f := List.all_eq_true.mp cov part mem
  exact transfer v.1 bitIn v.2 (eq_of_beq f)

end Parity
