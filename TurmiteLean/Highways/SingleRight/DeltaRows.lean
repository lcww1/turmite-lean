import TurmiteLean.Highways.SingleRight.GridSound

/-! Replace two adjacent digits by XOR with their two changes. The
encoding mask cancels in each change. Prove equality of the complete
row, including all digits outside the focus. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Quick

def changeRow (r x a b : Nat) : Nat :=
  Nat.xor r (Nat.shiftLeft (Nat.xor a (Nat.shiftLeft b 12)) (Nat.mul 12 x))

private theorem bitRead (m r x j : Nat) (h : j < 12) :
    (read m r x).testBit j = (r.testBit (12*x+j) ^^ m.testBit j) := by
  change (((r >>> (12*x)) % 2^12) ^^^ m).testBit j = _
  rw [Nat.testBit_xor,Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [h]

private theorem small (m r x : Nat) (hm : m < 4096) : read m r x < 4096 :=
  Nat.xor_lt_two_pow (n := 12) (Nat.mod_lt _ (by decide)) hm

private theorem vanish {a j : Nat} (h : a < 4096) (l : 12 ≤ j) :
    a.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show a < 2^12 from h)
    (Nat.pow_le_pow_right (by decide) l))

theorem changed (m r x a b : Nat) (hm : m < 4096) (ha : a < 4096) (hb : b < 4096) :
    changeRow r x (read m r x ^^^ a) (read m r (x+1) ^^^ b) = write m r x a b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have test (k j : Nat) (hj : j < 12) :
      (write m r x a b).testBit (12*k+j) =
      ((if k = x then a else if k = x+1 then b else read m r k).testBit j ^^ m.testBit j) := by
    rw [← read_write m r x a b k hm ha hb, bitRead _ _ _ _ hj]
    simp
  have away (l : i < 12*x ∨ 12*x+24 ≤ i) :
      (write m r x a b).testBit i = r.testBit i := by
    have h := test (i/12) (i%12) (by omega)
    rw [ite_eq_right (by omega),ite_eq_right (by omega),bitRead _ _ _ _ (by omega),
      show 12*(i/12)+i%12 = i by omega] at h
    simpa using h
  change (r ^^^ (((read m r x ^^^ a) ^^^ ((read m r (x+1) ^^^ b) <<< 12)) <<< (12*x))).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_shiftLeft, Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases l : i < 12*x
  · simp [away (.inl l), show ¬i ≥ 12*x by omega]
  rw [decide_eq_true (by omega : i ≥ 12*x),Bool.true_and]
  by_cases h : i < 12*x+12
  · have e := test x (i-12*x) (by omega)
    rw [ite_eq_left rfl,show 12*x+(i-12*x) = i by omega] at e
    rw [e,decide_eq_false (by omega : ¬i-12*x ≥ 12), Bool.false_and,Bool.xor_false,
      Nat.testBit_xor,bitRead _ _ _ _ (by omega),show 12*x+(i-12*x) = i by omega]
    simp [Bool.xor_comm]
  have sa : read m r x ^^^ a < 4096 := Nat.xor_lt_two_pow (n := 12) (small _ _ _ hm) ha
  rw [vanish sa (by omega),decide_eq_true (by omega : i-12*x ≥ 12),
    Bool.true_and,Bool.false_xor]
  by_cases h' : i < 12*x+24
  · have e := test (x+1) (i-12*x-12) (by omega)
    rw [ite_eq_right (by omega),ite_eq_left rfl,show 12*(x+1)+(i-12*x-12) = i by omega] at e
    rw [e,Nat.testBit_xor,bitRead _ _ _ _ (by omega),show 12*(x+1)+(i-12*x-12) = i by omega]
    simp [Bool.xor_comm]
  have sb : read m r (x+1) ^^^ b < 4096 := Nat.xor_lt_two_pow (n := 12) (small _ _ _ hm) hb
  rw [away (.inr (by omega)),vanish sb (by omega), Bool.xor_false]

end TurmiteLean.Highways.SingleRight.KernelMachine.Quick
