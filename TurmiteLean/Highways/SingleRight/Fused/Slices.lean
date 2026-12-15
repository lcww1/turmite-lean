import TurmiteLean.Highways.SingleRight.Fused.Fast

/-! Splitting a packed pair and updating only the two requested cells. -/
namespace TurmiteLean.Highways.SingleRight.KernelMachine.Fast

theorem res_eq {x y k : Nat} (e : x % k = y % k) (f : x / k = y / k) : x = y := by
  calc
    x = x % k + k * (x/k) := (Nat.mod_add_div x k).symm
    _ = y % k + k * (y/k) := by rw [e,f]
    _ = y := Nat.mod_add_div y k

theorem xor_div (x y k : Nat) : (x ^^^ y) / 2^k = x / 2^k ^^^ y / 2^k := by
  simpa only [Nat.shiftRight_eq_div_pow] using
    (Nat.shiftRight_xor_distrib (i := k) (a := x) (b := y))

theorem lanes (x y : Nat) :
    (x ^^^ y) = (x % 4096 ^^^ y % 4096) + 4096 * (x / 4096 ^^^ y / 4096) := by
  have h := (Nat.mod_add_div (x ^^^ y) (2^12)).symm
  rw [Nat.xor_mod_two_pow, xor_div] at h
  exact h

theorem encoded (m a b : Nat) (hm : m < 4096) (ha : a < 4096) :
    (a + 4096*b) ^^^ (m*4097) = (a^^^m) + 4096 * (b^^^m) := by
  rw [lanes,show m*4097 = m+4096*m by omega,Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<4096),
      Nat.add_mul_div_left _ _ (by decide : 0<4096),
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hm,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hm,
      Nat.zero_add,Nat.zero_add]

theorem low12 (r x : Nat) : digit r x = (r >>> (x*12)) % 4096 := by
  rw [Nat.mul_comm x]; rfl

theorem high12 (r x : Nat) :
    digit r (x+1) = ((r >>> (x*12)) / 4096) % 4096 := by
  rw [low12,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    Nat.add_mul,Nat.one_mul,Nat.pow_add]

theorem pair (m r x : Nat) (hm : m < 4096) :
    packed m r (x*12) = read m r x + 4096 * read m r (x+1) := by
  change ((r >>> (x*12)) % (4096*4096) ^^^ (m*4097)) =
    (digit r x ^^^ m) + 4096 * (digit r (x+1) ^^^ m)
  rw [low12,high12,lanes,Nat.mod_mul_left_mod,Nat.mod_mul_right_div_self]
  rw [show m*4097=m+4096*m by omega,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0<4096),Nat.div_eq_of_lt hm,Nat.zero_add,Nat.mod_eq_of_lt hm]

theorem read_lt (m r x : Nat) (hm : m < 4096) : read m r x < 4096 := by
  change (digit r x ^^^ m) < 2^12
  exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide : 0<4096)) hm

theorem write_form (m r x a b : Nat) :
    write m r x a b = r % 2^(x*12) +
    2^(x*12) * ((a ^^^ m) + 4096 * ((b ^^^ m) + 4096 * ((r >>> (x*12))/16777216))) := by
  change r % (1 <<< (12*x)) +
    (((a ^^^ m) + (((b ^^^ m) + ((r >>> (12*x + 24)) <<< 12)) <<< 12)) <<< (12*x)) = _
  rw [Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ (2^(12*x)),
    Nat.shiftLeft_eq, Nat.mul_comm _ (2^12),Nat.shiftLeft_eq, Nat.mul_comm _ (2^12),
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    Nat.mul_comm x, Nat.pow_add]

theorem update_eq (m r x a b : Nat) (hm : m < 4096) (ha : a < 4096) (hb : b < 4096) :
    update r (x*12) (packed m r (x*12)) (a + 4096*b) = write m r x a b := by
  let k := x*12
  let u := r >>> k
  let mask := m*4097
  let p := (u % (2^24) ^^^ mask) ^^^ (a+4096*b)
  change (r ^^^ (p <<< k)) = _
  rw [write_form]
  apply res_eq (k:=2^k)
  · change (r ^^^ (p <<< k)) % 2^k = (r % 2^k + 2^k * _) % 2^k
    rw [Nat.xor_mod_two_pow,Nat.shiftLeft_eq,Nat.mul_mod_left,
      Nat.xor_zero,Nat.add_mul_mod_self_left,Nat.mod_mod]
  · rw [xor_div, ← Nat.shiftRight_eq_div_pow (p <<< k) k, Nat.shiftLeft_shiftRight,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k)),Nat.zero_add]
    rw [← Nat.shiftRight_eq_div_pow r k]
    change (u ^^^ p) = ((a^^^m) + 4096 * ((b^^^m) + 4096 * (u / 2^24)))
    have ma : a ^^^ m < 4096 := Nat.xor_lt_two_pow (n:=12) ha hm
    have mb : b ^^^ m < 4096 := Nat.xor_lt_two_pow (n:=12) hb hm
    have mp : p < 2^24 :=
      Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos 24))
        (by unfold mask; omega)) (by omega)
    have e : (a^^^m) + 4096 * ((b^^^m) + 4096 * (u / 2^24)) =
        ((a+4096*b) ^^^ mask) + 2^24 * (u / 2^24) := by
      unfold mask
      rw [encoded _ _ _ hm ha]; omega
    rw [e]
    have lo : ((a+4096*b) ^^^ mask) < 2^24 :=
      Nat.xor_lt_two_pow (by omega) (by unfold mask; omega)
    apply res_eq (k:=2^24)
    · rw [Nat.xor_mod_two_pow,Nat.mod_eq_of_lt mp,Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt lo]
      unfold p
      rw [← Nat.xor_assoc,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_comm]
    · rw [xor_div,Nat.div_eq_of_lt mp,Nat.xor_zero,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos 24), Nat.div_eq_of_lt lo,Nat.zero_add]

end TurmiteLean.Highways.SingleRight.KernelMachine.Fast
