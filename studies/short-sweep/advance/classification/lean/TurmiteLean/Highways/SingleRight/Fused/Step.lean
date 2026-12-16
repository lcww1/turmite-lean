import TurmiteLean.Highways.SingleRight.Fused.Slices
namespace TurmiteLean.Highways.SingleRight.KernelMachine.Fast

theorem small (a b : Nat) : smaller a b = min a b := by
  simp only [smaller,Bool.cond_eq_ite,Nat.ble_eq,Nat.min_def]

theorem getLo (a b : Nat) (ha : a < 4096) : Nat.mod (a + 4096*b) 4096 = a := by
  change (a+4096*b) % 4096 = a
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

theorem getHi (a b : Nat) (ha : a < 4096) : Nat.shiftRight (a+4096*b) 12 = b := by
  change (a+4096*b) >>> 12 = b
  rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by decide : 0 < 4096),
      Nat.div_eq_of_lt ha,Nat.zero_add]

theorem merge (m r x a b u : Nat) (hm : m < 4096) (ha : a < 4096) (hb : b < 4096)
    (v : u = a + 4096*b) :
    update r (x*12) (read m r x + 4096 * read m r (x+1)) u = write m r x a b := by
  rw [← pair m r x hm, v, update_eq m r x a b hm ha hb]

theorem nadd (x y : Nat) : Nat.add x y = x + y := rfl
theorem nmul (x y : Nat) : Nat.mul x y = x * y := rfl
theorem shl (x : Nat) : Nat.shiftLeft x 12 = x * 4096 := by
  change x <<< 12 = _
  rw [Nat.shiftLeft_eq]

set_option maxHeartbeats 40000000 in
theorem same (m : Nat) (z : Grid) (hm : m+1 < 4096) : next m z = advance m z := by
  have h : m < 4096 := by omega
  have a := read_lt m z.high (z.x+1) h
  have b := read_lt m z.high z.x h
  have c := read_lt m z.low z.x h
  have d := read_lt m z.low (z.x+1) h
  have E : Nat.mul z.x 12 = z.x * 12 := rfl
  cases face : z.h
  all_goals
    simp only [next, E, advance, paint, place, corners, face, order, pair m _ _ h,
      getLo _ _ c, getLo _ _ b, getHi _ _ c, getHi _ _ b,
      sweep,small,Nat.succ_eq_add_one,Bool.cond_eq_ite,Nat.beq_eq,Nat.sub_eq]
    repeat' split
  all_goals
    try omega
  all_goals
    simp only [hop,unorder,goN,goW,goS,goE,Parity.turnLeft,nadd,nmul,shl,Nat.succ_eq_add_one,Nat.pred_eq_sub_one]
  all_goals
    congr 1 <;> (first | apply merge | apply congrArg (fun r : Nat => List.cons r z.below); apply merge | apply congrArg (fun r : Nat => List.cons r z.above); apply merge | omega)
  all_goals omega

end TurmiteLean.Highways.SingleRight.KernelMachine.Fast
