import TurmiteLean.Highways.SingleRight.KernelMachine

/-! Exact reads and two-cell writes for the infinite grid. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine

private def base (j : Nat) := 2^(12*j)

private theorem pos (j : Nat) : 0 < base j := Nat.two_pow_pos _

private theorem succ (j : Nat) : base (j+1) = base j * 4096 := by
  unfold base
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]

private theorem form (r x : Nat) : digit r x = r / base x % 4096 := by
  change (r >>> (12*x)) % 4096 = _
  rw [Nat.shiftRight_eq_div_pow]; rfl

private theorem spec (m r x a b : Nat) :
    write m r x a b = r % base x + base x * ((a ^^^ m) + 4096 * ((b ^^^ m) + 4096 * (r / base (x+2)))) := by
  change r % (1 <<< (12*x)) +
    (((a ^^^ m) + (((b ^^^ m) + ((r >>> (12*x + 24)) <<< 12)) <<< 12)) <<< (12*x)) = _
  rw [Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ (2^(12*x)),
    Nat.shiftLeft_eq, Nat.mul_comm _ (2^12),Nat.shiftLeft_eq, Nat.mul_comm _ (2^12),
    Nat.shiftRight_eq_div_pow, show 12*x+24 = 12*(x+2) by omega]
  rfl

private theorem divSpec (m r x a b : Nat) :
    write m r x a b / base x = (a ^^^ m) + 4096 * ((b ^^^ m) + 4096 * (r / base (x+2))) := by
  rw [spec, Nat.add_mul_div_left _ _ (pos x),Nat.div_eq_of_lt (Nat.mod_lt _ (pos x)),Nat.zero_add]

private theorem keep (m r x a b i : Nat) (ha : a ^^^ m < 4096) (hb : b ^^^ m < 4096)
    (h : i ≠ x) (k : i ≠ x+1) :
    digit (write m r x a b) i = digit r i := by
  rw [form,form]
  by_cases l : i < x
  · have dvd : base i * 4096 ∣ base x := by
      rw [← succ]
      exact Nat.pow_dvd_pow 2 (by omega : 12*(i+1) ≤ 12*x)
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self r,
      ← Nat.mod_mod_of_dvd (write ..) dvd,spec,Nat.add_mul_mod_self_left,
      Nat.mod_mod, Nat.mod_mod_of_dvd _ dvd]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show x+2 ≤ i by omega)
  have e : write m r x a b / base (x+2) = r / base (x+2) := by
    conv => lhs; rw [succ,succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      divSpec,Nat.add_mul_div_left _ _ (by decide : 0 < 4096),Nat.div_eq_of_lt ha,
      Nat.zero_add,Nat.add_mul_div_left _ _ (by decide : 0 < 4096),Nat.div_eq_of_lt hb,Nat.zero_add]
  have bj : base (x+2+j) = base (x+2) * base j := by
    unfold base; rw [Nat.mul_add 12 (x+2),Nat.pow_add]
  rw [bj, ← Nat.div_div_eq_div_mul, e, Nat.div_div_eq_div_mul]

theorem read_write (m r x a b i : Nat) (hm : m < 4096) (ha : a < 4096) (hb : b < 4096) :
    read m (write m r x a b) i =
      if i = x then a else if i = x+1 then b else read m r i := by
  have h : a ^^^ m < 4096 := Nat.xor_lt_two_pow (n := 12) ha hm
  have k : b ^^^ m < 4096 := Nat.xor_lt_two_pow (n := 12) hb hm
  change digit (write m r x a b) i ^^^ m = _
  split
  · subst i
    rw [form,divSpec,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,
      Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  · split
    · subst i
      rw [form,succ,← Nat.div_div_eq_div_mul, divSpec,
        Nat.add_mul_div_left _ _ (by decide : 0 < 4096),Nat.div_eq_of_lt h,Nat.zero_add,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    · rw [keep m r x a b i h k (by assumption) (by assumption)]
      rfl

def stack (l : List Nat) (i : Nat) := l[i]?.getD 0

def row (z : Grid) (j : Int) : Nat :=
  if j < 0 then stack z.below (-1-j).toNat else
  if j = 0 then z.low else if j = 1 then z.high else stack z.above (j-2).toNat

def dist (m off : Nat) (z : Grid) (p : Cell) :=
  let i := p.1 + off + 1
  if i < 0 then m else read m (row z (p.2-z.y)) i.toNat

def corner (z : Grid) (off : Nat) (h : Side) : Cell :=
  let x := (z.x : Int) - off - 1
  match h with
  | .north => (x+1,z.y+1)
  | .west => (x,z.y+1)
  | .south => (x,z.y)
  | .east => (x+1,z.y)

def decode (m off : Nat) (z : Grid) : State :=
  ⟨corner z off z.h,z.h,fun p => Compression.colour m (dist m off z p)⟩

theorem initial (m off : Nat) : decode m off (start off) = blank := by
  have h : (fun p => Compression.colour m (dist m off (start off) p)) = (fun _ : Cell => 0) := by
    funext p
    have rows (j : Int) : row (start off) j = 0 := by simp [row,start,stack]
    simp only [dist,rows]
    have zero : read m 0 (p.1 + off + 1).toNat = m := by rw [read,form, Nat.zero_div, Nat.zero_mod]; exact Nat.zero_xor _
    rw [zero]
    simp [Compression.colour]
  simp only [decode,h,blank]
  simp [corner,start]

end TurmiteLean.Highways.SingleRight.KernelMachine
