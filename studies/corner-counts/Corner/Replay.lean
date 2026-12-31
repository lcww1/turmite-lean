import Corner.Catalogue
namespace TurmiteLean.EvenDilation.Corner
open TurmiteLean.Highways
set_option maxHeartbeats 2000000

/-! A checked base replay. Each symbol uses three bits. The unbounded board
is zero outside a 32 by 32 window. A write outside the window invalidates
the entire computation. The mask only gains a bit at a home return. -/

def inside (x : Cell) : Prop :=
  -16 ≤ x.1 ∧ x.1 < 16 ∧ -16 ≤ x.2 ∧ x.2 < 16
instance (x : Cell) : Decidable (inside x) := by unfold inside; infer_instance
def slot (x : Cell) : Nat := (x.1+16).toNat + 32*(x.2+16).toNat
def get3 (z i : Nat) := (z >>> (3*i)) % 8
def put3 (z i v : Nat) := z ^^^ ((get3 z i ^^^ v) <<< (3*i))
def decode (z : Nat) (x : Cell) := if inside x then get3 z (slot x) else 0

def stamp (i j x y : Nat) := ((i*8+j)*4+x)*4+y
def stampOf (n i j u v : Nat) := stamp i j ((u+n-i)%n) ((v+n-j)%n)

structure Tape where
  pos : Cell
  dir : Side
  bits : Nat
  i : Nat
  j : Nat
  mask : Nat
  ok : Bool
  deriving Repr, DecidableEq

def zero : Tape := ⟨(0,0),.north,0,0,0,0,true⟩
def doubled (w : Word) : Word := dilate w 2 (by decide)
def advance (w : Word) (z : Tape) : Tape :=
  let n := (doubled w).turns.length
  let s := get3 z.bits (slot z.pos)
  let h := Parity.turn (letter (doubled w) s) z.dir
  let p := neighbour z.pos h
  let zs := put3 z.bits (slot z.pos) ((s+1)%n)
  let ok := z.ok && decide (inside z.pos)
  if (p,h) = home then
    let i := get3 zs (slot a)
    let j := get3 zs (slot b)
    ⟨p,h,zs,i,j,z.mask ||| 2^(stampOf n z.i z.j i j),ok⟩
  else ⟨p,h,zs,z.i,z.j,z.mask,ok⟩

def march (w : Word) (z : Tape) : Nat → Tape
  | 0 => z
  | t+1 => advance w (march w z t)

def sample (z : Tape) : State := ⟨z.pos,z.dir,decode z.bits⟩

theorem getPut (z i j v : Nat) (hv : v < 8) :
    get3 (put3 z i v) j = if j = i then v else get3 z j := by
  apply Nat.eq_of_testBit_eq
  intro l
  change v < 2^3 at hv
  have hi : ∀ t, 3 ≤ t → v.testBit t = false :=
    fun t ht => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
      (Nat.pow_le_pow_right (by decide) ht))
  simp only [get3,put3, show (8:Nat)=2^3 by decide,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases H : j = i
  · subst j; rw [ite_eq_left rfl]
    by_cases hl : l < 3
    · simp [hl,show 3*i+l ≥ 3*i by omega]
    · simp [hl,hi l (by omega)]
  · rw [ite_eq_right H]
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    by_cases hl : l < 3
    · by_cases ij : i < j
      · have h : 3 ≤ 3*j+l-3*i := by omega
        simp [hi _ h, Nat.not_lt.mpr h]
      · simp [show ¬ 3*j+l ≥ 3*i by omega]
    · simp [hl]

theorem slot_eq {x y : Cell} (hx : inside x) (hy : inside y) :
    slot y = slot x ↔ y = x := by
  rcases x with ⟨u,v⟩; rcases y with ⟨s,t⟩
  simp only [inside,slot,Prod.mk.injEq] at *
  omega

theorem decode_put (z : Nat) {x : Cell} (hx : inside x) {v : Nat} (hv : v < 8) (y : Cell) :
    decode (put3 z (slot x) v) y = if y = x then v else decode z y := by
  by_cases hy : inside y
  · simp [decode,hy,getPut _ _ _ _ hv,slot_eq hx hy]
  · have ne : y ≠ x := by intro e; subst y; contradiction
    simp [ne,decode,hy]

theorem startSample : sample zero = blank := by
  have e : decode 0 = fun _ => 0 := by
    funext x; simp [decode,get3,Nat.zero_shiftRight]
  simp [sample,zero,e,blank]

theorem okStep (w : Word) (z : Tape) (h : (advance w z).ok = true) :
    z.ok = true ∧ inside z.pos := by
  unfold advance at h; dsimp only at h
  split at h <;> simpa using h

theorem stepSample (w : Word) (size : (doubled w).turns.length ≤ 8)
    (z : Tape) (hx : inside z.pos) :
    sample (advance w z) = step (doubled w) (sample z) := by
  have pos := length_pos (doubled w)
  have hv : (get3 z.bits (slot z.pos) + 1) % (doubled w).turns.length < 8 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) size
  have R : (sample z).read = get3 z.bits (slot z.pos) := by
    simp [State.read,sample,decode,hx]
  unfold advance step; dsimp only; rw [R]
  split <;> simp only [sample,letter,funext (decode_put z.bits hx hv)] <;> rfl

end TurmiteLean.EvenDilation.Corner

