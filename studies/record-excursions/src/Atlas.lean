module
public import Std
@[expose] public section

/- Independent literal walker in Highway Atlas METHODS.md coordinates.
   Every symbol is stored modulo the *literal* length. The optional
   lookup is total, but the certified words all have valid L/R letters. -/
namespace Atlas
abbrev Point := Int × Int
inductive Heading | N | E | S | W deriving DecidableEq
open Heading
def turnL : Heading → Heading | N => W | W => S | S => E | E => N
def turnR : Heading → Heading | N => E | E => S | S => W | W => N
def advance (p : Point) : Heading → Point
 | N => (p.1,p.2+1)
 | E => (p.1+1,p.2)
 | S => (p.1,p.2-1)
 | W => (p.1-1,p.2)
structure State where
 p : Point
 d : Heading
 tape : Point → Nat
def step (w : String) (s : State) : State :=
 let i := s.tape s.p
 let d := if w.toList[i]? = some 'L' then turnL s.d else turnR s.d
 ⟨advance s.p d, d, fun q => if q = s.p then (i+1)%w.toList.length else s.tape q⟩
def run (w : String) : Nat → State
 | 0 => ⟨(0,0),N,fun _ => 0⟩
 | t+1 => step w (run w t)
def norm (p : Point) := max p.1.natAbs p.2.natAbs
def record (w : String) : Nat → Nat
 | 0 => 0
 | t+1 => max (record w t) (norm (run w (t+1)).p)
-- North-east corner of the square to the left of the incoming heading.
def ne (p : Point) : Heading → Point
 | N => p
 | W => (p.1+1,p.2)
 | S => (p.1+1,p.2+1)
 | E => (p.1,p.2+1)
def home (w : String) : Nat → Nat
 | 0 => 0
 | t+1 => home w t + if ne (run w t).p (run w t).d = (0,0) then 1 else 0

/-- Only positions figure in this test. No assumption on tape or heading. -/
def Highway (w : String) : Prop :=
 ∃ s p : Nat, 0 < p ∧ ∃ dx dy : Int, (dx ≠ 0 ∨ dy ≠ 0) ∧
   ∀ t ≥ s, (run w (t+p)).p = ((run w t).p.1+dx, (run w t).p.2+dy)

theorem inside {w : String} {t T : Nat} (h : t ≤ T) : norm (run w t).p ≤ record w T := by
 induction T with
 | zero => obtain rfl : t = 0 := (by omega); exact Nat.zero_le _
 | succ T ih =>
   rw [record]
   by_cases e : t = T+1
   · subst t; exact Nat.le_max_right _ _
   · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem square (k : Nat) (h : 4 ≤ k) : k*k ≤ 2^k := by
 induction k with
 | zero => omega
 | succ k ih =>
   by_cases hk : 4 ≤ k
   · specialize ih hk
     rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
     have := Nat.mul_le_mul_right k hk
     omega
   · have : k = 3 := by omega
     subst k; decide

theorem separation (x : Nat → Int) (s p n : Nat) (d : Int)
 (hd : d ≠ 0) (eq : ∀ t ≥ s, x (t+p) = x t + d) :
 n ≤ (x s).natAbs + (x (s+n*p)).natAbs := by
 have h (j : Nat) : (0 < d → x s + j ≤ x (s+j*p)) ∧
     (d < 0 → x (s+j*p) + j ≤ x s) := by
   induction j with
   | zero => simp
   | succ j ih =>
     rw [Nat.succ_mul, ← Nat.add_assoc, eq _ (by omega)]
     omega
 have := h n
 omega

theorem noDrift {w : String} (A B : Nat) (bound : ∀ T : Nat, 1 ≤ T →
    record w T ≤ A*T.log2+B) : ¬ Highway w := by
 rintro ⟨s,p,hp,dx,dy,hn,shift⟩
 let k := 1000+s+p+4*A+2*B
 let n := 2^k
 let T := s+n*p
 have lo : 1000*k ≤ n := Nat.le_trans (Nat.mul_le_mul_right k (by unfold k; omega))
   (square k (by unfold k; omega))
 have pos : 1 ≤ T := by
   have := Nat.mul_le_mul_left n hp
   unfold T; unfold k at lo; omega
 have big : T ≤ 2^(k+k) := by
   rw [Nat.pow_add]
   change s+n*p ≤ n*n
   have h : s+p ≤ n := by unfold k at lo; omega
   have a := Nat.mul_le_mul_left n h
   rw [Nat.mul_add] at a
   have b : s ≤ n*s := Nat.le_mul_of_pos_left _ (by unfold k at lo; omega)
   omega
 have ht : T.log2 ≤ k+k := by
   have a := Nat.le_trans (Nat.log2_self_le (by omega : T ≠ 0)) big
   have b := (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<2)))).mpr a
   rwa [Nat.log2_two_pow] at b
 have a := inside (w:=w) (show s ≤ T by unfold T; omega)
 have b := inside (w:=w) (Nat.le_refl T)
 have u := bound T pos
 unfold norm at a b
 have small : 2*record w T < n := by
   have a1 := Nat.mul_le_mul_left A ht
   rw [Nat.mul_add] at a1
   have a2 := Nat.mul_le_mul_right k (show 4*A+2*B+1 ≤ k by unfold k; omega)
   rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 4,Nat.mul_assoc 2,Nat.one_mul] at a2
   have a3 : k*k ≤ n := square k (by unfold k; omega)
   have a4 := Nat.le_mul_of_pos_right B (show 0 < k by unfold k; omega)
   omega
 rcases hn with h|h
 · have := separation (fun i => (run w i).p.1) s p n dx h
       (fun i hi => congrArg Prod.fst (shift i hi))
   change n ≤ ((run w s).p.1).natAbs + ((run w T).p.1).natAbs at this
   omega
 · have := separation (fun i => (run w i).p.2) s p n dy h
       (fun i hi => congrArg Prod.snd (shift i hi))
   change n ≤ ((run w s).p.2).natAbs + ((run w T).p.2).natAbs at this
   omega

theorem noHighway {w : String} (bound : ∀ T : Nat, 1 ≤ T →
    record w T ≤ 105*T.log2+150) : ¬ Highway w := noDrift 105 150 bound

#print axioms noDrift
#print axioms noHighway
end Atlas
