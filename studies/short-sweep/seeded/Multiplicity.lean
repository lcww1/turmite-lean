import Families
import DRealize

/-!
# Exponential multiplicity of distinct cyclic turn orders

The quantified witnesses are actual decision lists on palette-valued
starting grids. Each comes with exact translation, recurrent read colours
and a least positional period, even against eventual translations. Equality
after any cyclic shift forces equality of indices in the constructed set.
-/
namespace Diagonal
namespace Choice

theorem terminal {f : Policy} (ext : Extends f) {ls : List Layer} {n d : Nat}
    (cert : OK ls 1 (above row0) [] n d) :
    Physical f (3+n) (symbol row0 :: code ls) := by
  let F : Frame := ⟨0,0,0⟩
  have legal : F.left ≤ F.right := Int.le_refl _
  have upper := mark_block (n:=0) ext legal cert.1 (marked_nil _ _)
  rw [cert.2.1,List.append_nil] at upper
  exact finish_floor ext ground_ok ground_port ground_line upper

theorem zeroth {m : Nat} {f : Policy} (hm : 0<m) (ext : Extends f)
    (periodic : ∀ i, f i=f (i%m)) (p : Bool) :
    Many f m (168+offset p) 1 := by
  rw [show 168+offset p=3+(165+offset p) by omega]
  exact many_of_codes hm periodic (fun _ => symbol row0::code (short p))
    (fun _ => terminal ext (short_ok p)) (fun _ => rfl) (by intros; omega)

theorem first_order {m : Nat} {f : Policy} (hm : 0<m) (ext : Extends f)
    (periodic : ∀ i, f i=f (i%m)) (p : Bool) :
    Many f m (232+offset p) 4 := by
  rw [show 232+offset p=3+(229+offset p) by omega]
  apply many_of_codes (l:=nextDepth p+1) hm periodic
    (fun i => symbol row0::code (next p (four i)))
  · intro i
    exact terminal ext (next_ok p (four i))
  · intro i
    rw [List.length_cons,size_code (next_ok _ _)]
  · intro i j hi hj eq
    have h := next_inj _ _ _ (List.cons.inj eq).2
    exact recover h (by omega)

theorem count_small (k : Nat) : 4*small.options k 0=4^(2*k+2) := by
  rw [Middle.options_formula,Nat.pow_add,Nat.pow_mul]
  change 4*(4*(1*16^k))=16^k*16
  omega

theorem count_large (k : Nat) : 4*large.options k 0=4^(2*k+3) := by
  rw [Middle.options_formula,Nat.pow_add,Nat.pow_mul]
  change 4*(16*(1*16^k))=16^k*64
  omega

theorem series {m : Nat} {f : Policy} (hm : 0<m) (ext : Extends f)
    (periodic : ∀ i, f i=f (i%m)) (p : Bool) (n : Nat) :
    Many f m (168+offset p+64*n) (4^n) := by
  match n with
  | 0 => exact zeroth hm ext periodic p
  | 1 =>
    rw [show 168+offset p+64*1=232+offset p by omega]
    exact first_order hm ext periodic p
  | j+2 =>
    rcases Nat.mod_two_eq_zero_or_one j with e | e
    · have h := small.many hm ext periodic p (j/2)
      rw [count_small,show small.bill=40 by rfl,show 2*(j/2)+2=j+2 by omega,
          show 256+offset p+40+128*(j/2)=168+offset p+64*(j+2) by omega] at h
      exact h
    · have h := large.many hm ext periodic p (j/2)
      rw [count_large,show large.bill=104 by rfl,show 2*(j/2)+3=j+2 by omega,
          show 256+offset p+104+128*(j/2)=168+offset p+64*(j+2) by omega] at h
      exact h

end Choice

/-- A qualifying cyclic policy admits at least 4^n pairwise cyclically
inequivalent orders at each of the two least periods. -/
theorem multiplicity {m : Nat} {f : Policy} (hm : 0<m) (ext : Extends f)
    (periodic : ∀ i, f i=f (i%m)) (n : Nat) :
    Many f m (168+64*n) (4^n) ∧ Many f m (216+64*n) (4^n) :=
  ⟨Choice.series hm ext periodic false n,Choice.series hm ext periodic true n⟩

theorem seven_many (n : Nat) :
    Many word7 7 (168+64*n) (4^n) ∧ Many word7 7 (216+64*n) (4^n) :=
  multiplicity (by decide) fits7 (by intro i; simp [word7]) n

theorem eight_many (n : Nat) :
    Many word8 8 (168+64*n) (4^n) ∧ Many word8 8 (216+64*n) (4^n) :=
  multiplicity (by decide) fits8 (by intro i; simp [word8]) n

theorem nine_many (n : Nat) :
    Many word9 9 (168+64*n) (4^n) ∧ Many word9 9 (216+64*n) (4^n) :=
  multiplicity (by decide) fits9 (by intro i; simp [word9]) n

end Diagonal
#print axioms Diagonal.multiplicity
#print axioms Diagonal.seven_many
#print axioms Diagonal.eight_many
#print axioms Diagonal.nine_many
