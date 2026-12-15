import Counted

/-!
# A limit at every physical time and an obstruction to highways

Both error inequalities are stated in natural numbers, using truncated
subtraction. For positive m they give |8 A(t)/t − 1| ≤ 1/m eventually.
-/
namespace StripMotion
open StripGeometry

def OneEighth (w : Word) : Prop :=
  ∀ m : Nat, ∃ T : Nat, 0<T ∧ ∀ t,T≤t →
    m*(8*Area w t - t) ≤ t ∧ m*(t - 8*Area w t) ≤ t

def EventualTranslation (x : Path) : Prop :=
  ∃ q p : Nat, 0<p ∧ ∃ v : Cell, ∀ i,q≤i → x (i+p)=add (x i) v

theorem prefix_range (x : Path) (n : Nat) :
    ∃ M : Int, ∀ i,i<n → -M ≤ (x i).1 ∧ (x i).1 ≤ M := by
  induction n with
  | zero => exact ⟨0,by intros;omega⟩
  | succ n ih =>
    obtain ⟨m,h⟩:=ih
    refine ⟨m.natAbs+(x n).1.natAbs,?_⟩
    intro i lt
    by_cases eq : i=n
    · subst i;omega
    · have := h i (by omega)
      omega

theorem Frontiers.no_translation {x : Path} (edge : Frontiers x) :
    ¬EventualTranslation x := by
  rintro ⟨q,p,pos,v,rep⟩
  obtain ⟨m,early⟩ := prefix_range x (q+p)
  have bound (i : Nat) : (0≤v.1 → -m≤(x i).1) ∧ (v.1≤0 → (x i).1≤m) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases lt : i<q+p
      · have := early i lt
        omega
      · have prev := ih (i-p) (by omega)
        have eq:=rep (i-p) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at eq
        rw [eq]
        unfold add
        dsimp
        omega
  obtain ⟨i,j,h⟩:=edge m
  have := bound i
  have := bound j
  omega

namespace Certificate

theorem ticks_index (d : Nat) (hd : 128≤d) (t : Nat) :
    ∃ k, ticks d k ≤ t ∧ t < ticks d (k+1) := by
  induction t with
  | zero => exact ⟨0,by simp [ticks],by simp [ticks]⟩
  | succ t ih =>
    obtain ⟨k,lo,hi⟩:=ih
    by_cases h : t+1=ticks d (k+1)
    · exact ⟨k+1,by omega,by rw [ticks_next hd (k+1)];omega⟩
    · exact ⟨k,by omega,by omega⟩

theorem ticks_mono {d k n : Nat} (hd : 128≤d) (le : k≤n) : ticks d k≤ticks d n := by
  induction n with
  | zero => simp [show k=0 by omega]
  | succ n ih =>
    by_cases e : k=n+1
    · simp [e]
    · have := ih (by omega)
      rw [ticks_next hd]
      omega

theorem eighth {w : Word} {T B : Nat}
    (ht : 512319≤T ∧ T≤519304) (hb : 64769≤B ∧ B≤64772)
    (exactCount : ∀ k, Area w (T+ticks 16316 k)=B+2036*k+16*k*k) :
    OneEighth w := by
  intro m
  let d := 30000*m
  refine ⟨T+ticks 16316 d,by omega,?_⟩
  intro t after
  have high : 128≤16316 := by decide
  obtain ⟨k,lower,upper⟩ := ticks_index 16316 high (t-T)
  have large : d≤k := by
    apply Classical.byContradiction
    intro e
    have := ticks_mono high (show k+1≤d by omega)
    omega
  have earlier := area_mono w (show T+ticks 16316 k≤t by omega)
  have later := area_mono w (show t≤T+ticks 16316 (k+1) by omega)
  rw [exactCount] at earlier
  rw [exactCount] at later
  rw [ticks_next high] at upper
  simp only [ticks,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc,show 16316-128=16188 by decide] at earlier later lower upper
  have bound : m*(30000*(k+1)) ≤ t := by
    rw [←Nat.mul_assoc,Nat.mul_comm m 30000]
    apply Nat.le_trans (Nat.mul_le_mul_right (k+1) large)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  constructor
  · apply Nat.le_trans _ bound
    apply Nat.mul_le_mul_left
    omega
  · apply Nat.le_trans _ bound
    apply Nat.mul_le_mul_left
    omega

end Certificate
end StripMotion
#print axioms StripMotion.Frontiers.no_translation
#print axioms StripMotion.Certificate.eighth
