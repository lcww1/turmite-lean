module
public import Last
@[expose] public section
namespace Layer
open Ant Local
local instance : Clock := clock 1
set_option maxHeartbeats 350000
set_option maxRecDepth 12000

def H (j : Nat) := 40*(j*j)+3140*j+124090

theorem identity (j : Nat) :
    40*H j=39*H (j+1)+40*(j*j)+20*j+70 := by
  unfold H
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  omega

def counts (t : Nat) := C t (run t).p
def earlier (t : Nat) := D t (run t).p
def R (t : Nat) := norm (run t).p

theorem ratio (c d h k j : Nat)
    (pay : 40*c ≤ 39*d+40*(j*j)+20*j+70)
    (base : 40*h=39*k+40*(j*j)+20*j+70) :
    40*(c-h) ≤ 39*(d-k) := by omega

theorem power (f : Nat → Nat) (i k : Nat)
    (step : ∀ j, i≤j → j<i+k → 40*f j ≤ 39*f (j+1)) :
    40^k*f i ≤ 39^k*f (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have u := Nat.mul_le_mul_left 40 (ih (fun j lo hi => step j lo (by omega)))
    have v := Nat.mul_le_mul_left (39^k) (step (i+k) (by omega) (by omega))
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
    rw [Nat.mul_left_comm,Nat.mul_left_comm 40 (39^k)] at u
    exact Nat.le_trans u v

theorem propagate (t i k : Nat) (new : New t) (far : i+k<R t) :
    40^k*(counts t i-H i) ≤ 39^k*(counts t (i+k)-H (i+k)) :=
  power (fun j => counts t j-H j) i k (fun j _ h =>
    ratio _ _ _ _ j (grow t j new (Nat.lt_of_le_of_lt h far)) (identity j))

theorem twentyEight : 2*39^28 ≤ 40^28 := by decide +kernel
def window (T : Nat) := 28*(T.log2+1)

theorem trigger (t i T : Nat) (new : New t) (limit : t≤T) (hit : H i<counts t i) :
    R t ≤ i+window T := by
  apply Classical.byContradiction
  intro big
  let k := window T
  have b := propagate t i k new (by omega)
  have v : 2^(T.log2+1)*39^k ≤ 40^k := by
    unfold k window
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left twentyEight _
  have w := Nat.mul_le_mul_right (39^k) (Nat.lt_log2_self (n:=T))
  have cap : counts t (i+k) ≤ t := by
    unfold counts C total
    apply Nat.le_trans (List.length_filter_le _ _)
    simp [raw]
  have p := Nat.mul_le_mul_left (39^k) (show counts t (i+k)-H (i+k) ≤ T by omega)
  have y : 0 < 39^k := Nat.pow_pos (by decide)
  have z := Nat.mul_le_mul_left (40^k) (show 1 ≤ counts t i-H i by omega)
  rw [Nat.mul_one] at z
  rw [Nat.succ_mul,Nat.mul_comm T] at w
  omega

-- The charge for a failed comparison doubles or sextuples with its age.
def bill (f : Nat → Nat) (a b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => b*bill f a b k + (b*f (a+3*k)-f (a+3*(k+1)))

theorem cover (f : Nat → Nat) (a b k : Nat) :
    b^k*f a ≤ f (a+3*k) + bill f a b k := by
  induction k with
  | zero => simp [bill]
  | succ k ih =>
    have h := Nat.mul_le_mul_left b ih
    rw [Nat.mul_add] at h
    rw [Nat.pow_succ,Nat.mul_comm (b^k) b,Nat.mul_assoc,bill]
    omega

def lossD (t : Nat) := bill (earlier t) 4 2 17
def lossC (t : Nat) := bill (counts t) 1 6 7

theorem supplier55 (t : Nat) (large : 55<R t) (paid : lossD t ≤ 106497) :
    H 55 < counts t 55 := by
  have a : 4 ≤ earlier t 4 := (retained t _ _ rfl (show 4<R t by omega)).1
  have b : earlier t 55 ≤ counts t 55 := (retained t _ _ rfl large).2
  have v : 131072*earlier t 4 ≤ earlier t 55+lossD t := cover (earlier t) 4 2 17
  have h : H 55=417790 := by decide +kernel
  omega

theorem total22 (t : Nat) (large : 22<R t) (paid : lossC t ≤ 67405) :
    H 22 < counts t 22 := by
  have a : 1 ≤ counts t 1 := by
    have w := retained t 1 _ rfl (show 1<R t by omega)
    exact Nat.le_trans w.1 w.2
  have v : 279936*counts t 1 ≤ counts t 22+lossC t := cover (counts t) 1 6 7
  have h : H 22=212530 := by decide +kernel
  omega

theorem firstRecord (T : Nat) : ∃ t, t ≤ T ∧ New t ∧ record T=R t := by
  induction T with
  | zero => exact ⟨0,Nat.le_refl _,fun i h => by omega,rfl⟩
  | succ T ih =>
    obtain ⟨t,h,n,e⟩ := ih
    rw [record]
    by_cases a : norm (run (T+1)).p ≤ record T
    · exact ⟨t,by omega,n,(Nat.max_eq_left a).trans e⟩
    exact ⟨T+1,Nat.le_refl _,fun i q => Nat.lt_of_le_of_lt
      (Ant.inside (T:=T) (by omega)) (by omega), Nat.max_eq_right (by omega)⟩

-- A hypothetical large record has to evade both finite tests, at its actual first time.
theorem obstruction (T : Nat) (big : 55+window T < Atlas.record "LLRRL" T) :
    ∃ t, t≤T ∧ New t ∧ R t=Atlas.record "LLRRL" T ∧
      106497<lossD t ∧ 67405<lossC t ∧
      (∀ i, i+window T<R t → counts t i ≤ H i) := by
  rw [literalMax] at *
  obtain ⟨t,h,n,e⟩ := firstRecord T
  have cap (i : Nat) (f : i+window T<R t) : counts t i ≤ H i := by
    apply Nat.le_of_not_gt
    intro g
    have := trigger t i T n h g
    omega
  refine ⟨t,h,n,e.symm,?_,?_,cap⟩
  · have a := cap 55 (by omega)
    have b := supplier55 t (by omega)
    omega
  · have a := cap 22 (by omega)
    have b := total22 t (by omega)
    omega

theorem sufficient (hyp : ∀ t, New t → 55<R t → lossD t≤106497 ∨ lossC t≤67405)
    (T : Nat) : Atlas.record "LLRRL" T ≤ 55+window T := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨t,_,n,e,d,c,_⟩ := obstruction T big
  have := hyp t n (by omega)
  omega

#print axioms twentyEight
#print axioms trigger
#print axioms supplier55
#print axioms total22
#print axioms obstruction
#print axioms sufficient
end Layer
