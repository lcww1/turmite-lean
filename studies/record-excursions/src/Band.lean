module
public import Trigger
@[expose] public section
namespace Layer
open Ant Local
local instance : Clock := clock 1
set_option maxHeartbeats 150000

theorem level (T r : Nat) (seen : r ≤ record T) :
    ∃ t, t≤T ∧ New t ∧ R t=r := by
  induction T with
  | zero =>
    have z : record 0=0 := rfl
    exact ⟨0,by omega,fun i h => by omega,show R 0=r from (show 0=r by omega)⟩
  | succ T ih =>
    by_cases h : r≤record T
    · obtain ⟨t,u,v,w⟩ := ih h
      exact ⟨t,by omega,v,w⟩
    have g : R (T+1) ≤ norm (run T).p + 1 := by
      unfold R
      rw [run]
      simp only [step]
      cases out (run T) <;> simp only [go,norm] <;> omega
    have u := Ant.inside (t:=T) (T:=T) (Nat.le_refl _)
    rw [record] at seen
    change r ≤ max _ (R (T+1)) at seen
    have eq : R (T+1)=r := by omega
    refine ⟨T+1,Nat.le_refl _,?_,eq⟩
    intro j hj
    change norm (run j).p < R (T+1)
    have := Ant.inside (t:=j) (T:=T) (by omega)
    omega

theorem timeOrder (s t : Nat) (n : New t) (m : New s) (a : R s < R t) : s<t := by
  by_cases h : t<s
  · have e : R t < R s := m t h
    omega
  by_cases b : t=s
  · subst t;omega
  omega

def Miss (t : Nat) := 106497 < lossD t ∧ 67405 < lossC t ∧
  ∀ i, i ≤ 55 → counts t i ≤ H i

theorem stretch (T r : Nat) (seen : r ≤ Atlas.record "LLRRL" T)
    (ahead : 55+window T<r) :
    ∃ t, t≤T ∧ New t ∧ R t=r ∧ Miss t := by
  rw [literalMax] at seen
  obtain ⟨t,h,n,e⟩ := level T r seen
  have all (i : Nat) (u : i≤55) : counts t i ≤ H i := by
    apply Nat.le_of_not_gt
    intro g
    have := trigger t i T n h g
    omega
  refine ⟨t,h,n,e,?_,?_,all⟩
  · have := all 55 (by decide)
    have := supplier55 t (by omega)
    omega
  · have := all 22 (by decide)
    have := total22 t (by omega)
    omega

-- One success anywhere in each sufficiently large multiplicative interval suffices.
def Often (a b : Nat) := ∀ r, b<r → ∃ t, New t ∧ r≤R t ∧ R t≤a*r ∧ ¬Miss t

theorem sparse (a b : Nat) (hyp : Often a b) (T : Nat) :
    Atlas.record "LLRRL" T < a*(max b (55+window T)+1) := by
  let r := max b (55+window T)+1
  obtain ⟨t,n,h,k,p⟩ := hyp r (by unfold r;omega)
  apply Classical.byContradiction
  intro no
  have e : R t ≤ Atlas.record "LLRRL" T := by exact Nat.le_trans k (Nat.le_of_not_gt no)
  obtain ⟨u,_,m,eq,f⟩ := stretch T (R t) e (by unfold r at h;omega)
  have i : u=t := by
    by_cases d : t<u
    · have z : R t<R u := m t d
      omega
    by_cases d : u<t
    · have z : R u<R t := n u d
      omega
    omega
  exact p (i ▸ f)

-- A site which is not a new record can still force slow growth.
def J (j : Nat) := 80*(j*j)+6320*j+249690

def side (j : Nat) := (List.range (2*j+1)).map (fun (i : Nat) => (i:Int)-j)
def full (p : P) (j : Nat) := (side j).flatMap fun x => (side j).map fun y => (x+p.1,y+p.2)

theorem fullSize (p : P) (j : Nat) : (full p j).length=4*(j*j)+4*j+1 := by
  have helper (l : List Int) :
      (l.flatMap fun x => (side j).map fun y => (x+p.1,y+p.2)).length =
        l.length*(side j).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul]
      omega
  unfold full
  rw [helper]
  simp only [side,List.length_map,List.length_range,Nat.add_mul,Nat.mul_add,
    Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm j 2]
  omega

theorem fullCover (p q : P) (j : Nat) (a : ball p j q=true) : q ∈ full p j := by
  rw [ballSpec] at a
  have mem (x : Int) (l : -(j:Int)≤x) (h : x≤j) : x ∈ side j := by
    simp only [side,List.mem_map,List.mem_range]
    exact ⟨(x+j).toNat,by omega,by omega⟩
  simp only [full,List.mem_flatMap,List.mem_map]
  exact ⟨q.1-p.1,mem _ (by omega) (by omega),q.2-p.2,mem _ (by omega) (by omega),by simp⟩

theorem compare (a b c d x : Nat)
    (charge : 40*a ≤ 39*b+x) (polynomial : 40*c=39*d+x) :
    40*(a-c) ≤ 39*(b-d) := by omega

theorem jpoly (j : Nat) : 40*J j=39*J (j+1)+(80*(j*j)+80*j+90) := by
  unfold J
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  omega

theorem numeric (x y v b j : Nat)
    (k : 5*x ≤ 2*v + 2*(4*(j*j)+4*j+1))
    (g : x+b ≤ y)
    (z : 20*v ≤ 49*x+39*b+70) :
    40*(x-J j) ≤ 39*(y-J (j+1)) :=
  compare x y _ _ (80*(j*j)+80*j+90) (by omega) (jpoly j)

theorem absolute (p : P) (t j : Nat) (far : j+1 < norm p) :
    40*(C t p j-J j) ≤ 39*(C t p (j+1)-J (j+1)) := by
  have k := (cap t (ball p j) (full p j) (fun x _ b => fullCover _ _ _ b)).1
  rw [fullSize] at k
  change 5*C t p j ≤ _ at k
  have g := (ledger p j t).2
  have b := internal t p j far
  exact numeric _ _ _ _ j k g b

theorem far (p : P) (T i : Nat) (sep : i+window T<norm p) : C T p i≤J i := by
  let k := window T
  have b := power (fun j => C T p j-J j) i k (fun j _ h =>
    absolute p T j (Nat.lt_of_le_of_lt h sep))
  apply Nat.le_of_not_gt
  intro hit
  have v : 2^(T.log2+1)*39^k ≤ 40^k := by
    unfold k window
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left twentyEight _
  have w := Nat.mul_le_mul_right (39^k) (Nat.lt_log2_self (n:=T))
  have cap : C T p (i+k) ≤ T := by
    unfold C total
    apply Nat.le_trans (List.length_filter_le _ _)
    simp [raw]
  have y : 0 < 39^k := Nat.pow_pos (by decide)
  have z := Nat.mul_le_mul_left (40^k) (show 1 ≤ C T p i-J i by omega)
  have u := Nat.mul_le_mul_left (39^k) (show C T p (i+k)-J (i+k) ≤ T by omega)
  rw [Nat.mul_one] at z
  rw [Nat.succ_mul,Nat.mul_comm T] at w
  omega

theorem remote (p : P) (T : Nat) (sep : window T<norm p) : (run T).v p ≤ 624227 := by
  have e : ball p 0 = single p := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp only [ballSpec,single,decide_eq_true_eq,Prod.ext_iff]
    omega
  have f := far p T 0 (by omega)
  unfold C at f
  rw [e] at f
  have l := localClock p T
  have v : total (readsAt (single p)) T = (run T).v p := siteCount _ _
  rw [v] at l
  have c : pot 0=2 := by decide
  have j : J 0=249690 := by decide
  have h : pot ((run T).v p) ≤ 6 := by
    unfold pot
    have := (clock 1).bound ((run T).v p)
    split <;> omega
  omega
#print axioms timeOrder
#print axioms stretch
#print axioms sparse
#print axioms far
#print axioms remote
end Layer
