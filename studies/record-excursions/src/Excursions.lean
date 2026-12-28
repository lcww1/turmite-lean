module
public import Band
@[expose] public section
namespace Excursions
open Ant Local Layer
local instance : Clock := clock 1
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

-- 'bank' is the site record at the most recent visit to the closed face disk of radius r.
def bank (r : Nat) : Nat → Nat
 | 0 => 0
 | t+1 => if dist (t+1) ≤ r then record (t+1) else bank r t
def gains (r : Nat) : Nat → Nat
 | 0 => 0
 | t+1 => gains r t + if bank r t < bank r (t+1) then 1 else 0

theorem bankBound (r t : Nat) : bank r t ≤ record t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [bank]; split <;> simp only [record] <;> omega

def band (w : Nat) (p : P) := decide (w+1 ≤ norm p ∧ norm p ≤ 3*w+1)
theorem spec (w : Nat) (p : P) : band w p=true ↔ w+1 ≤ norm p ∧ norm p ≤ 3*w+1 :=
  ⟨of_decide_eq_true,decide_eq_true⟩
def travel (w t : Nat) := total (turns (band w)) t
def pos (w t : Nat) := min (2*w) (dist t - (w+1))
theorem segment (w t : Nat) :
    pos w t + travel w t ≤ pos w (t+1) + travel w (t+1) ∧
    pos w (t+1) + travel w t ≤ pos w t + travel w (t+1) := by
  have a := adjacent t
  have b : dist t ≤ dist (t+1)+1 ∧
      dist t ≤ norm (run t).p + 1 ∧ dist (t+1) ≤ norm (run t).p + 1 ∧
      norm (run t).p ≤ dist t + 1 ∧ norm (run t).p ≤ dist (t+1) + 1 := by
    unfold dist face norm
    rw [run]
    simp only [step,out]
    split <;> cases (run t).d <;> simp [left,right,go,nw] <;> omega
  unfold travel pos
  rw [add]
  by_cases z : 3 ≤ phase (run t)
  · simp only [turns,tick,z,decide_true,Bool.and_true,spec]
    split <;> omega
  · have u : dist (t+1)=dist t := congrArg norm (same t (by omega))
    simp [turns,tick,z,u]

-- The outward part is saved until the first large record of the excursion.
-- From that moment the same account charges the inward part.
def credit (r w t : Nat) :=
  if bank r t < record t ∧ 3*w+2 ≤ record t then 4*w-pos w t else pos w t

theorem account (r w t : Nat) (small : r ≤ w+1) :
    4*w*gains r t + credit r w t ≤ travel w t + 4*w*min (bank r t) (3*w+1) := by
  induction t with
  | zero =>
    have e : dist 0=0 := rfl
    simp [gains,bank,record,credit,pos,e]
  | succ t ih =>
    have ab := segment w t
    have bb := bankBound r t
    have h : record (t+1) = max (record t) (norm (run (t+1)).p) := rfl
    have b : norm (run (t+1)).p ≤ dist (t+1)+1 := corner _
    have lo : pos w t ≤ 2*w := Nat.min_le_left _ _
    have next : pos w (t+1) ≤ 2*w := Nat.min_le_left _ _
    have home : dist (t+1) ≤ r → pos w (t+1)=0 := by simp [pos]; omega
    have high : 3*w+2 ≤ norm (run (t+1)).p → pos w (t+1)=2*w := by
      unfold pos; omega
    have mb : bank r t ≤ bank r (t+1) := by rw [bank];split <;> omega
    have inc := Nat.mul_le_mul_left (4*w) (show min (bank r t) (3*w+1) ≤ min (bank r (t+1)) (3*w+1) by omega)
    have extra (e : bank r t < bank r (t+1)) (z : bank r t < 3*w+1) :
        4*w*min (bank r t) (3*w+1) + 4*w ≤ 4*w*min (bank r (t+1)) (3*w+1) := by
      have v := Nat.mul_le_mul_left (4*w) (show min (bank r t) (3*w+1)+1 ≤ min (bank r (t+1)) (3*w+1) by omega)
      rwa [Nat.mul_succ] at v
    rw [gains,Nat.mul_add]
    have e := show bank r (t+1) = if dist (t+1) ≤ r then record (t+1) else bank r t from rfl
    by_cases h1 : dist (t+1) ≤ r
    · rw [ite_eq_left h1] at e
      have k := home h1
      by_cases v : bank r t < bank r (t+1)
      · rw [ite_eq_left v,Nat.mul_one]
        by_cases z : bank r t < 3*w+1
        · have := extra v z
          unfold credit at *
          split at ih <;> split <;> omega
        · unfold credit at *
          split at ih <;> split <;> omega
      · rw [ite_eq_right v,Nat.mul_zero]
        unfold credit at *
        split at ih <;> split <;> omega
    · rw [ite_eq_right h1] at e
      rw [ite_eq_right (by omega : ¬ bank r t < bank r (t+1)),Nat.mul_zero]
      unfold credit at *
      by_cases hi : 3*w+2 ≤ norm (run (t+1)).p
      · have := high hi
        split at ih <;> split <;> omega
      · split at ih <;> split <;> omega

def centres (w : Nat) : List P :=
  let m : Int := 2*(w:Int)+1
  [(-m,-m),(-m,0),(-m,m),(0,-m),(0,m),(m,-m),(m,0),(m,m)]

theorem tile (w : Nat) (p : P) (h : band w p = true) :
    ∃ q ∈ centres w, ball q w p = true := by
  let m : Int := 2*(w:Int)+1
  have cover (a : Int) (u : a.natAbs ≤ 3*w+1) :
      ∃ x : Int, (x= -m ∨ x=0 ∨ x=m) ∧ x-w ≤ a ∧ a ≤ x+w := by
    unfold m
    by_cases b : a < -(w:Int)
    · exact ⟨-(2*(w:Int)+1),by omega⟩
    by_cases c : (w:Int)<a
    · exact ⟨2*(w:Int)+1,by omega⟩
    exact ⟨0,by omega⟩
  rw [spec] at h
  unfold norm at h
  obtain ⟨x,hx,a,b⟩ := cover p.1 (by omega)
  obtain ⟨y,hy,c,d⟩ := cover p.2 (by omega)
  refine ⟨(x,y),?_,(ballSpec _ _ _).mpr ⟨a,b,c,d⟩⟩
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | solve | simp [centres,m] | omega

theorem coverCost (w t : Nat) : travel w t ≤ ((centres w).map (fun p => C t p w)).sum := by
  have aux (ps : List P) (a : P → Bool) (cov : ∀ p, a p=true → ∃ q ∈ ps, ball q w p=true) :
      total (turns a) t ≤ (ps.map (fun p => C t p w)).sum := by
    induction ps generalizing a with
    | nil =>
      have emp : ∀ p, a p=false := by
        intro p;cases e : a p
        · rfl
        · obtain ⟨q,h,_⟩ := cov p e;contradiction
      have eq : (raw t).filter (turns a) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x _;simp [turns,emp]
      simp [total,eq]
    | cons p ps ih =>
      let b := fun q => a q && !(ball p w q)
      have sub := ih b (by
        intro q h
        simp only [b,Bool.and_eq_true] at h
        obtain ⟨x,l,f⟩ := cov q h.1
        rcases List.mem_cons.mp l with rfl|r
        · simp [f] at h
        exact ⟨x,r,f⟩)
      have splitCost (i : Nat) : total (turns a) i ≤ C i p w + total (turns b) i := by
        unfold C
        induction i with
        | zero => simp [total,raw]
        | succ i hi =>
          rw [add,add,add]
          unfold b at *
          by_cases sw : 3 ≤ phase (run i) <;> cases e : a (run i).p <;> cases k : ball p w (run i).p <;>
            simp [turns,tick,e,k,sw] <;> omega
      simp only [List.map_cons,List.sum_cons]
      exact Nat.le_trans (splitCost t) (Nat.add_le_add (Nat.le_refl _) sub)
  exact aux _ _ (tile w)

theorem upper (T w : Nat) (big : window T ≤ w) : travel w T ≤ 8*J w := by
  apply Nat.le_trans (coverCost _ _)
  have u (ps : List P) (a : ∀ p ∈ ps, w+window T < norm p) :
      (ps.map (fun p => C T p w)).sum ≤ ps.length*J w := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have e := far p T w (a p (by simp))
      have z := ih (fun q h => a q (by simp [h]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega
  have h : (centres w).length=8 := rfl
  rw [←h]
  apply u
  intro p hp
  simp only [centres,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold norm <;> simp only <;> omega

def blocks (r T : Nat) := gains r T + if bank r T < record T then 1 else 0

theorem budget (r T w : Nat) (big : window T ≤ w) (small : r ≤ w+1) :
    4*w*blocks r T ≤ 4*w*(3*w+2) + 8*J w := by
  have a := account r w T small
  have b := upper T w big
  have c := Nat.mul_le_mul_left (4*w) (Nat.min_le_right (bank r T) (3*w+1))
  rw [blocks,Nat.mul_add,Nat.mul_succ (4*w) (3*w+1)]
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem simple (r T w : Nat) (big : window T ≤ w) (small : r ≤ w+1) (n : 84 ≤ w) :
    blocks r T ≤ 163*w+18587 := by
  have a := budget r T w big small
  apply Nat.le_of_not_gt
  intro h
  have b := Nat.mul_le_mul_left (4*w) (show 163*w+18588 ≤ blocks r T by omega)
  unfold J at a
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm w 163,Nat.mul_left_comm w 3,
     Nat.mul_comm w 18588,Nat.mul_comm w 2] at a b
  omega

theorem logarithmic (r T : Nat) :
    blocks r T ≤ 163*max (window T+56) r+18587 := by
  apply simple <;> unfold window <;> omega

theorem homeBound (T : Nat) :
    blocks 0 T ≤ 4564*(T.log2+1)+27715 := by
  have b := logarithmic 0 T
  unfold window at b
  omega

theorem average (a b T : Nat) (supply : record T ≤ a*blocks 0 T + b) :
    Atlas.record "LLRRL" T ≤ a*(4564*(T.log2+1)+27715)+b := by
  rw [literalMax]
  exact Nat.le_trans supply (Nat.add_le_add (Nat.mul_le_mul_left a (homeBound T)) (Nat.le_refl _))

-- A positive density of returns only into a small fixed fraction of the
-- attained radius suffices. No assumption of returns to the origin is needed.
theorem fractional (a b T r : Nat)
    (small : 326*a*r ≤ record T)
    (supply : record T ≤ a*blocks r T + b) :
    Atlas.record "LLRRL" T ≤ a*(4564*(T.log2+1)+37174)+2*b := by
  rw [literalMax]
  have h := logarithmic r T
  by_cases l : r ≤ window T+56
  · rw [Nat.max_eq_left l] at h
    unfold window at h
    have u : blocks r T ≤ 4564*(T.log2+1)+37174 := by omega
    have v := Nat.mul_le_mul_left a u
    omega
  · rw [Nat.max_eq_right (by omega)] at h
    have v := Nat.mul_le_mul_left a h
    rw [Nat.mul_add,Nat.mul_left_comm a 163] at v
    rw [Nat.mul_assoc] at small
    rw [Nat.mul_add]
    rw [Nat.mul_comm a 37174]
    rw [Nat.mul_comm a 18587] at v
    omega

-- Keep just the gains above the first a levels of each block.
def closedLoss (r a : Nat) : Nat → Nat
 | 0 => 0
 | t+1 => closedLoss r a t + (bank r (t+1) - bank r t - a)
def excess (r a T : Nat) :=
  closedLoss r a T + (record T - bank r T - a)

theorem truncate (r a T : Nat) : record T ≤ a*blocks r T + excess r a T := by
  have done (t : Nat) : bank r t ≤ a*gains r t + closedLoss r a t := by
    induction t with
    | zero => simp [bank]
    | succ t ih =>
      rw [closedLoss,gains,Nat.mul_add]
      split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega
  have u := done T
  rw [excess,blocks,Nat.mul_add]
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

-- Even a bound on the proportion of late records is sufficient.
theorem proportion (r a b T : Nat) (small : 652*a*r ≤ record T)
    (limited : 2*excess r a T ≤ record T + b) :
    Atlas.record "LLRRL" T ≤ 2*a*(4564*(T.log2+1)+37174)+2*b := by
  have h := truncate r a T
  apply fractional (2*a) b T r
  · rw [← Nat.mul_assoc 326 2];exact small
  · rw [Nat.mul_assoc];omega

theorem obstruction (r a T : Nat) (small : 652*a*r ≤ record T)
    (large : 2*a*(4564*(T.log2+1)+37174) < Atlas.record "LLRRL" T) :
    record T < 2*excess r a T := by
  apply Nat.lt_of_not_ge
  intro h
  have := proportion r a 0 T small (by omega)
  omega

-- Abstract debt rule for the finite chronological calculation.
-- Each unresolved label requires a distinct future transfer.
theorem outstanding {d l future : Nat} (due : l ≤ future)
    (budget : d + future ≤ 6) : d+l ≤ 6 := by omega
theorem saturated {d l k l' future : Nat} (full : 6 ≤ d+l)
    (remove : l+1 ≤ l'+k) (debt : l' ≤ future) (budget : d+k+future ≤ 6) : False := by
  omega

#print axioms truncate
#print axioms proportion
#print axioms obstruction
#print axioms outstanding
#print axioms saturated

#print axioms segment
#print axioms account
#print axioms tile
#print axioms upper
#print axioms budget
#print axioms logarithmic
#print axioms homeBound
#print axioms average
#print axioms fractional
end Excursions
