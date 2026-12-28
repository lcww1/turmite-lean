module
public import Plane
@[expose] public section


/- Each diagonal has a guaranteed passage to a higher neighbour on
   one turn type. Age accounts for the run of intervening turns.
   Credit accounts for arrival from above, including the final head. -/

namespace Ant
variable [c : Clock]
open Dir
def up (q p : P) := p = go q E ∨ p = go q S
instance (q p : P) : Decidable (up q p) := by unfold up; infer_instance
def incoming : Dir → Nat | N | W => 1 | _ => 0
def credit (q : P) (w : World) :=
 if w.p = q then incoming w.d else 0
-- The clock has two bounded counters. A nonpaying visit increments
-- the appropriate one, so each unit of neighbour traffic buys at most
-- sixteen visits. The last head may have arrived but not yet departed.
def age (q : P) (n : Nat) := if diag q % 2 = 0 then c.a n else c.b n
theorem age_lt (q : P) (n : Nat) : age q n < 16 := by
 unfold age; split; exact c.smallA _; exact c.smallB _
def need (q : P) (w : World) := w.v q + 16 * credit q w
def supply (q : P) (w : World) := 32*(w.v (go q E)+w.v (go q S))+16 +
 (if up q w.p then 16 else 0) + age q (w.v q)

theorem pass (t : Nat) :
 1 + age (run t).p ((run t).v (run t).p) ≤
 age (run t).p ((run t).v (run t).p+1) + 16 * incoming (run t).d +
 (if up (run t).p (step (run t)).p then 16 else 0) := by
 have a := c.incA ((run t).v (run t).p)
 have b := c.incB ((run t).v (run t).p)
 have d := c.smallA ((run t).v (run t).p)
 have e := c.smallB ((run t).v (run t).p)
 unfold age
 rw [color]
 change _ ≤ _ + (if up (run t).p (go (run t).p (out (run t))) then 16 else 0)
 unfold out phase
 by_cases h : c.label ((run t).v (run t).p) < 3 <;> cases (run t).d <;>
   simp [h,axis,incoming,left,right,up] <;> omega

theorem traffic (q : P) (t : Nat) : need q (run t) ≤ supply q (run t) := by
 induction t with
 | zero =>
   simp [need,supply,credit,run,incoming]
   grind
 | succ t ih =>
   rw [run]
   have a := pass t
   generalize run t = w at *
   have b : (step w).p = q → incoming (step w).d = 1 → up q w.p := by
     intro e
     subst q
     change incoming (out w) = 1 → up (go w.p (out w)) w.p
     cases out w <;> simp [incoming,up,go]
   have c : incoming (step w).d ≤ 1 := by cases (step w).d <;> decide
   have d : (step w).p ≠ w.p := by
     change go w.p (out w) ≠ w.p
     cases out w <;> simp [go,Prod.ext_iff] <;> omega
   unfold need supply credit at *
   have hv (x : P) : (step w).v x = w.v x + if x = w.p then 1 else 0 := rfl
   simp only [hv]
   by_cases eq : w.p = q
   · subst q
     have no : ¬ up w.p w.p := by simp [up,go,Prod.ext_iff]; omega
     simp [d,no] at ih ⊢
     omega
   · have h : up q w.p → go q E = w.p ∨ go q S = w.p := by unfold up; grind
     rw [ite_eq_right (Ne.symm eq)]
     grind

theorem outside (q : P) (t : Nat) (h : record t < norm q) : (run t).v q = 0 := by
 induction t with
 | zero => rfl
 | succ t ih =>
   have e : q ≠ (run t).p := by
     intro eq
     subst q
     exact Nat.not_le.mpr h (inside (by omega))
   rw [record] at h
   change (run t).v q + (if q = (run t).p then 1 else 0) = 0
   simp [e,ih (by omega)]

theorem visits (t n : Nat) (q : P) (h : 2*(record t : Int) < diag q + n) :
    (run t).v q + 1 ≤ 64^n := by
 induction n generalizing q with
 | zero =>
   rw [outside q t (by unfold diag at h; unfold norm; omega)]
   decide
 | succ n ih =>
   have e := ih (go q E) (by simp [diag,go] at *; omega)
   have s := ih (go q S) (by simp [diag,go] at *; omega)
   have u := age_lt q ((run t).v q)
   have a := traffic q t
   unfold need supply at a
   rw [Nat.pow_succ]
   split at a <;> omega

def line (r : Nat) := (List.range (2*r+1)).map fun (i : Nat) => (i : Int)-r
def box (r : Nat) := (line r).flatMap fun i => (line r).map fun j => (i,j)
omit c in
theorem covers (r : Nat) (q : P) (h : norm q ≤ r) : q ∈ box r := by
 have mem (x : Int) (a : x.natAbs ≤ r) : x ∈ line r := by
   simp [line]
   exact ⟨(x+r).toNat,by omega,by omega⟩
 unfold norm at h
 exact List.mem_flatMap.mpr ⟨q.1,mem _ (by omega),List.mem_map.mpr ⟨q.2,mem _ (by omega),rfl⟩⟩

def mass (v : P → Nat) (l : List P) := (l.map v).sum
theorem count (l : List P) (t : Nat) (h : ∀ i, i < t → (run i).p ∈ l) :
 t ≤ mass (run t).v l := by
 induction t with
 | zero => exact Nat.zero_le _
 | succ t ih =>
   specialize ih (fun i a => h i (by omega))
   have aux (xs : List P) : mass (run t).v xs + (if (run t).p ∈ xs then 1 else 0) ≤
       mass (run (t+1)).v xs := by
     induction xs with
     | nil => simp [mass]
     | cons x xs hi =>
       simp only [mass,List.map_cons,List.sum_cons,List.mem_cons] at hi ⊢
       rw [show (run (t+1)).v x = (run t).v x + if x = (run t).p then 1 else 0 from rfl]
       grind
   have a := aux l
   rw [ite_eq_left (h t (by omega))] at a
   omega

theorem lower (t : Nat) :
 t ≤ (2*record t+1)*(2*record t+1)*64^(4*record t+1) := by
 let r := record t
 have bound (xs : List P) : mass (run t).v xs ≤ xs.length * 64^(4*r+1) := by
   induction xs with
   | nil => simp [mass]
   | cons x xs ih =>
     have a : (run t).v x ≤ 64^(4*r+1) := by
       by_cases b : r < norm x
       · rw [outside x t b]; exact Nat.zero_le _
       · have j := visits t (4*r+1) x (by unfold norm at b; unfold diag; dsimp [r] at *; omega)
         omega
     simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
     rw [Nat.succ_mul xs.length]
     omega
 have len (xs : List Int) : (xs.flatMap fun i => (line r).map fun j => (i,j)).length =
     xs.length * (2*r+1) := by
   induction xs with
   | nil => simp
   | cons x xs ih =>
     rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul xs.length,Nat.add_comm]
     simp [line]
 have a := Nat.le_trans (count (box r) t (fun i h => covers _ _ (inside (by omega)))) (bound _)
 unfold box at a
 rw [len] at a
 simpa [line,r] using a
#print axioms lower
end Ant
