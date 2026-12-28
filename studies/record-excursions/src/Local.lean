module
public import Main
@[expose] public section
namespace Local
open Ant
set_option maxHeartbeats 4000000
@[instance_reducible] def clock (p : Nat) : Ant.Clock where
  label n := (p+n)%5
  bound _ := Nat.mod_lt _ (by decide)
  next n := by omega
  a n := (p+n)%5
  b n := ((p+n)+2)%5
  smallA n := by omega
  smallB n := by omega
  incA n := by omega
  incB n := by omega

local instance : Clock := clock 1

def span (d : Nat) := (List.range (2*(d+1))).map (fun (i : Nat) => (i:Int)-d)
def ball (p : P) (r : Nat) (f : P) := decide (
  p.1-r ≤ f.1 ∧ f.1 ≤ p.1+r ∧ p.2-r ≤ f.2 ∧ f.2 ≤ p.2+r)

theorem ballSpec (p : P) (r : Nat) (f : P) :
    ball p r f = true ↔
    p.1-r ≤ f.1 ∧ f.1 ≤ p.1+r ∧ p.2-r ≤ f.2 ∧ f.2 ≤ p.2+r :=
  ⟨of_decide_eq_true,decide_eq_true⟩

def mass (t : Nat) (p : P) (r : Nat) := timeIn (ball p r) (raw t)

def box (p : P) (r : Nat) : List P :=
  (span r).flatMap fun x => (span r).map fun y => (x+p.1,y+p.2)

theorem extent (p : P) (r : Nat) : (box p r).length = 4*((r+1)*(r+1)) := by
  have helper (l : List Int) :
      (l.flatMap fun x => (span r).map fun y => (x+p.1,y+p.2)).length =
        l.length*(span r).length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,Nat.add_mul,Nat.add_comm]
  unfold box
  rw [helper]
  simp only [span,List.length_map,List.length_range]
  rw [Nat.mul_mul_mul_comm]

theorem cover (p x : P) (r : Nat) (h : hit (ball p r) x = true) : x ∈ box p r := by
  have mem (y : Int) (l : -(r:Int) ≤ y) (u : y ≤ r+1) : y ∈ span r := by
    simp only [span,List.mem_map,List.mem_range]
    exact ⟨(y+r).toNat,by omega,by omega⟩
  simp only [box,List.mem_flatMap,List.mem_map]
  refine ⟨x.1-p.1,?_,x.2-p.2,?_,by simp⟩
  all_goals
    unfold hit ends at h
    split at h <;> simp only [ballSpec,nw,Bool.or_eq_true] at h <;> apply mem <;> omega

theorem adjacentReads (t : Nat) (p : P) (r : Nat) :
    total (readsAt (hit (ball p r))) t ≤ mass t p (r+1) := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have geom : hit (ball p r) (run t).p = true → ball p (r+1) (face t) = true := by
      intro k
      have i := incident (t+1) (tick t) (by rw [snoc]; simp)
      simp only [tick] at i
      unfold hit ends at k
      unfold ends at i
      rcases i with i|i <;> rw [i] <;> split <;> simp_all [ballSpec,nw] <;> omega
    unfold mass timeIn at *
    rw [add,snoc,List.filter_append,List.length_append]
    simp only [readsAt,tick,List.filter_cons,List.filter_nil]
    by_cases z : hit (ball p r) (run t).p = true
    · simp [z,geom z,ih]
    simp [z]; omega

theorem siteMass (t : Nat) (p : P) : (run t).v p ≤ mass t p 1 := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have geom : ball (run t).p 1 (face t) = true := by
      unfold face
      cases (run t).d <;> simp only [ballSpec,nw] <;> omega
    unfold mass timeIn at *
    rw [snoc,List.filter_append,List.length_append]
    have a : (run (t+1)).v p = (run t).v p + if p=(run t).p then 1 else 0 := rfl
    rw [a]
    by_cases e : p=(run t).p
    · subst p; simp [tick,geom,ih]
    simp only [ite_eq_right e]
    omega

theorem cap (t : Nat) (s : P → Bool) (ps : List P)
    (covering : ∀ x ∈ raw t, s x.site = true → x.site ∈ ps) :
    5*total (turns s) t ≤ 2*total (readsAt s) t+2*ps.length ∧
    2*total (turns s) t ≤ total (readsAt s) t := by
  induction ps generalizing s with
  | nil =>
    have z : (raw t).filter (turns s) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x h
      have u : s x.site = false := Bool.eq_false_iff.mpr (fun v => List.not_mem_nil (covering x h v))
      simp [turns,u]
    simp [total,z]
  | cons p ps ih =>
    have w := ih (withoutSite s p) (by
      intro x h e
      simp only [withoutSite,Bool.and_eq_true,decide_eq_true_eq] at e
      exact (List.mem_cons.mp (covering x h e.1)).resolve_left e.2)
    cases e : s p with
    | false =>
      have h : withoutSite s p = s := by
        funext q
        by_cases b : q=p <;> simp [withoutSite,b,e]
      rw [h] at w
      simp only [List.length_cons]
      omega
    | true =>
      rw [partitionSite _ _ e t turns (.inl rfl),partitionSite _ _ e t readsAt (.inr rfl)]
      have h := localClock p t
      have h0 : pot 0 = 2 := by decide
      have eq : total (readsAt (single p)) t = (run t).v p := siteCount _ _
      have hp : 4 ≤ (run t).v p + 2*pot ((run t).v p) := by
        generalize (run t).v p = n
        change 4 ≤ n+2*(2*((1+n)%5) - if (1+n)%5=4 then 5 else 0)
        split <;> omega
      simp only [List.length_cons]
      omega

theorem clockCost (s : P → Bool) (t : Nat) :
    cost s (raw t) = total (turns s) t := by
  induction t with
  | zero => rfl
  | succ m ih =>
    unfold cost at *
    rw [snoc,List.filter_append,List.length_append,ih,add]
    have a : phase (run m) < 5 := phaseBound _
    simp [turns,Debit.right,Debit.orig,tick]
    grind


end Local
