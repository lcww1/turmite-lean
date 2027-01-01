import Core
namespace Five
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def trace (i : Nat) : List Event → List (Nat × Bool)
  | [] => []
  | u::us =>
    if u.i = i then (u.t,u.inside)::trace i us else trace i us

def points (w : Weights) : List (Nat × Bool) → Nat
  | [] => 0
  | (t,b)::us => credit w t b + points w us

theorem splitScore {f s h} (a : History f s h) :
    score f h = f.factors[0]! * points f.weights[0]! (trace 0 h) + f.factors[1]! * points f.weights[1]! (trace 1 h) +
                f.factors[2]! * points f.weights[2]! (trace 2 h) + f.factors[3]! * points f.weights[3]! (trace 3 h) := by
  induction a with
  | done => simp [trace,points,score]
  | @step s i h hi _ _ ih =>
    change weight f (event s i) + score f h = _
    rw [ih]
    have cases4 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases4 with h|h|h|h <;> subst i <;>
      simp [weight,event,trace,points,Nat.mul_add] <;> omega

theorem blank (u) : points [] u = 0 := by
  induction u with
  | nil => rfl
  | cons t _ ih => cases t; simp [points,credit,List.getD,ih]

-- This statement certifies the actual ranks, even at corners that we don't match.
inductive Numbered : Nat → List (Nat × Bool) → Nat → Prop
  | nil (t) : Numbered t [] t
  | next {t z w n} : Numbered (t+1) w n → Numbered t ((t,z)::w) n

theorem numbered {f T n} (ok : Part f T n 0 n) {s h} (leg : History f s h)
    (j : Nat) (hj : j < n) (he : key (T j) = s) (k : Nat) (hk : k < 4) :
    Numbered (event s k).t (trace k h) (event f.finalKey k).t := by
  induction leg generalizing j with
  | done => exact .nil _
  | @step s i h hi hv _ ih =>
    have z := ok j (Nat.zero_le _) hj
    simp only [test,Bool.and_eq_true,List.all_eq_true] at z
    have p := z.2 i (List.mem_range.mpr hi)
    simp only [edge,he,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at p
    obtain ⟨⟨⟨a,b⟩,c⟩,_⟩ := p.resolve_left hv
    have u := ih _ a b
    have m := List.all_eq_true.mp c k (List.mem_range.mpr hk)
    have e := beq_iff_eq.mp m
    rw [e] at u
    by_cases r : i = k
    · subst i
      simp only [ite_true] at u
      simp only [trace,event,ite_true]
      exact .next u
    · simp only [r,ite_false,Nat.add_zero] at u
      simp only [trace,event,r,ite_false]
      exact u


abbrev Bits := List (Nat × Bool)
def hit (u : Bits) (t : Nat) := if (u.map Prod.snd).getD t false then 1 else 0
def miss (u : Bits) (t : Nat) := if (u.map Prod.snd).getD t false then 0 else 1

theorem total (u t) : hit u t + miss u t = 1 := by
  unfold hit miss
  split <;> decide

theorem bitSplit (w : Weights) (t : Nat) (z : Bool) :
    credit w t z = (w.getD t (0,0)).1 * (if z then 1 else 0) +
      (w.getD t (0,0)).2 * (if z then 0 else 1) := by
  cases z <;> simp [credit]

-- Match the seven L arrivals and three internal R counts on a contact.
def Match (u v : Bits) : Prop :=
  hit u 0 + hit v 0 = 1 ∧
  hit u 4 + hit v 4 = 1 ∧
  hit u 5 + hit v 5 = 1 ∧
  hit u 9 + hit v 9 = 1 ∧
  hit u 10 + hit v 10 = 1 ∧
  hit u 14 + hit v 14 = 1 ∧
  hit u 15 + hit v 15 = 1 ∧
  hit u 1 + hit u 2 + hit u 3 + hit v 1 + hit v 2 + hit v 3 = 3 ∧
  hit u 6 + hit u 7 + hit u 8 + hit v 6 + hit v 7 + hit v 8 = 3 ∧
  hit u 11 + hit u 12 + hit u 13 + hit v 11 + hit v 12 + hit v 13 = 3
theorem leLast {t u n} (h : Numbered t u n) : t ≤ n := by
  induction h <;> omega

theorem expand {u : Bits} (h : Numbered 0 u 16) (w : Weights) :
    points w u =
      ((w.getD 0 (0,0)).1 * hit u 0 + (w.getD 0 (0,0)).2 * miss u 0) +
      ((w.getD 1 (0,0)).1 * hit u 1 + (w.getD 1 (0,0)).2 * miss u 1) +
      ((w.getD 2 (0,0)).1 * hit u 2 + (w.getD 2 (0,0)).2 * miss u 2) +
      ((w.getD 3 (0,0)).1 * hit u 3 + (w.getD 3 (0,0)).2 * miss u 3) +
      ((w.getD 4 (0,0)).1 * hit u 4 + (w.getD 4 (0,0)).2 * miss u 4) +
      ((w.getD 5 (0,0)).1 * hit u 5 + (w.getD 5 (0,0)).2 * miss u 5) +
      ((w.getD 6 (0,0)).1 * hit u 6 + (w.getD 6 (0,0)).2 * miss u 6) +
      ((w.getD 7 (0,0)).1 * hit u 7 + (w.getD 7 (0,0)).2 * miss u 7) +
      ((w.getD 8 (0,0)).1 * hit u 8 + (w.getD 8 (0,0)).2 * miss u 8) +
      ((w.getD 9 (0,0)).1 * hit u 9 + (w.getD 9 (0,0)).2 * miss u 9) +
      ((w.getD 10 (0,0)).1 * hit u 10 + (w.getD 10 (0,0)).2 * miss u 10) +
      ((w.getD 11 (0,0)).1 * hit u 11 + (w.getD 11 (0,0)).2 * miss u 11) +
      ((w.getD 12 (0,0)).1 * hit u 12 + (w.getD 12 (0,0)).2 * miss u 12) +
      ((w.getD 13 (0,0)).1 * hit u 13 + (w.getD 13 (0,0)).2 * miss u 13) +
      ((w.getD 14 (0,0)).1 * hit u 14 + (w.getD 14 (0,0)).2 * miss u 14) +
      ((w.getD 15 (0,0)).1 * hit u 15 + (w.getD 15 (0,0)).2 * miss u 15) := by
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with | next h =>
  cases h with
  | next r => have := leLast r; omega
  | nil => simp [points,hit,miss,List.getD,bitSplit,Nat.add_assoc]

theorem pair0 {u v : Bits} (hu : Numbered 0 u 16) (hv : Numbered 0 v 16)
    (a : Match u v) : points w0 u + points w0 v = 584 := by
  rw [expand hu, expand hv]
  simp only [w0,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  unfold Match at a
  have tu5 := total u 5
  have tv5 := total v 5
  have tu11 := total u 11
  have tv11 := total v 11
  have tu12 := total u 12
  have tv12 := total v 12
  have tu13 := total u 13
  have tv13 := total v 13
  omega

theorem pair1 {u v : Bits} (hu : Numbered 0 u 16) (hv : Numbered 0 v 16)
    (a : Match u v) : points w1 u + points w1 v = 612 := by
  rw [expand hu, expand hv]
  simp only [w1,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  unfold Match at a
  have tu5 := total u 5
  have tv5 := total v 5
  have tu10 := total u 10
  have tv10 := total v 10
  have tu11 := total u 11
  have tv11 := total v 11
  have tu12 := total u 12
  have tv12 := total v 12
  have tu13 := total u 13
  have tv13 := total v 13
  omega

theorem pair2 {u v : Bits} (hu : Numbered 0 u 16) (hv : Numbered 0 v 16)
    (a : Match u v) : points w2 u + points w2 v = 779 := by
  rw [expand hu, expand hv]
  simp only [w2,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  unfold Match at a
  have tu5 := total u 5
  have tv5 := total v 5
  have tu10 := total u 10
  have tv10 := total v 10
  have tu11 := total u 11
  have tv11 := total v 11
  have tu12 := total u 12
  have tv12 := total v 12
  have tu13 := total u 13
  have tv13 := total v 13
  have tu15 := total u 15
  have tv15 := total v 15
  omega

theorem pair3 {u v : Bits} (hu : Numbered 0 u 16) (hv : Numbered 0 v 16)
    (a : Match u v) : points w3 u + points w3 v = 698 := by
  rw [expand hu, expand hv]
  simp only [w3,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  unfold Match at a
  have tu5 := total u 5
  have tv5 := total v 5
  have tu10 := total u 10
  have tv10 := total v 10
  have tu11 := total u 11
  have tv11 := total v 11
  have tu12 := total u 12
  have tv12 := total v 12
  have tu13 := total u 13
  have tv13 := total v 13
  omega

theorem pair4 {u v : Bits} (hu : Numbered 0 u 16) (hv : Numbered 0 v 16)
    (a : Match u v) : points w4 u + points w4 v = 1234 := by
  rw [expand hu, expand hv]
  simp only [w4,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  unfold Match at a
  have tu5 := total u 5
  have tv5 := total v 5
  have tu10 := total u 10
  have tv10 := total v 10
  omega

theorem pair5 {u v : Bits} (hu : Numbered 0 u 16) (hv : Numbered 0 v 16)
    (a : Match u v) : points w5 u + points w5 v = 559 := by
  rw [expand hu, expand hv]
  simp only [w5,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  unfold Match at a
  have tu5 := total u 5
  have tv5 := total v 5
  have tu10 := total u 10
  have tv10 := total v 10
  have tu11 := total u 11
  have tv11 := total v 11
  have tu12 := total u 12
  have tv12 := total v 12
  have tu13 := total u 13
  have tv13 := total v 13
  omega

theorem pair6 {u v : Bits} (hu : Numbered 0 u 16) (hv : Numbered 0 v 16)
    (a : Match u v) : points w6 u + points w6 v = 689 := by
  rw [expand hu, expand hv]
  simp only [w6,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  unfold Match at a
  have tu5 := total u 5
  have tv5 := total v 5
  have tu10 := total u 10
  have tv10 := total v 10
  have tu11 := total u 11
  have tv11 := total v 11
  have tu12 := total u 12
  have tv12 := total v 12
  have tu13 := total u 13
  have tv13 := total v 13
  omega

end Five
