import FaceB
import FaceD
namespace Sixth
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

-- `hit` reads a position, ignoring any timestamp stored in the trace.
def hit (w : List (Nat × Bool)) (k : Nat) : Nat :=
  if (w.map Prod.snd).getD k false then 1 else 0

theorem noMore {w : Weights} {t u n} (h : Numbered t u n) (e : w.length ≤ t) :
    points w u = 0 := by
  induction h with
  | nil => rfl
  | @next t z a n _ ih =>
    have l : w[t]? = none := List.getElem?_eq_none e
    have q := ih (by omega)
    simp [points,credit,List.getD,l,q]


theorem sixthBit {u n} (h : Numbered 0 u n) (hn : 6 ≤ n) :
    points sixth u + hit u 5 = 1 := by
  cases h with
  | nil => omega
  | next h =>
    cases h with
    | nil => omega
    | next h =>
      cases h with
      | nil => omega
      | next h =>
        cases h with
        | nil => omega
        | next h =>
          cases h with
          | nil => omega
          | next h =>
            cases h with
            | nil => omega
            | next h =>
              have p := noMore h (show sixth.length ≤ 6 by decide)
              simp only [points,p]
              simp [hit,sixth,credit,List.getD]
              split <;> decide

theorem sixthSum {f h} (a : History f f.root h)
    (hf : f.weights = [sixth,[],sixth,[]]) (hg : f.factors = [1,1,1,1])
    (x : Numbered 0 (trace 0 h) 11) (y : Numbered 0 (trace 2 h) 11) :
    score f h + hit (trace 0 h) 5 + hit (trace 2 h) 5 = 2 := by
  have s := splitScore a
  rw [hf,hg] at s
  change score f h = 1 * points sixth _ + 1 * points [] _ + 1 * points sixth _ + 1 * points [] _ at s
  simp only [blank,Nat.one_mul] at s
  have t := sixthBit x (by decide)
  have u := sixthBit y (by decide)
  omega

theorem outer {b} (a : History fb B b) :
    hit (trace 0 b) 5 = 1 ∧ hit (trace 2 b) 5 = 1 := by
  have r := numbered okb a 5999 (by decide) (by decide +kernel)
  have z := sixthSum (f:=fb) a rfl rfl (r 0 (by decide)) (r 2 (by decide))
  have w := limit (n:=1) (by decide +kernel) (attainb a)
  have h (u : List (Nat × Bool)) : hit u 5 ≤ 1 := by unfold hit; split <;> decide
  have x := h (trace 0 b)
  have y := h (trace 2 b)
  omega

theorem middle {d} (a : History fd D d) :
    1 ≤ hit (trace 0 d) 5 + hit (trace 2 d) 5 := by
  have r := numbered okd a 1124 (by decide) (by decide +kernel)
  have z := sixthSum (f:=fd) a rfl rfl (r 0 (by decide)) (r 2 (by decide))
  have w := limit (n:=2) (by decide +kernel) (attaind a)
  omega

theorem impossible {b d e} (left : History fb B b) (mid : History fd D d)
    (right : History fb B e)
    (one : hit (trace 2 b) 5 + hit (trace 0 d) 5 = 1)
    (two : hit (trace 2 d) 5 + hit (trace 0 e) 5 = 1) : False := by
  have x := (outer left).2
  have y := (outer right).1
  have z := middle mid
  omega

#print axioms outer
#print axioms middle
#print axioms impossible
end Sixth
