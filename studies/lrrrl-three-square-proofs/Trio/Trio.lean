import FaceA
import FaceB
import FaceD
namespace Trio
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

theorem one {u n} (h : Numbered 0 u n) (hn : 1 ≤ n) : points first u = hit u 0 := by
  cases h with
  | nil => omega
  | next m =>
    rw [points,noMore m (show first.length ≤ 1 by decide)]
    simp [hit,credit,first,List.getD]

theorem five {u n} (h : Numbered 0 u n) (hn : 5 ≤ n) : points fifth u = hit u 4 := by
  cases h with
  | nil => omega
  | next m =>
    cases m with
    | nil => omega
    | next m =>
      cases m with
      | nil => omega
      | next m =>
        cases m with
        | nil => omega
        | next m =>
          cases m with
          | nil => omega
          | next m =>
            have q := noMore m (show fifth.length ≤ 5 by decide)
            simp only [points,q]
            simp [credit,fifth,hit,List.getD]

theorem scores {a b d}
    (ha : History fa A a) (hb : History fb B b) (hd : History fd D d) :
    hit (trace 2 a) 4 = 0 ∧
    hit (trace 0 b) 4 + hit (trace 1 b) 0 + hit (trace 3 b) 0 = 1 ∧
    hit (trace 1 d) 0 + hit (trace 3 d) 0 = 1 := by
  have ra := numbered oka ha 3967 (by decide) (by decide +kernel)
  have rb := numbered okb hb 1155 (by decide) (by decide +kernel)
  have rd := numbered okd hd 1274 (by decide) (by decide +kernel)
  have xa : Numbered 0 (trace 2 a) 11 := ra 2 (by decide)
  have xb : Numbered 0 (trace 0 b) 11 := rb 0 (by decide)
  have yb : Numbered 0 (trace 1 b) 6 := rb 1 (by decide)
  have zb : Numbered 0 (trace 3 b) 6 := rb 3 (by decide)
  have yd : Numbered 0 (trace 1 d) 6 := rd 1 (by decide)
  have zd : Numbered 0 (trace 3 d) 6 := rd 3 (by decide)
  have sa := splitScore ha
  have sb := splitScore hb
  have sd := splitScore hd
  change score fa a = 1 * points [] _ + 1 * points [] _ + 1 * points fifth _ + 1 * points [] _ at sa
  change score fb b = 1 * points fifth _ + 1 * points first _ + 1 * points [] _ + 1 * points first _ at sb
  change score fd d = 1 * points [] _ + 1 * points first _ + 1 * points [] _ + 1 * points first _ at sd
  simp only [blank,Nat.one_mul] at sa sb sd
  rw [five xa (by decide)] at sa
  rw [five xb (by decide),one yb (by decide),one zb (by decide)] at sb
  rw [one yd (by decide),one zd (by decide)] at sd
  have aa := attaina ha
  have ab := attainb hb
  have ad := attaind hd
  have h1 := limit (n:=1) (by decide +kernel) aa
  have h2 := limit (n:=2) (by decide +kernel) ab
  have h3 := limit (n:=2) (by decide +kernel) ad
  have ne : score fb b ≠ 0 := by
    intro e
    rw [e] at ab
    exact absurd ab (by decide +kernel)
  have nf : score fd d ≠ 0 := by
    intro e
    rw [e] at ad
    exact absurd ad (by decide +kernel)
  omega

theorem impossible {a b d}
    (ha : History fa A a) (hb : History fb B b) (hd : History fd D d)
    (f : hit (trace 2 a) 4 + hit (trace 0 b) 4 = 1)
    (l : hit (trace 1 b) 0 + hit (trace 3 d) 0 = 1)
    (r : hit (trace 3 b) 0 + hit (trace 1 d) 0 = 1) : False := by
  obtain ⟨x,y,z⟩ := scores ha hb hd
  omega

#print axioms scores
#print axioms impossible
end Trio
