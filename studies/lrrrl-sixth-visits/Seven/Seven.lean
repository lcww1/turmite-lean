import FaceC
import FaceB
import FaceD
namespace Seven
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


def out (u : List (Nat × Bool)) (k : Nat) : Nat :=
  if (u.map Prod.snd).getD k false then 0 else 1

def Z (u : List (Nat × Bool)) :=
  hit u 1 + hit u 2 + hit u 3 + hit u 4 + 2 * out u 5 + 2 * out u 10
def side (u : List (Nat × Bool)) := out u 5 + out u 10
def X (h : List Event) := side (trace 1 h) + side (trace 3 h)

theorem out_hit (u k) : out u k + hit u k = 1 := by
  unfold out hit
  split <;> decide

theorem twice (b : Bool) : (if b then 0 else 2 : Nat) = 2 * (if b then 0 else 1) := by
  cases b <;> decide

theorem pairPoints {u n} (h : Numbered 0 u n) (hn : 11 ≤ n) :
    points mainWeights u = Z u ∧ points sideWeights u = side u := by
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
                        have p := noMore h (show mainWeights.length ≤ 11 by decide)
                        have q := noMore h (show sideWeights.length ≤ 11 by decide)
                        simp only [points,p,q]
                        simp [Z,side,hit,out,credit,mainWeights,sideWeights,List.getD,
                          twice] <;> omega

theorem bounds {b c d} (hb : History fb B b) (hc : History fc C c) (hd : History fd D d) :
    Z (trace 2 b) ≤ 1 ∧ Z (trace 0 c) + 2 * X c ≤ 8 ∧ X d ≤ 3 := by
  have rb := numbered okb hb 3956 (by decide) (by decide +kernel)
  have rc := numbered okc hc 34304 (by decide) (by decide +kernel)
  have rd := numbered okd hd 140769 (by decide) (by decide +kernel)
  have b2 : Numbered 0 (trace 2 b) 16 := rb 2 (by decide)
  have c0 : Numbered 0 (trace 0 c) 16 := rc 0 (by decide)
  have c1 : Numbered 0 (trace 1 c) 16 := rc 1 (by decide)
  have c3 : Numbered 0 (trace 3 c) 16 := rc 3 (by decide)
  have d1 : Numbered 0 (trace 1 d) 16 := rd 1 (by decide)
  have d3 : Numbered 0 (trace 3 d) 16 := rd 3 (by decide)
  have sb := splitScore hb
  have sc := splitScore hc
  have sd := splitScore hd
  change score fb b = 1 * points [] _ + 1 * points [] _ + 1 * points mainWeights _ + 1 * points [] _ at sb
  change score fc c = 1 * points mainWeights _ + 2 * points sideWeights _ + 1 * points [] _ + 2 * points sideWeights _ at sc
  change score fd d = 1 * points [] _ + 1 * points sideWeights _ + 1 * points [] _ + 1 * points sideWeights _ at sd
  simp only [blank,Nat.one_mul] at sb sc sd
  rw [(pairPoints b2 (by decide)).1] at sb
  rw [(pairPoints c0 (by decide)).1,(pairPoints c1 (by decide)).2,
    (pairPoints c3 (by decide)).2] at sc
  rw [(pairPoints d1 (by decide)).2,(pairPoints d3 (by decide)).2] at sd
  have lb := limit (n:=2) (by decide +kernel) (attainb hb)
  have lc := limit (n:=9) (by decide +kernel) (attainc hc)
  have ld := limit (n:=4) (by decide +kernel) (attaind hd)
  unfold X
  omega

theorem sevenOfEight {b c d} (hb : History fb B b) (hc : History fc C c) (hd : History fd D d)
    (sides : X c + X d = 4) : Z (trace 2 b) + Z (trace 0 c) ≤ 7 := by
  obtain ⟨_,_,_⟩ := bounds hb hc hd
  omega

-- Contact indices start at zero. Only the specified arrivals must agree.
def MatchAt (h k : List Event) (i j n : Nat) :=
  hit (trace i h) n + hit (trace j k) n = 1

theorem sideMatch {h k i j} (a : MatchAt h k i j 5) (b : MatchAt h k i j 10) :
    side (trace i h) + side (trace j k) = 2 := by
  have h₁ := out_hit (trace i h) 5
  have h₂ := out_hit (trace j k) 5
  have h₃ := out_hit (trace i h) 10
  have h₄ := out_hit (trace j k) 10
  unfold MatchAt at a b
  unfold side
  omega

theorem impossible {b c d} (hb : History fb B b) (hc : History fc C c) (hd : History fd D d)
    (middle : ∀ n ∈ [1,2,3,4,5,10], MatchAt b c 2 0 n)
    (left : ∀ n ∈ [5,10], MatchAt c d 1 3 n)
    (right : ∀ n ∈ [5,10], MatchAt c d 3 1 n) : False := by
  have l := sideMatch (left 5 (by decide)) (left 10 (by decide))
  have r := sideMatch (right 5 (by decide)) (right 10 (by decide))
  have cap := sevenOfEight hb hc hd (by unfold X; omega)
  have m := sideMatch (middle 5 (by decide)) (middle 10 (by decide))
  have a₁ := middle 1 (by decide)
  have a₂ := middle 2 (by decide)
  have a₃ := middle 3 (by decide)
  have a₄ := middle 4 (by decide)
  unfold MatchAt at a₁ a₂ a₃ a₄
  unfold side at m
  unfold Z at cap
  omega

#print axioms bounds
#print axioms sevenOfEight
#print axioms impossible
end Seven
