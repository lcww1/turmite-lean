import FaceA
import FaceB
import FaceD
namespace Six
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def trace (i : Nat) : List Event → List (Nat × Bool)
  | [] => []
  | u::us =>
    if u.i = i then (u.t,u.inside)::trace i us else trace i us

def points (w : Weights) : List (Nat × Bool) → Nat
  | [] => 0
  | (t,b)::us => credit w t b + points w us

-- At each matched corner the next visit indices agree and start at zero.
inductive Match : Nat → List (Nat × Bool) → List (Nat × Bool) → Prop
  | done {a b} : (∀ u ∈ a, 6 ≤ u.1) → (∀ u ∈ b, 6 ≤ u.1) → Match 6 a b
  | next {k a b} (z : Bool) : Match (k+1) a b →
      Match k ((k,z)::a) ((k,!z)::b)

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

-- Side codes i and j complement to 63. The next digit in base 64 is the shifted score.
theorem combineAB {i j r : Nat}
    (a : bitsa.testBit (i + 64*r) = true)
    (b : bitsb.testBit j = true) (m : i + j = 63) : r ≤ 3 := by
  have li := limit (n:=320) (by decide +kernel) a
  have ok : (List.range 320).all (fun z =>
      !(bitsa.testBit z) || !(bitsb.testBit (63-z%64)) || decide (z/64 ≤ 3)) = true :=
      by decide +kernel
  have h := List.all_eq_true.mp ok _ (List.mem_range.mpr li)
  have eq : 63 - (i+64*r)%64 = j := by omega
  rw [a,eq,b] at h
  simp at h
  omega

theorem sideBound {a b}
    (ha : History fa A a) (hb : History fb B b)
    (x : points X (trace 1 a) + points X (trace 3 b) = 32)
    (y : points Y (trace 3 a) + points Y (trace 1 b) = 31) :
    points Z (trace 2 a) ≤ 3 := by
  have ra := splitScore ha
  have rb := splitScore hb
  change score fa a = 1 * points [] _ + 1 * points X _ + 64 * points Z _ + 1 * points Y _ at ra
  change score fb b = 1 * points [] _ + 1 * points Y _ + 1 * points [] _ + 1 * points X _ at rb
  simp only [blank, Nat.one_mul] at ra rb
  apply combineAB (i:=points X (trace 1 a)+points Y (trace 3 a)) (j:=score fb b)
  · rw [show points X (trace 1 a) + points Y (trace 3 a) +
       64 * points Z (trace 2 a) = score fa a by omega]
    exact attaina ha
  · exact attainb hb
  · omega

theorem thirdBound {d} (hd : History fd D d) : points Z (trace 0 d) ≤ 2 := by
  have rd := splitScore hd
  change score fd d = 1 * points Z _ + 1 * points [] _ + 1 * points [] _ + 1 * points [] _ at rd
  simp only [blank,Nat.one_mul] at rd
  have z := limit (n:=3) (by decide +kernel) (attaind hd)
  omega

theorem aggregateImpossible {a b d}
    (ha : History fa A a) (hb : History fb B b) (hd : History fd D d)
    (x : points X (trace 1 a) + points X (trace 3 b) = 32)
    (y : points Y (trace 3 a) + points Y (trace 1 b) = 31)
    (z : points Z (trace 2 a) + points Z (trace 0 d) = 6) : False := by
  have ab := sideBound ha hb x y
  have dd := thirdBound hd
  omega

def total (w : Weights) (k : Nat) :=
  ((w.drop k).map fun p => p.1 + p.2).sum

theorem late (w : Weights) (hw : w.length = 6) (a : List (Nat × Bool))
    (ha : ∀ u ∈ a, 6 ≤ u.1) : points w a = 0 := by
  induction a with
  | nil => rfl
  | cons z t ih =>
    have h : 6 ≤ z.1 := ha z (by simp)
    have tail := ih (by intro u hu; exact ha u (by simp [hu]))
    have e : w[z.1]? = none := List.getElem?_eq_none (by omega)
    cases z
    simp [points,credit,List.getD,tail] at *
    simp [e]

theorem complement (w : Weights) (hw : w.length = 6) {a b k} (m : Match k a b) :
    points w a + points w b = total w k := by
  induction m with
  | @done a b ha hb =>
    have h : w.drop 6 = [] := List.drop_eq_nil_of_le (by omega)
    rw [late w hw a ha,late w hw b hb]
    simp [total,h]
  | @next k a b z _ ih =>
    have e : credit w k z + credit w k (!z) + total w (k+1) = total w k := by
      by_cases lt : k < w.length
      · unfold total
        conv => rhs; rw [List.drop_eq_getElem_cons lt]
        cases z <;> simp only [List.map_cons,List.sum_cons,credit,List.getD,List.getElem?_eq_getElem lt,Option.getD_some,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> omega
      · have h : w.drop k = [] := List.drop_eq_nil_of_le (by omega)
        have g : w.drop (k+1) = [] := List.drop_eq_nil_of_le (by omega)
        have l : w[k]? = none := List.getElem?_eq_none (by omega)
        simp [credit,List.getD,total,h,g,l]
    simp only [points]
    omega

theorem impossible {a b d}
    (ha : History fa A a) (hb : History fb B b) (hd : History fd D d)
    (m : Match 0 (trace 1 a) (trace 3 b))
    (n : Match 0 (trace 3 a) (trace 1 b))
    (p : Match 0 (trace 2 a) (trace 0 d)) : False :=
  aggregateImpossible ha hb hd (complement X rfl m) (complement Y rfl n) (complement Z rfl p)

#print axioms sideBound
#print axioms thirdBound
#print axioms aggregateImpossible
#print axioms impossible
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

theorem later {k a n} (ha : Numbered k a n) : ∀ u ∈ a, k ≤ u.1 := by
  induction ha with
  | nil => simp
  | next _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with p|p
    · subst u; exact Nat.le_refl _
    · exact Nat.le_of_succ_le (ih u p)

-- Only the first six bits matter. Both tails may be arbitrary.
inductive Opp : Nat → List Bool → List Bool → Prop
  | stop {a b} : Opp 0 a b
  | next {n a b} (v : Bool) : Opp n a b → Opp (n+1) (v::a) ((!v)::b)

theorem toMatch {a b t n p q} (ha : Numbered t a p) (hb : Numbered t b q)
    (hn : t+n=6) (op : Opp n (a.map Prod.snd) (b.map Prod.snd)) : Match t a b := by
  induction n generalizing a b t with
  | zero =>
    have h : t=6 := by omega
    subst t
    exact .done (later ha) (later hb)
  | succ n ih =>
    cases ha with
    | nil => cases op
    | @next _ z x _ sa =>
      cases hb with
      | nil => cases op
      | @next _ y w _ sb =>
        simp only [List.map_cons] at op
        cases op with
        | next _ rest => exact .next z (ih sa sb (by omega) rest)

def bits (i : Nat) (a : List Event) := (trace i a).map Prod.snd

theorem sixVisits {a b d}
    (ha : History fa A a) (hb : History fb B b) (hd : History fd D d)
    (m : Opp 6 (bits 1 a) (bits 3 b))
    (n : Opp 6 (bits 3 a) (bits 1 b))
    (p : Opp 6 (bits 2 a) (bits 0 d)) : False := by
  have ra := numbered oka ha 5999 (by decide) (by decide +kernel)
  have rb := numbered okb hb 8600 (by decide) (by decide +kernel)
  have rd := numbered okd hd 1106 (by decide) (by decide +kernel)
  apply impossible ha hb hd
  · exact toMatch (t:=0) (ra 1 (by decide)) (rb 3 (by decide)) rfl m
  · exact toMatch (t:=0) (ra 3 (by decide)) (rb 1 (by decide)) rfl n
  · exact toMatch (t:=0) (ra 2 (by decide)) (rd 0 (by decide)) rfl p

#print axioms numbered
#print axioms sixVisits
end Six
