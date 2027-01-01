import FaceA
import FaceB
import FaceC
namespace Three
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def trace (i : Nat) : List Event → List (Nat × Bool)
  | [] => []
  | u::us =>
    if u.i = i then (u.t,u.inside)::trace i us else trace i us

def points (w : List Nat) : List (Nat × Bool) → Nat
  | [] => 0
  | (t,b)::us => (if b then w.getD t 0 else 0) + points w us

-- At each matched corner the next visit indices agree and start at zero.
inductive Match : Nat → List (Nat × Bool) → List (Nat × Bool) → Prop
  | done : Match 11 [] []
  | next {k a b} (z : Bool) : Match (k+1) a b →
      Match k ((k,z)::a) ((k,!z)::b)

theorem complement (w : List Nat) (hw : w.length = 11) {a b k} (m : Match k a b) :
    points w a + points w b = (w.drop k).sum ∧ k ≤ 11 := by
  induction m with
  | done => simp [← hw,points]
  | @next k a b z _ ih =>
    have lt : k < w.length := by omega
    have decomp : w.getD k 0 + (w.drop (k+1)).sum = (w.drop k).sum := by
      conv => rhs; rw [List.drop_eq_getElem_cons lt]
      simp only [List.sum_cons, List.getD, List.getElem?_eq_getElem lt, Option.getD_some]
    cases z <;> simp only [points,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem splitScore {f s h} (a : History f s h) :
    score f h = points f.weights[0]! (trace 0 h) + points f.weights[1]! (trace 1 h) +
                points f.weights[2]! (trace 2 h) + points f.weights[3]! (trace 3 h) := by
  induction a with
  | done => rfl
  | @step s i h hi _ _ ih =>
    change weight f (event s i) + score f h = _
    rw [ih]
    have cases4 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases4 with h|h|h|h <;> subst i <;>
      simp [weight,event,trace,points] <;> omega

theorem blank (u) : points [] u = 0 := by
  induction u with
  | nil => rfl
  | cons t _ ih => cases t; simp [points,List.getD,ih]

-- First two contacts are along the translating direction. The third spans
-- the two blocks. Only these three pairs of arrival words need agree.
theorem impossible {a b c}
    (ha : History fa A a) (hb : History fb B b) (hc : History fc C c)
    (m : Match 0 (trace 1 a) (trace 3 b))
    (n : Match 0 (trace 3 a) (trace 1 b))
    (p : Match 0 (trace 2 a) (trace 0 c)) : False := by
  have ra := splitScore ha
  have rb := splitScore hb
  have rc := splitScore hc
  have sa := uppera ha
  have sb := upperb hb
  have sc := upperc hc
  have x : points X (trace 1 a) + points X (trace 3 b) = 6 := (complement X rfl m).1
  have y : points Y (trace 3 a) + points Y (trace 1 b) = 5 := (complement Y rfl n).1
  have z : points Z (trace 2 a) + points Z (trace 0 c) = 13 := (complement Z rfl p).1
  change score fa a = points [] _ + points X _ + points Z _ + points Y _ at ra
  change score fb b = points [] _ + points Y _ + points [] _ + points X _ at rb
  change score fc c = points Z _ + points [] _ + points [] _ + points [] _ at rc
  simp only [blank] at ra rb rc
  omega

#print axioms impossible
end Three
