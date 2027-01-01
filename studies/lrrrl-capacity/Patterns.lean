import Profiles
namespace Corners

-- Weighted version for an arbitrary finite patch. The local comparison
-- allows dropping marks or replacing their weights by any certified majorant.
theorem patch {F : Type} [DecidableEq F] (faces : List F)
    (marks : List (Shared.Mark F Count)) (f : F → Profile) (hist : F → Count)
    (ok : ∀ i ∈ faces, Legal (f i) (hist i))
    (localBound : ∀ i ∈ faces, ∀ c, Legal (f i) c →
      Shared.total marks (Shared.charge i c) ≤ earned (f i) c)
    (pair : ∀ m ∈ marks, m.left ∈ faces ∧ m.right ∈ faces ∧
      m.a (hist m.left) + m.b (hist m.right) = 1) :
    Shared.total marks Shared.Mark.weight ≤ Shared.total faces (fun i => limit (f i)) :=
  Shared.weighted faces marks (fun i => Legal (f i)) _
    (fun i hi c h => Nat.le_trans (localBound i hi c h) (limit_ok h)) hist ok pair

-- Compare the first k entries in chronological order. No constraint on suffixes.
inductive PairPrefix : Nat → List Nat → List Nat → Prop
  | nil {u v} : PairPrefix 0 u v
  | more {k u v x y} : x+y=1 → PairPrefix k u v →
      PairPrefix (k+1) (x::u) (y::v)

def Pair (k : Nat) (u v : List Nat) := PairPrefix k u.reverse v.reverse

theorem pairSum {k u v} (p : Pair k u v) : first k u + first k v = k := by
  have aux {n a b} (t : PairPrefix n a b) : (a.take n).sum + (b.take n).sum = n := by
    induction t with
    | nil => simp
    | more _ _ ih =>
      simp only [List.take_succ_cons,List.sum_cons]
      omega
  exact aux p

-- Each endpoint is rotated so its charged corner is 0. The inside squares
-- of a line receive at 0 and pass on at 2. Side contacts use crossed ports.
inductive Pattern
  | side (k : Nat) (a b : Profile)
  | three (k : Nat) (a b c : Profile)
  | four (k : Nat) (a b c d : Profile)
  deriving Repr

def Possible : Pattern → Prop
  | .side k a b => ∃ x y, Legal a x ∧ Legal b y ∧ Pair k x.u y.v ∧ Pair k x.v y.u
  | .three k a b c => ∃ x y z, Legal a x ∧ Legal b y ∧ Legal c z ∧
      Pair k x.u y.u ∧ Pair k y.v z.u
  | .four k a b c d => ∃ x y z t, Legal a x ∧ Legal b y ∧ Legal c z ∧ Legal d t ∧
      Pair k x.u y.u ∧ Pair k y.v z.u ∧ Pair k z.v t.u

def kindAt (f : Profile) (k : Nat) (b : Bool) := f.k == k && f.both == b

def deficit : Pattern → Bool
  | .side k a b => kindAt a k true && kindAt b k true && limit a + limit b < 2*k
  | .three k a b c => kindAt a k false && kindAt b k true && kindAt c k false &&
      limit a + limit b + limit c < 2*k
  | .four k a b c d => kindAt a k false && kindAt b k true && kindAt c k true &&
      kindAt d k false && limit a + limit b + limit c + limit d < 3*k

theorem localSum {f c k b} (h : Legal f c) (m : kindAt f k b = true) :
    first k c.u + (if b then first k c.v else 0) ≤ limit f := by
  have a := limit_ok h
  simp only [kindAt,Bool.and_eq_true,beq_iff_eq] at m
  simpa only [earned,m.1,m.2] using a

theorem exclude {p : Pattern} (h : deficit p = true) : ¬ Possible p := by
  cases p with
  | side =>
    simp only [deficit,Bool.and_eq_true,decide_eq_true_eq] at h
    rintro ⟨x,y,a,b,g,j⟩
    have u := localSum a h.1.1
    have v := localSum b h.1.2
    have m := pairSum g
    have n := pairSum j
    simp only [ite_true] at u v
    omega
  | three =>
    simp only [deficit,Bool.and_eq_true,decide_eq_true_eq] at h
    rintro ⟨x,y,z,a,b,c,g,j⟩
    have u := localSum a h.1.1.1
    have v := localSum b h.1.1.2
    have w := localSum c h.1.2
    have m := pairSum g
    have n := pairSum j
    simp only [ite_true,Bool.false_eq_true,ite_false] at u v w
    omega
  | four =>
    simp only [deficit,Bool.and_eq_true,decide_eq_true_eq] at h
    rintro ⟨x,y,z,t,a,b,c,d,g,j,l⟩
    have u := localSum a h.1.1.1.1
    have v := localSum b h.1.1.1.2
    have w := localSum c h.1.1.2
    have s := localSum d h.1.2
    have m := pairSum g
    have n := pairSum j
    have r := pairSum l
    simp only [ite_true,Bool.false_eq_true,ite_false] at u v w s
    omega

theorem previousWitness : ¬ Possible (.four 2 f2 f3 f4 f5) :=
  exclude (by decide +kernel)

#print axioms patch
#print axioms exclude
#print axioms previousWitness
end Corners
