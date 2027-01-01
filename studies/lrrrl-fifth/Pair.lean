import Fifth
namespace Fifth

theorem ageBound {p : Nat} {c : Count} (path : Path p c) : c.hits ≤ c.age := by
  induction path with
  | nil => decide
  | snoc prev hi ih =>
    have t := (edge (safe prev).1 hi (safe prev).2.1).1
    simp only [validStep,Bool.and_eq_true,decide_eq_true_eq] at t
    simp only [add,tick]
    split <;> omega

-- Two necessary consequences of complementary arrival bits at the shared vertex.
-- Every multiple of five belongs to one face. The first belongs to one of them.
def cover (k : Nat) (a b : Count) : Prop :=
  a.hits+b.hits = k ∧ max a.age b.age = k

def ageLimit (k : Nat) (c : Count) :=
  min k (if c.Q < 8 ∨ 3*c.m0+4*c.m2 < 23 then 1
    else if 2*c.m0+2*c.Q+c.q0+3*c.sides < 26 then 2 else k)

def hitLimit (k : Nat) (c : Count) :=
  min (ageLimit k c) (min (max 1 ((c.Q-4)/2))
    (if 3*c.m0+2*c.m1+2*c.m2 < 26 then 1 else k))

theorem limits {k : Nat} {c : Count} (path : Path finish c) (hk : c.age ≤ k) :
    c.age ≤ ageLimit k c ∧ c.hits ≤ hitLimit k c := by
  have h := fifth path
  have t := ageBound path
  have a : c.age ≤ ageLimit k c := by
    unfold ageLimit
    split
    · omega
    · split <;> omega
  refine ⟨a,?_⟩
  unfold hitLimit
  split <;> omega

theorem pair {k : Nat} {a b : Count} (u : Path finish a) (v : Path finish b)
    (h : cover k a b) :
    k ≤ max (ageLimit k a) (ageLimit k b) ∧ k ≤ hitLimit k a + hitLimit k b := by
  unfold cover at h
  have l := limits (k:=k) u (by omega)
  have r := limits (k:=k) v (by omega)
  omega

theorem combined {k : Nat} {a b : Count} (u : Path finish a) (v : Path finish b)
    (h : cover k a b) (hk : 2 ≤ k) (ha : 6 ≤ a.Q) (hb : 6 ≤ b.Q) :
    max 14 (2*k+8) ≤ a.Q+b.Q := by
  unfold cover at h
  have t := ageBound u
  have w := ageBound v
  have x := (fifth u).1
  have y := (fifth v).1
  omega

#print axioms pair
#print axioms combined
end Fifth
