import Sharp
namespace PairLaw
def mark (i : Nat) := i == 0 || i == 2
def first (s : State) (i : Nat) : Nat :=
  if mark i && s.m != 4 && phase s i == 5 then 1 else 0
def incoming (s : State) (i : Nat) : Nat := if mark i && s.m != 4 then 1 else 0
def outgoing (s : State) (i : Nat) : Nat := if mark i && (go s i).m != 4 then 1 else 0
def wrap (s : State) (i : Nat) : Nat := if mark i && phase s i == 4 then 1 else 0

inductive Record : State → State → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
 | nil (s) : Record s s 0 0 0 0 0 0 0
 | step {s u i h e q f x y k} : i < 4 → allow s i = true →
     Record (go s i) u h e q f x y k →
     Record s u (fifth s i+h) (sixth s i+e) (skip s i+q) (first s i+f)
       (incoming s i+x) (outgoing s i+y) (wrap s i+k)

theorem forget {s t h e q f x y k} (r : Record s t h e q f x y k) : Run s t h e q := by
  induction r with
  | nil => exact Run.nil _
  | step hi al _ ih => exact Run.step hi al ih

def value (p : Nat) := if p == 5 then 0 else if p == 0 then 2 else 1
def V (s : State) := value s.a + value s.c
def good (s : State) := s.a < 6 ∧ s.c < 6

theorem localBalance (s : State) (i : Nat) (hi : i < 4) (gs : good s) :
    2*(fifth s i + first s i)+outgoing s i + V s =
      2*sixth s i + incoming s i + V (go s i) := by
  have aux (p : Nat) (z : Bool) (hp : p < 6) :
      2*((if z && p == 4 then 1 else 0) + (if z && p == 5 then 1 else 0)) +
      (if left p == z then 0 else 1) + value p =
      2*(if !z && p == 0 then 1 else 0) + (if z then 1 else 0) + value ((p+1)%5) := by
    have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases this with h|h|h|h|h|h <;> subst p <;> cases z <;> decide
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have a := aux s.a (s.m != 4) gs.1
  have c := aux s.c (s.m != 4) gs.2
  rcases this with h|h|h|h <;> subst i <;>
    simp [first,mark,fifth,sixth,outgoing,incoming,go,V,phase] at * <;>
    omega

theorem telescope {s t h e q f x y k} (r : Record s t h e q f x y k) (gs : good s) :
    2*(h+f)+y+V s = 2*e+x+V t := by
  induction r with
  | nil => simp
  | @step s u i h e q f x y k hi al _ ih =>
    have eq := localBalance s i hi gs
    have g : good (go s i) := by
      unfold good go at *
      simp only
      constructor <;> split <;> omega
    specialize ih g
    omega

theorem balance {h e q f x y k} (r : Record start finish h e q f x y k) :
    2*(h+f)+y = 2*e+x+2 := by
  have a := telescope r (by simp [good,start])
  simpa [V,value,start,finish] using a

-- With at most one skip, every prefix ends before a marked fifth.
def safe : Nat → State → Nat → Bool
  | 0, _, _ => false
  | n+1, s, b => (List.range 4).all fun i =>
    !(allow s i) || decide (b < skip s i) ||
    (wrap s i == 0 && safe n (go s i) (b-skip s i))

theorem before {s t h e q f x y k} (r : Record s t h e q f x y k)
    (n b : Nat) (le : q ≤ b) (ok : safe n s b = true) : k = 0 := by
  induction r generalizing n b with
  | nil => rfl
  | @step s u i h e q f x y k hi al _ ih =>
    cases n with
    | zero => simp [safe] at ok
    | succ n =>
      simp only [safe,List.all_eq_true,List.mem_range] at ok
      have g := ok i hi
      have d : ¬b < skip s i := by omega
      simp [al,d] at g
      rw [g.1,ih n _ (by exact Nat.le_sub_of_add_le (by omega)) g.2]

set_option maxHeartbeats 1000000 in
theorem charged {h e q f x y k} (r : Record start finish h e q f x y k)
    (positive : 0 < k) : 2*(h+e)+2 ≤ q := by
  have l := lower (forget r)
  by_cases z : h+e = 0
  · have v : safe 18 start 1 = true := by decide +kernel
    by_cases low : q ≤ 1
    · have := before r 18 1 low v
      omega
    omega
  unfold cost extra at l
  split at l <;> omega

theorem neighbors {h e q f x y k h' e' q' f' x' y' k' j}
    (r : Record start finish h e q f x y k)
    (r' : Record start finish h' e' q' f' x' y' k')
    (pos : 0 < j) (a : j ≤ k) (b : j ≤ k')
    (Hmatch : j ≤ h+h') (Ematch : j ≤ e+e') : 4*j+4 ≤ q+q' := by
  have p := charged r (by omega)
  have p' := charged r' (by omega)
  omega

#print axioms balance
#print axioms neighbors

structure Active where
  h : Nat
  e : Nat
  q : Nat
  admissible : ∃ f x y k, Record start finish h e q f x y k ∧ 0 < k

theorem sumCharge (s : List Active) :
    2*((s.map Active.h).sum + (s.map Active.e).sum) + 2*s.length ≤ (s.map Active.q).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨_,_,_,_,r,p⟩ := a.admissible
    have u := charged r p
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

-- J counts paired visit indices across matched marked corners.
-- The two hypotheses follow by summing complementary bits over disjoint contacts.
theorem patch (s : List Active) (J : Nat) (hm : J ≤ (s.map Active.h).sum)
    (em : J ≤ (s.map Active.e).sum) : 4*J+2*s.length ≤ (s.map Active.q).sum := by
  have := sumCharge s
  omega

#print axioms patch
end PairLaw
