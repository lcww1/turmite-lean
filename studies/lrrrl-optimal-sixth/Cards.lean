import Proof
namespace Nine
open Role
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

structure Card where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  i : Nat
  deriving DecidableEq

def dot (p z : Card) := p.a*z.a + p.b*z.b + p.c*z.c + p.d*z.d + p.e*z.e +
    p.f*z.f + p.g*z.g + p.h*z.h + p.i*z.i

def need : Card := ⟨1,1,1,1,1,1,1,1,1⟩
def best : Card := ⟨1,1,1,2,1,1,1,1,1⟩

def hit (w : List Visit) (i t : Nat) :=
  (w.map fun v => if v.i == i && v.t == t && (v.r == 0) == (decide (t ≥ 5)) then 1 else 0).sum
def card (a b c : List Visit) : Card :=
  ⟨hit a 2 1 + hit b 0 1, hit a 2 2 + hit b 0 2, hit a 2 3 + hit b 0 3,
   hit a 2 5 + hit b 0 5, hit a 2 10 + hit b 0 10,
   hit b 1 5 + hit c 3 5, hit b 1 10 + hit c 3 10,
   hit b 3 5 + hit c 1 5, hit b 3 10 + hit c 1 10⟩

def Possible (z : Card) := ∃ f g l a b c, Complete F f a ∧ Complete G g b ∧
    Complete H l c ∧ card a b c = z

def testWord (f : Role) (s : State) (r j : Nat) (h : List Visit) :
    List Nat → Option (List Visit)
  | [] => if r == 0 && within f s &&
          (List.range 4).all (fun i => decide (11 ≤ (s i).t ∧ (s i).t % 5 = 1)) then some h else none
  | i :: w => if i < 4 ∧ (r = 0 ∨ i = j) then
              testWord f (step s i r) (rank s i r) ((i+1)%4) (⟨i,r,(s i).t⟩::h) w else none

theorem replayWord {f s r j h w u} (p : Reach s r j h)
    (e : testWord f s r j h w = some u) : ∃ t, Complete f t u := by
  induction w generalizing s r j h with
  | nil =>
    simp only [testWord] at e
    split at e
    · rename_i ok
      simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
        decide_eq_true_eq] at ok
      obtain ⟨⟨hr,c⟩,d⟩ := ok
      subst r
      cases e
      exact ⟨s,⟨j,p⟩,c,d⟩
    · contradiction
  | cons i w ih =>
    simp only [testWord] at e
    split at e
    · rename_i ok
      exact ih (Reach.next p ok.1 ok.2) e
    · contradiction

def triple (x y z : List Nat) : Option Card := do
  let a ← testWord F zero 0 0 [] x
  let b ← testWord G zero 0 0 [] y
  let c ← testWord H zero 0 0 [] z
  return card a b c

theorem showCard (x y z : List Nat) {v} (ok : triple x y z = some v) : Possible v := by
  unfold triple at ok
  cases h : testWord F zero 0 0 [] x with
  | none => simp [h] at ok
  | some a =>
    cases k : testWord G zero 0 0 [] y with
    | none => simp [h,k] at ok
    | some b =>
      cases m : testWord H zero 0 0 [] z with
      | none => simp [h,k,m] at ok
      | some c =>
        simp [h,k,m] at ok
        obtain ⟨_,A⟩ := replayWord Reach.initial h
        obtain ⟨_,B⟩ := replayWord Reach.initial k
        obtain ⟨_,C⟩ := replayWord Reach.initial m
        exact ⟨_,_,_,a,b,c,A,B,C,ok⟩

end Nine
