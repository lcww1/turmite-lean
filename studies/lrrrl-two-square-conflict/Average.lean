import Conflict
namespace Pair
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def valid (f : Face) (s : Nat) : List Nat → Bool
  | [] => s == f.finalKey
  | i :: is => decide (i < 4) && go s i != 0 && valid f (go s i) is

def replay (s : Nat) : List Nat → List Event
  | [] => []
  | i :: is => event s i :: replay (go s i) is

theorem sound {f s w} (ok : valid f s w = true) : History f s (replay s w) := by
  induction w generalizing s with
  | nil =>
    simp [valid] at ok
    subst s
    exact .done
  | cons i is ih =>
    simp [valid] at ok
    exact .step ok.1.1 ok.1.2 (ih ok.2)

def worda0 : List Nat := [2, 3, 1, 2, 3, 0, 0, 2, 2, 3, 3, 3, 0, 1, 2, 3, 0, 1, 2, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3]
def a0 := replay fa.root worda0
theorem legala0 : History fa fa.root a0 := sound (by decide +kernel)
def worda1 : List Nat := [2, 3, 2, 2, 3, 1, 2, 3, 0, 0, 1, 1, 2, 3, 0, 1, 2, 1, 2, 3, 1, 2, 3, 2, 2, 3, 0, 1, 2, 3, 3, 3, 0, 3, 0]
def a1 := replay fa.root worda1
theorem legala1 : History fa fa.root a1 := sound (by decide +kernel)
def wordb0 : List Nat := [1, 2, 0, 1, 2, 3, 0, 2, 2, 3, 3, 2, 3, 0, 1, 2, 1, 1, 2, 3, 1, 2, 3, 2, 2, 3, 0, 1, 2, 1, 1, 0, 1, 0, 1]
def b0 := replay fb.root wordb0
theorem legalb0 : History fb fb.root b0 := sound (by decide +kernel)
def wordb1 : List Nat := [1, 2, 1, 1, 0, 1, 2, 3, 0, 2, 2, 2, 3, 0, 1, 2, 3, 0, 1, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 2, 3]
def b1 := replay fb.root wordb1
theorem legalb1 : History fb fb.root b1 := sound (by decide +kernel)

-- The first seven components use the short contact. The next eleven use the long one.
def arrival (f : Face) (h : List Event) (j : Nat) :=
  if j < 7 then count h f.short j else count h (4-f.short) (j-7)

theorem balanced (j : Fin 18) :
    arrival fa a0 j + arrival fa a1 j + arrival fb b0 j + arrival fb b1 j = 2 := by
  revert j
  decide +kernel

abbrev Weights := List (Fin 18 × Int)
def value (w : Weights) (f : Face) (h : List Event) : Int :=
  (w.map fun v => v.2 * (arrival f h v.1 : Int)).sum
def demand (w : Weights) : Int := (w.map Prod.snd).sum

theorem meanIdentity (w : Weights) :
    value w fa a0 + value w fa a1 + value w fb b0 + value w fb b1 = 2*demand w := by
  induction w with
  | nil => simp [value,demand]
  | cons p w ih =>
    obtain ⟨i,c⟩ := p
    have t := congrArg (fun n : Nat => c * (n : Int)) (balanced i)
    simp only [Int.natCast_add,Int.mul_add] at t
    simp only [value,demand,List.map_cons,List.sum_cons] at ih ⊢
    omega

-- No independent upper bounds for any signed linear score can yield a strict deficit.
theorem noLinearGap (w : Weights) (x y : Int)
    (A : ∀ a, History fa fa.root a → value w fa a ≤ x)
    (B : ∀ b, History fb fb.root b → value w fb b ≤ y) : demand w ≤ x+y := by
  have h := meanIdentity w
  have h0 := A a0 legala0
  have h1 := A a1 legala1
  have k0 := B b0 legalb0
  have k1 := B b1 legalb1
  omega

#print axioms balanced
#print axioms noLinearGap
end Pair
