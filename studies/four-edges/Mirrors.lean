import Power

/- The reflected tile at (x,y) is (x,-1-y). A north-facing return does
not in general restore equality of the next turn at reflected sites. -/
namespace TurmiteLean.Highways.Short
open Memory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def Reflects (w : Word) (t : Nat) : Prop :=
  ∀ x y : Int, letter w (ink w blank t (x,y)) = letter w (ink w blank t (x,-1-y))

def FailsAt (w : Word) (t : Nat) : Prop :=
  pos w blank t = (0,0) ∧ dir w blank t = .north ∧ ¬Reflects w t

private theorem witness (w : Word) (t : Nat) (x y : Int)
    (h : pos w blank t = (0,0) ∧ dir w blank t = .north ∧
      letter w (ink w blank t (x,y)) ≠ letter w (ink w blank t (x,-1-y))) : FailsAt w t :=
  ⟨h.1,h.2.1,fun sym => h.2.2 (sym x y)⟩

theorem short_failures : FailsAt LRL 16 ∧ FailsAt LRR 56 ∧ FailsAt LRLL 16 ∧ FailsAt LRRR 48 :=
  ⟨witness _ _ 1 1 (by decide +kernel),witness _ _ 0 0 (by decide +kernel),
   witness _ _ 1 1 (by decide +kernel),witness _ _ 0 0 (by decide +kernel)⟩

def LLLRR : Word := ⟨[.left,.left,.left,.right,.right],by decide⟩
def LLRRL : Word := ⟨[.left,.left,.right,.right,.left],by decide⟩
def LLRRR : Word := ⟨[.left,.left,.right,.right,.right],by decide⟩
def LRRLL : Word := ⟨[.left,.right,.right,.left,.left],by decide⟩
def LRRRL : Word := ⟨[.left,.right,.right,.right,.left],by decide⟩

theorem phase_failures : FailsAt LLLRR 304 ∧ FailsAt LLRRL 336 ∧ FailsAt LLRRR 52 ∧
    FailsAt LRRLL 312 ∧ FailsAt LRRRL 200 :=
  ⟨witness _ _ 1 1 (by decide +kernel),witness _ _ 1 1 (by decide +kernel),
   witness _ _ 0 0 (by decide +kernel),witness _ _ (-2) 1 (by decide +kernel),
   witness _ _ (-1) 1 (by decide +kernel)⟩

#print axioms short_failures
#print axioms phase_failures
end TurmiteLean.Highways.Short
