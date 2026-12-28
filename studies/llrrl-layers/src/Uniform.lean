import Rings

/- The five rotations of Josh Miller's RRRLL under the atlas reflection.
The phase-one bridge of Welsh is the special case p = 1.
The uniform off-face observation is due to Tim McNamara. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Memory Short MillerMirror Filter
open Ant hiding norm step run face

def rule (p : Fin 5) : Word :=
  match p with
  | 0 => LLLRR
  | 1 => LLRRL
  | 2 => LRRLL
  | 3 => ⟨[.right,.right,.left,.left,.left], by decide⟩
  | 4 => ⟨[.right,.left,.left,.left,.right], by decide⟩

def start (p : Fin 5) : RRRLL.State := ⟨(0,0), .N, fun _ => p⟩
def world (p : Fin 5) := RRRLL.shifted 0 (start p)
def localColour (p k : Fin 5) := (k.val + 5 - p.val) % 5
def readBack (p : Fin 5) (s : RRRLL.State) : State :=
  ⟨mirror s.site, face s.heading, fun z => localColour p (s.phase (mirror z))⟩

variable (p : Fin 5)
set_option maxHeartbeats 1200000 in
theorem reflect_one (r : RRRLL.State) :
    step (rule p) (readBack p r) = readBack p (RRRLL.step r) := by
  have rot (k : Fin 5) (d : RRRLL.Dir) :
      Parity.turn (letter (rule p) (localColour p k)) (face d) = face (RRRLL.turn k d) := by
    fin_cases p <;> fin_cases k <;> cases d <;> rfl
  have inc (k : Fin 5) :
      (localColour p k + 1) % (rule p).turns.length = localColour p (k+1) := by
    fin_cases p <;> fin_cases k <;> rfl
  unfold letter at rot
  simp only [step, State.read, readBack, twice, RRRLL.step, rot, moves]
  congr 1
  funext z
  by_cases e : z = mirror r.site
  · subst z
    simp only [twice, ite_true, Function.update_self, inc]
  · have ne : mirror z ≠ r.site := fun h => e (by rw [← h, twice])
    simp only [ite_eq_right e, Function.update_of_ne ne]

theorem reflect_all (t : ℕ) : walk (rule p) blank t = readBack p (RRRLL.run (start p) t) := by
  induction t with
  | zero => fin_cases p <;> simp [walk, RRRLL.run, start, readBack, face, mirror, blank, localColour]
  | succ t ih => rw [walk, RRRLL.run, ih, reflect_one]

abbrev R := radius (rule p) blank

theorem sameRadius : R p = RRRLL.farthest (start p) := by
  funext T
  unfold R MillerMirror.radius RRRLL.farthest
  congr 1
  funext t
  simp only [pos, reflect_all, readBack, mirror, RRRLL.dist]
  simp [blank,start]

theorem lower (c : ℝ) (hc : c < 1 / Real.log (28/3)) :
    ∀ᶠ T : ℕ in atTop, c * Real.log T ≤ R p T := by
  rw [sameRadius]
  exact RRRLL.lower (start p) c hc

theorem pose : Window.PoseOK (world p) := by unfold Window.PoseOK; fin_cases p <;> decide +kernel

theorem off : Window.offFaces (world p) ⊆ {(0,0)} := by
  rintro f ⟨_, neq⟩
  by_contra h
  apply neq
  have hf : Window.faceOf (world p) ≠ f := fun e => h (show f = (0,0) from e.symm)
  rw [ite_eq_right hf]
  fin_cases p <;> norm_num [degree, Window.marked, world, RRRLL.shifted, start]

end TurmiteLean.Highways.Uniform
