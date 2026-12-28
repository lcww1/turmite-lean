import Payments

/- The 5 by 5 patch at site record 34, x increasing, y decreasing.
The recorded occurrence is numerical. The obstruction for any such patch is formal. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Ant hiding norm shell box
open MillerMirror

def focus : P := (-1,-3)
def closeCorners (f g : P) :=
  decide ((f.1-g.1).natAbs ≤ 1 ∧ (f.2-g.2).natAbs ≤ 1)
def two (x y : P) :=
  closeCorners (ends x).1 (ends y).1 || closeCorners (ends x).1 (ends y).2 ||
  closeCorners (ends x).2 (ends y).1 || closeCorners (ends x).2 (ends y).2

theorem bounds (y : P) (h : two focus y = true) :
    -3 ≤ y.1 ∧ y.1 ≤ 1 ∧ -5 ≤ y.2 ∧ y.2 ≤ -1 := by
  have e : ends focus = ((-1,-3),(-2,-4)) := by decide
  simp only [two,e, Bool.or_eq_true, closeCorners, decide_eq_true_eq] at h
  unfold ends at h
  split at h <;> simp only [nw] at h <;> omega

def patch : List (List ℕ) :=
  [[2,0,4,4,0],[0,4,4,0,0],[4,4,4,0,0],[3,2,1,2,0],[1,3,2,0,4]]
def inkAt (y : P) := (patch[(y.2+5).toNat]?.getD [])[(1-y.1).toNat]?.getD 0

def Present (s : State) := ∀ y : P, -3 ≤ y.1 → y.1 ≤ 1 → -5 ≤ y.2 → y.2 ≤ -1 →
    s.symbols (mirror y) = inkAt y

set_option maxHeartbeats 900000 in
theorem empty_source (y : P) (h : two focus y = true) (a : 4 ≤ shell y) :
    0 ≤ value (inkAt y) := by
  obtain ⟨l,u,m,v⟩ := bounds y h
  rcases y with ⟨x,y⟩
  simp only at l u m v
  revert h a
  interval_cases x <;> interval_cases y <;> decide +kernel

set_option maxRecDepth 8192 in
theorem obstruction34 (s : State) (b : Present s) (f : P → P → ℕ)
    (a : Allocation s 34 f) : ∃ y ∈ domain 34, f focus y ≠ 0 ∧ two focus y = false := by
  have inBox : focus ∈ domain 34 := (box_iff focus (34+1)).mpr (by decide)
  have pay := a.covers focus inBox
  have colour : amount s focus = 2 := by
    unfold amount
    rw [b focus (by decide) (by decide) (by decide) (by decide)]
    rfl
  by_contra! no
  have zero : (∑ y ∈ domain 34, (f focus y : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    by_contra nz
    have nn : f focus y ≠ 0 := by omega
    have k := no y hy nn
    have close : two focus y = true := by simpa using k
    have rad : 4 ≤ shell y := by
      have dir := a.direction focus inBox y hy nn
      rwa [show min (shell focus) ((34+1)/2) = 4 by decide] at dir
    have v := empty_source y close rad
    obtain ⟨e1,e2,e3,e4⟩ := bounds y close
    have g : 0 ≤ amount s y := by unfold amount; rw [b y e1 e2 e3 e4]; exact v
    have one : (f focus y : ℤ) ≤ ∑ x ∈ domain 34, (f x y : ℤ) :=
      Finset.single_le_sum (f := fun x => (f x y : ℤ)) (fun x _ => Int.natCast_nonneg _) inBox
    have := a.funds y hy
    omega
  omega

#print axioms empty_source
#print axioms obstruction34
end TurmiteLean.Highways.PhaseOne
