import Sharp
/-!
If the gap between the two passages has no other switch at or beyond
the same ring, the nearest inward ring supplies two different switches.
Disjoint time intervals prevent double use at a fixed cut.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window
open scoped Classical

def row (i : ℕ) := Ant.norm (faceOf (w i))
def ringAt (i : ℕ) := shell (point i)

theorem stayRow {i : ℕ} (a : ¬ switch i) : row (i+1) = row i := by
  rw [row,row]
  exact congrArg Ant.norm (stay (show On (faceOf (w i)) (w i).d i from ⟨rfl,rfl⟩) a).1

theorem across {i : ℕ} (a : switch i) :
    (row i = ringAt i ∧ row (i+1)+1 = ringAt i) ∨
    (row i+1 = ringAt i ∧ row (i+1) = ringAt i) := by
  have u : diag (point i) % 2 = axis (w i).d := pose_walk pose i
  change (Ant.norm (nw (point i) (w i).d) = shell (point i) ∧
    Ant.norm (nw (go (point i) (out (w i))) (out (w i))) + 1 = shell (point i)) ∨
    (Ant.norm (nw (point i) (w i).d)+1 = shell (point i) ∧
    Ant.norm (nw (go (point i) (out (w i))) (out (w i))) = shell (point i))
  rw [out,ite_eq_right (Nat.not_lt_of_ge a)]
  have h : ∀ (x : P) (d : Dir), diag x % 2 = axis d →
    (nw x d = outer x ∧ nw (go x (left d)) (left d) = inner x) ∨
    (nw x d = inner x ∧ nw (go x (left d)) (left d) = outer x) := by
    intro x d a
    cases d <;> simp [axis] at a <;> unfold outer inner <;>
      split <;> simp [ends,a,nw,go,left]
  have m := (geometry (point i)).2.1
  have n := (geometry (point i)).2.2.1
  rcases h (point i) (w i).d u with ⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨by rw [x,m],by rw [y,n]⟩
  · exact .inr ⟨by rw [x,n],by rw [y,m]⟩

structure Gap (d t : ℕ) (g : Frame) (i j : ℕ) : Prop where
  first : g.Pass 3 i
  second : g.Pass 4 j
  lt : i+1 < j
  done : j+1 < t
  height : Ant.norm g.f = d+2
  enter : ringAt j = d+2
  exit : ringAt (i+1) = d+2
  quiet : ∀ u, i+1 < u → u < j → switch u → ringAt u < d+2

variable {d t i j u v : ℕ} {g l : Frame}

theorem flat (p : i ≤ j) (h : ∀ k, i ≤ k → k < j → ¬ switch k) : row i = row j := by
  induction j,p using Nat.le_induction with
  | base => rfl
  | succ j p ih => rw [stayRow (h j p (by omega))];exact ih (fun k e a => h k e (by omega))

theorem Gap.collect (a : Gap d t g i j) :
    ∃ x y, i+1 < x ∧ x < y ∧ y < j ∧ ringAt x = d+1 ∧ switch x ∧ ringAt y = d+1 ∧ switch y := by
  obtain ⟨u,v,r,s,h,b,c,_⟩ := Frame.detour a.first a.second a.lt
  have start : row (i+2) = d+1 := by
    change row (i+1+1) = d+1
    have z := across a.first.switchB
    have w : row (i+1) = d+2 := (congrArg Ant.norm a.first.onB.1).trans a.height
    have := a.exit
    omega
  have last : row j = d+1 := by
    have z := across a.second.switchA
    have w : row (j+1) = d+2 := (congrArg Ant.norm a.second.onB.1).trans a.height
    have := a.enter
    omega
  let f := (Finset.Ico (i+2) j).filter switch
  have hu : u ∈ f := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨r,by omega⟩,b⟩
  have hv : v ∈ f := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,h⟩,c⟩
  have nz : f.Nonempty := ⟨u,hu⟩
  let x := f.min' nz
  let y := f.max' nz
  have hx : x ≤ u := Finset.min'_le f u hu
  have hy : v ≤ y := Finset.le_max' f v hv
  obtain ⟨px,bx⟩ := Finset.mem_filter.mp (show x ∈ f from Finset.min'_mem _ _)
  obtain ⟨py,byy⟩ := Finset.mem_filter.mp (show y ∈ f from Finset.max'_mem _ _)
  obtain ⟨xl,xr⟩ := Finset.mem_Ico.mp px
  obtain ⟨yl,yr⟩ := Finset.mem_Ico.mp py
  have h1 : row (i+2) = row x := flat xl (by
    intro k m n p
    exact (Nat.not_le_of_gt n) (Finset.min'_le f k
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨m,by omega⟩,p⟩)))
  have h2 : row (y+1) = row j := flat yr (by
    intro k m n p
    exact (Nat.not_le_of_gt m) (Finset.le_max' f k
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,n⟩,p⟩)))
  have := a.quiet x (by omega) xr bx
  have := a.quiet y (by omega) yr byy
  have := across bx
  have := across byy
  exact ⟨x,y,by omega,by omega,yr,by omega,bx,by omega,byy⟩

end TurmiteLean.Highways.PhaseOne.Returns
