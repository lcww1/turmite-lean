import Vault

/- Local coordinates and the signed amount carried across the edge from A to the next B. -/
open Finset AtlasBridge.Boundary
namespace WordAnt.Ridge
open Discount Classical RoomBound Stripes
set_option autoImplicit false
set_option maxHeartbeats 3000000

def zone (i : ℤ) : Zone := if i < 0 then .west else if i = 0 then .middle else .east
def mode (z : Site) (d : Dir) (i : ℤ) (p : Site) (g : Dir) : Fin 5 :=
  if p = B z d i ∧ g = turn .L d then 1 else
  if p = Z z d i ∧ g = d then 2 else
  if p = Y z d i ∧ g = turn .R d then 3 else
  if p = A z d i ∧ g = rev d then 4 else 0

def xcoord (z : Site) (d : Dir) (p : Site) : ℤ :=
  match d with
  | .N => p.1-z.1
  | .S => z.1-p.1
  | .E => p.2-z.2
  | .W => z.2-p.2

def tip (z : Site) (d : Dir) (p : Site) (g : Dir) : ℤ :=
  let i := xcoord z d p / 2
  if p = B z d i ∧ g = turn .R d then debit (zone i) else 0

def inside (z : Site) (d : Dir) (i : ℤ) (p : Site) : Prop :=
  p = B z d i ∨ p = A z d i ∨ p = Z z d i ∨ p = Y z d i

theorem disjoint {z : Site} {d : Dir} {i j : ℤ} {p : Site}
    (a : inside z d i p) (b : inside z d j p) : i = j := by
  rcases a with rfl|rfl|rfl|rfl <;> simp only [inside,B,A,Z,Y,unique] at b <;> omega

theorem enter (z : Site) (d : Dir) (i : ℤ) :
    tip z d (B z d i) (turn .R d) = debit (zone i) := by
  have eq : xcoord z d (B z d i) / 2 = i := by cases d <;> simp [xcoord,B,pt]
  simp [tip,eq]

theorem cross (z : Site) (d : Dir) (i : ℤ) :
    tip z d (B z d (i+1)) (turn .R d) = credit (zone i) := by
  rw [enter]
  unfold zone
  split_ifs <;> first | rfl | omega

theorem outMode {z : Site} {d : Dir} {i : ℤ} {p : Site} (no : ¬inside z d i p) (g : Dir) :
    mode z d i p g = 0 ∧ mode z d i (ahead p g) g = 0 := by
  simp only [inside,not_or] at no
  obtain ⟨nB,nA,nZ,nY⟩ := no
  constructor
  · simp [mode,nB,nA,nZ,nY]
  · unfold mode
    split_ifs with h h h h
    all_goals first | rfl | (obtain ⟨e,eg⟩ := h; subst g; cases d <;>
      simp [B,A,Z,Y,pt,rev,ahead,turn,Prod.ext_iff] at * <;> omega)

theorem noTip {z : Site} {d : Dir} {p : Site} (no : ∀ i, ¬inside z d i p) (g : Dir) :
    tip z d p g = 0 ∧ tip z d (ahead p g) g = 0 := by
  constructor
  · simp [tip,fun i => show p ≠ B z d i from fun e => no i (.inl e)]
  · unfold tip
    dsimp only
    split
    next h =>
      obtain ⟨e,rfl⟩ := h
      generalize xcoord _ _ _ / 2 = j at e
      exfalso
      apply no (j-1)
      right; left
      cases d <;> simp [B,A,pt,ahead,turn,Prod.ext_iff] at * <;> omega
    next => rfl

/-- Sites not read in a step keep their phases. -/
theorem changeAt (s : State 5) (p : Site) :
    (step RRRLL s).phase p = if s.site = p then s.phase p + 1 else s.phase p := by
  by_cases e : s.site = p
  · subst p; simp [step]
  · simp [step,e,Ne.symm e]

def valid (z : Site) (d : Dir) (i : ℤ) (s : State 5) :=
  Good (zone i) (s.phase (B z d i)) (s.phase (A z d i)) (mode z d i s.site s.dir)
def cash (z : Site) (d : Dir) (i : ℤ) (s : State 5) :=
  value (zone i) (s.phase (B z d i)) (s.phase (A z d i)) (mode z d i s.site s.dir)
def held (z : Site) (d : Dir) (s : State 5) := tip z d s.site s.dir

theorem idle {z : Site} {d : Dir} {i : ℤ} {s : State 5} (no : ¬inside z d i s.site) :
    (valid z d i (step RRRLL s) ↔ valid z d i s) ∧
    cash z d i (step RRRLL s) = cash z d i s ∧ 0 ≤ cash z d i s := by
  have nB : s.site ≠ B z d i := fun e => no (.inl e)
  have nA : s.site ≠ A z d i := fun e => no (.inr (.inl e))
  simp only [valid,cash,changeAt,nB,nA,ite_false,step_site,step_dir,
    (outMode no _).1,(outMode no _).2,iff_self, true_and,rule6]

end WordAnt.Ridge
