import Horizon

/- Rotate coordinates at the first record. The heading argument adapts Horizon.mate. -/
open Finset AtlasBridge.Boundary
namespace WordAnt.Ridge
open Discount (height)
open Classical RoomBound Stripes
set_option autoImplicit false
set_option maxHeartbeats 3000000

open Horizon (edgeLimit edgeR back acrossEdge sameDir another)

def rev (d : Dir) := turn .L (turn .L d)
def pt (z : Site) (d : Dir) (x y : ℤ) : Site :=
  match d with
  | .N => (z.1+x,z.2-y)
  | .E => (z.1+y,z.2+x)
  | .S => (z.1-x,z.2+y)
  | .W => (z.1-y,z.2-x)
def Z (z : Site) (d : Dir) (i : ℤ) := pt z d (2*i) 0
def Y (z : Site) (d : Dir) (i : ℤ) := pt z d (2*i+1) 0
def B (z : Site) (d : Dir) (i : ℤ) := pt z d (2*i) (-1)
def A (z : Site) (d : Dir) (i : ℤ) := pt z d (2*i+1) (-1)

theorem unique {z : Site} {d : Dir} {a b x y : ℤ} :
    pt z d a b = pt z d x y ↔ a = x ∧ b = y := by
  cases d <;> simp [pt,Prod.ext_iff] <;> omega

theorem cover (z : Site) (d : Dir) (p : Site) : ∃ x y, p = pt z d x y := by
  cases d
  · exact ⟨p.1-z.1,z.2-p.2,by simp [pt]⟩
  · exact ⟨p.2-z.2,p.1-z.1,by simp [pt]⟩
  · exact ⟨z.1-p.1,p.2-z.2,by simp [pt]⟩
  · exact ⟨z.2-p.2,z.1-p.1,by simp [pt]⟩

theorem heads {z : Site} {d g : Dir} {i : ℤ} :
    (col (rightRoom (Z z d i) g) = col (rightRoom z d) → g = d ∨ g = rev d) ∧
    (col (rightRoom (A z d i) g) = col (rightRoom z d) → g = d ∨ g = rev d) ∧
    (col (rightRoom (Y z d i) g) = col (rightRoom z d) → g = turn .R d ∨ g = turn .L d) ∧
    (col (rightRoom (B z d i) g) = col (rightRoom z d) → g = turn .R d ∨ g = turn .L d) := by
  cases d <;> cases g <;> simp [Z,Y,A,B,pt,col,rightRoom,turn,rev] <;> omega

variable {D : ℕ} {f : Site → ℤ} {pos : Bool} {s : State 5} {t : ℕ}
structure Frame (D : ℕ) (f : Site → ℤ) (pos : Bool) (s : State 5) (t : ℕ)
    (z : Site) (d : Dir) : Prop where
  axis : f = Prod.fst ∨ f = Prod.snd
  zero : ∀ p, s.phase p = 0
  before : ∀ u < t+1, height f pos (roomAt RRRLL s 0) (roomAt RRRLL s u) < (D + 2)
  site : (run RRRLL s t).site = z
  dir : (run RRRLL s t).dir = d
  last : letterAt RRRLL s t = .L
  count : visits RRRLL s t z = 3
  lvl : ∀ x y, level f pos (roomAt RRRLL s 0) (pt z d x y) = D+2+y
  high : ∀ i, D+2 ≤ height f pos (roomAt RRRLL s 0) (rightRoom (Z z d i) (rev d)) ∧
    D+2 ≤ height f pos (roomAt RRRLL s 0) (rightRoom (Y z d i) (turn .L d))

theorem makeFrame {f : Site → ℤ} (axis : f = Prod.fst ∨ f = Prod.snd) {pos : Bool}
    {s : State 5} (zero : ∀ z, s.phase z = 0) {t : ℕ}
    (before : ∀ u < t+1, height f pos (roomAt RRRLL s 0) (roomAt RRRLL s u) < (D + 2))
    (hd : (D + 2) ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s (t+1)))
    (a : letterAt RRRLL s t = .L) :
    Frame D f pos s t (run RRRLL s t).site (run RRRLL s t).dir := by
  let z := (run RRRLL s t).site
  let d := (run RRRLL s t).dir
  have e : Horizon.Edge D f pos (roomAt RRRLL s 0) z := by
    rw [roomAt_succ,ite_eq_left a] at hd
    have b := before t (by omega)
    have c : Corner z (roomAt RRRLL s t) := corner_room _ _
    change (D + 2) ≤ height f pos (roomAt RRRLL s 0) (opp z (roomAt RRRLL s t)) at hd
    rcases axis with rfl|rfl <;> cases pos <;>
      simp only [Horizon.Edge,Corner,height,opp,ite_true,Bool.false_eq_true,ite_false] at b hd c ⊢ <;> omega
  have reads : visits RRRLL s t z = 3 := by
    have h := edgeLimit axis zero before e
    change RRRLL ((run RRRLL s t).phase z) = .L at a
    rw [phase_run,zero,zero_add] at a
    interval_cases k : visits RRRLL s t z <;> first | rfl | contradiction
  obtain ⟨y,ne,fy,hy⟩ := another f axis z d
  have ey : Horizon.Edge D f pos (roomAt RRRLL s 0) y := fy.trans e
  have prior (u : ℕ) (hu : u < t+1) (eq : (run RRRLL s u).site = z) :
      0 < u ∧ (run RRRLL s u).dir = d := by
    have cu : Corner z (roomAt RRRLL s u) := eq ▸ corner_room _ _
    have ct : Corner z (roomAt RRRLL s t) := corner_room _ _
    have b := (acrossEdge axis e cu (before u (by omega))).1
    have same : roomAt RRRLL s u = roomAt RRRLL s t := by
      rcases corner_same ct cu ((col_roomAt RRRLL s t).trans (col_roomAt RRRLL s u).symm) with h|h
      · exact h
      · have := (acrossEdge axis e ct (before t (by omega))).2
        rw [h] at b
        omega
    constructor
    · by_contra! h
      rw [show u = 0 by omega] at b
      simp [height] at b; omega
    · apply sameDir z
      unfold roomAt at same
      rw [eq] at same
      exact same
  have up := edgeLimit axis zero before ey
  have forward : y = ahead z (turn .R d) := by
    rcases hy with hy|hy
    · exact hy
    exfalso
    have high : visits RRRLL s (t+1) z ≤ visits RRRLL s t y := by
      unfold visits
      apply card_le_card_of_injOn (fun u => u-1)
      · intro u hu
        obtain ⟨lt,eq⟩ := mem_filter.mp hu
        have lt := mem_range.mp lt
        obtain ⟨p,dr⟩ := prior u lt eq
        refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩
        dsimp only
        rw [hy,← eq,← dr]
        cases u with
        | zero => omega
        | succ v =>
          rw [Nat.succ_sub_one,run,step_site,step_dir]
          generalize turn _ _ = g
          cases g <;> simp [back,ahead,turn]
      · intro u hu v hv eq
        have m (u : ℕ) (h : u ∈ (range (t+1)).filter fun i => (run RRRLL s i).site = z) : 0 < u :=
          (prior u (mem_range.mp (mem_filter.mp h).1) (mem_filter.mp h).2).1
        have := m u hu
        have := m v hv
        change u-1 = v-1 at eq
        omega
    rw [visits_succ,ite_eq_left (show (run RRRLL s t).site = z from rfl)] at high
    omega
  rw [forward] at fy
  have b : height f pos (roomAt RRRLL s 0) (rightRoom z d) < (D+2) := before t (by omega)
  refine ⟨axis,zero,before,rfl,rfl,a,reads,?_,?_⟩
  · change ∀ x y, level f pos (roomAt RRRLL s 0) (pt z d x y) = D+2+y
    intro x y
    generalize d = g at fy b ⊢
    rcases axis with rfl|rfl <;> cases pos <;> cases g <;>
      simp [Horizon.Edge,level,height,pt,rightRoom,ahead,turn] at fy b e ⊢ <;> omega
  · change ∀ i, D+2 ≤ height f pos (roomAt RRRLL s 0) (rightRoom (Z z d i) (rev d)) ∧
        D+2 ≤ height f pos (roomAt RRRLL s 0) (rightRoom (Y z d i) (turn .L d))
    intro i
    generalize d = g at fy b ⊢
    rcases axis with rfl|rfl <;> cases pos <;> cases g <;>
      simp [Horizon.Edge,height,Z,Y,pt,rev,rightRoom,ahead,turn] at fy b e ⊢ <;> omega
end WordAnt.Ridge
