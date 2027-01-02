import Arcs

/- Combine the geometric cases with the potential inequalities, reserving 94 per prior read of z. -/
open Finset AtlasBridge.Boundary
namespace WordAnt.Ridge
open Discount Classical RoomBound Stripes
set_option autoImplicit false
set_option maxHeartbeats 3000000

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
def Advances (z : Site) (d : Dir) (i : ℤ) (s : State 5) : Prop :=
  valid z d i s → valid z d i (step RRRLL s) ∧
  cash z d i (step RRRLL s) ≤ cash z d i s + charge (RRRLL (s.phase s.site)) +
    held z d s - held z d (step RRRLL s) - (if s.site = z then 94 else 0)
theorem go0 {z : Site} {d : Dir} {i : ℤ} {s : State 5}
    (p : s.site = B z d i) (g : s.dir = turn .R d) :
    Advances z d i s := by
  have q := rule0 (zone i) (s.phase (B z d i)) (s.phase (A z d i))
  have w : (if s.site = z then (94 : ℤ) else 0) = 0 := by
    have hz : s.site = z ↔ s.site = pt z d 0 0 := by cases d <;> simp [pt]
    simp only [hz]; rw [p]
    simp [B,unique,zone,prize] <;> (try split_ifs) <;> omega
  have b : (step RRRLL s).phase (B z d i) = s.phase (B z d i) + 1 := by
    rw [changeAt,p]; simp [B,unique] <;> omega
  have h : (step RRRLL s).phase (A z d i) = s.phase (A z d i) := by
    rw [changeAt,p]; simp [B,A,unique] <;> omega
  unfold Advances
  rw [w]
  simp only [valid,cash,held,b,h,step_site,step_dir,g,p]
  cases e : RRRLL (s.phase (B z d i))
  · obtain ⟨m,t,m',t'⟩ := geom0R z d i
    simp only [m,t,m',t',e,stepOK,charge,reduceCtorEq,ite_true,ite_false] at q ⊢
    intro v
    obtain ⟨g1,g2⟩ := q v
    exact ⟨g1,by omega⟩
  · obtain ⟨m,t,m',t'⟩ := geom0L z d i
    simp only [m,t,m',t',e,stepOK,charge,reduceCtorEq,ite_true,ite_false] at q ⊢
    intro v
    obtain ⟨g1,g2⟩ := q v
    exact ⟨g1,by omega⟩

theorem go1 {z : Site} {d : Dir} {i : ℤ} {s : State 5}
    (p : s.site = B z d i) (g : s.dir = turn .L d) :
    Advances z d i s := by
  have q := rule1 (zone i) (s.phase (B z d i)) (s.phase (A z d i))
  have w : (if s.site = z then (94 : ℤ) else 0) = 0 := by
    have hz : s.site = z ↔ s.site = pt z d 0 0 := by cases d <;> simp [pt]
    simp only [hz]; rw [p]
    simp [B,unique,zone,prize] <;> (try split_ifs) <;> omega
  have b : (step RRRLL s).phase (B z d i) = s.phase (B z d i) + 1 := by
    rw [changeAt,p]; simp [B,unique] <;> omega
  have h : (step RRRLL s).phase (A z d i) = s.phase (A z d i) := by
    rw [changeAt,p]; simp [B,A,unique] <;> omega
  unfold Advances
  rw [w]
  simp only [valid,cash,held,b,h,step_site,step_dir,g,p]
  cases e : RRRLL (s.phase (B z d i))
  · obtain ⟨m,t,m',t'⟩ := geom1R z d i
    simp only [m,t,m',t',e,stepOK,charge,reduceCtorEq,ite_true,ite_false] at q ⊢
    intro v
    obtain ⟨g1,g2⟩ := q v
    exact ⟨g1,by omega⟩
  · obtain ⟨m,t,m',t'⟩ := geom1L z d i
    simp only [m,t,m',t',e,stepOK,charge,reduceCtorEq,ite_true,ite_false] at q ⊢
    intro v
    obtain ⟨g1,g2⟩ := q v
    exact ⟨g1,by omega⟩

theorem go2 {z : Site} {d : Dir} {i : ℤ} {s : State 5}
    (p : s.site = Z z d i) (g : s.dir = d) (top : RRRLL (s.phase s.site) = .R) :
    Advances z d i s := by
  have q := rule2 (zone i) (s.phase (B z d i)) (s.phase (A z d i))
  have w : (if s.site = z then (94 : ℤ) else 0) = prize (zone i) := by
    have hz : s.site = z ↔ s.site = pt z d 0 0 := by cases d <;> simp [pt]
    simp only [hz]; rw [p]
    simp [Z,unique,zone,prize]; split_ifs <;> first | rfl | omega
  have b : (step RRRLL s).phase (B z d i) = s.phase (B z d i) := by
    rw [changeAt,p]; simp [Z,B,unique] <;> omega
  have h : (step RRRLL s).phase (A z d i) = s.phase (A z d i) := by
    rw [changeAt,p]; simp [Z,A,unique] <;> omega
  unfold Advances
  rw [w]
  simp only [valid,cash,held,b,h,step_site,step_dir,g,p]
  rw [p] at top
  rw [top]
  · obtain ⟨m,t,m',t'⟩ := geom2R z d i
    simp only [m,t,m',t',stepOK,charge,reduceCtorEq,ite_true,ite_false] at q ⊢
    intro v
    obtain ⟨g1,g2⟩ := q v
    exact ⟨g1,by omega⟩

theorem go3 {z : Site} {d : Dir} {i : ℤ} {s : State 5}
    (p : s.site = Y z d i) (g : s.dir = turn .R d) (top : RRRLL (s.phase s.site) = .R) :
    Advances z d i s := by
  have q := rule3 (zone i) (s.phase (B z d i)) (s.phase (A z d i))
  have w : (if s.site = z then (94 : ℤ) else 0) = 0 := by
    have hz : s.site = z ↔ s.site = pt z d 0 0 := by cases d <;> simp [pt]
    simp only [hz]; rw [p]
    simp [Y,unique,zone,prize]; omega
  have b : (step RRRLL s).phase (B z d i) = s.phase (B z d i) := by
    rw [changeAt,p]; simp [Y,B,unique] <;> omega
  have h : (step RRRLL s).phase (A z d i) = s.phase (A z d i) := by
    rw [changeAt,p]; simp [Y,A,unique] <;> omega
  unfold Advances
  rw [w]
  simp only [valid,cash,held,b,h,step_site,step_dir,g,p]
  rw [p] at top
  rw [top]
  · obtain ⟨m,t,m',t'⟩ := geom3R z d i
    simp only [m,t,m',t',stepOK,charge,reduceCtorEq,ite_true,ite_false] at q ⊢
    intro v
    obtain ⟨g1,g2⟩ := q v
    exact ⟨g1,by omega⟩

theorem go4 {z : Site} {d : Dir} {i : ℤ} {s : State 5}
    (p : s.site = A z d i) (g : s.dir = rev d) :
    Advances z d i s := by
  have q := rule4 (zone i) (s.phase (B z d i)) (s.phase (A z d i))
  have w : (if s.site = z then (94 : ℤ) else 0) = 0 := by
    have hz : s.site = z ↔ s.site = pt z d 0 0 := by cases d <;> simp [pt]
    simp only [hz]; rw [p]
    simp [A,unique,zone,prize] <;> (try split_ifs) <;> omega
  have b : (step RRRLL s).phase (B z d i) = s.phase (B z d i) := by
    rw [changeAt,p]; simp [A,B,unique] <;> omega
  have h : (step RRRLL s).phase (A z d i) = s.phase (A z d i) + 1 := by
    rw [changeAt,p]; simp [A,unique] <;> omega
  unfold Advances
  rw [w]
  simp only [valid,cash,held,b,h,step_site,step_dir,g,p]
  cases e : RRRLL (s.phase (A z d i))
  · obtain ⟨m,t,m',t'⟩ := geom4R z d i
    simp only [m,t,m',t',e,stepOK,charge,reduceCtorEq,ite_true,ite_false] at q ⊢
    intro v
    obtain ⟨g1,g2⟩ := q v
    exact ⟨g1,by omega⟩
  · obtain ⟨m,t,m',t'⟩ := geom4L z d i
    simp only [m,t,m',t',e,stepOK,charge,reduceCtorEq,ite_true,ite_false] at q ⊢
    intro v
    obtain ⟨g1,g2⟩ := q v
    exact ⟨g1,by omega⟩

theorem go5 {z : Site} {d : Dir} {i : ℤ} {s : State 5}
    (p : s.site = A z d i) (g : s.dir = d) :
    Advances z d i s := by
  have q := rule5 (zone i) (s.phase (B z d i)) (s.phase (A z d i))
  have w : (if s.site = z then (94 : ℤ) else 0) = 0 := by
    have hz : s.site = z ↔ s.site = pt z d 0 0 := by cases d <;> simp [pt]
    simp only [hz]; rw [p]
    simp [A,unique,zone,prize] <;> (try split_ifs) <;> omega
  have b : (step RRRLL s).phase (B z d i) = s.phase (B z d i) := by
    rw [changeAt,p]; simp [A,B,unique] <;> omega
  have h : (step RRRLL s).phase (A z d i) = s.phase (A z d i) + 1 := by
    rw [changeAt,p]; simp [A,unique] <;> omega
  unfold Advances
  rw [w]
  simp only [valid,cash,held,b,h,step_site,step_dir,g,p]
  cases e : RRRLL (s.phase (A z d i))
  · obtain ⟨m,t,m',t'⟩ := geom5R z d i
    simp only [m,t,m',t',e,stepOK,charge,reduceCtorEq,ite_true,ite_false] at q ⊢
    intro v
    obtain ⟨g1,g2⟩ := q v
    exact ⟨g1,by omega⟩
  · obtain ⟨m,t,m',t'⟩ := geom5L z d i
    simp only [m,t,m',t',e,stepOK,charge,reduceCtorEq,ite_true,ite_false] at q ⊢
    intro v
    obtain ⟨g1,g2⟩ := q v
    exact ⟨g1,by omega⟩

end WordAnt.Ridge
