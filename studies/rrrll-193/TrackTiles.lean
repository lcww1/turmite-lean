import AdvanceTile

/- Use room colour and the height restriction to select the permitted arrivals. -/
open Finset AtlasBridge.Boundary
namespace WordAnt.Ridge
open Discount Classical RoomBound Stripes
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {D : ℕ} {f : Site → ℤ} {pos : Bool} {s : State 5} {t : ℕ} {z : Site} {d : Dir}

theorem central (z : Site) (d : Dir) : Z z d 0 = z := by cases d <;> simp [Z,pt]

theorem owned (F : Frame D f pos s t z d) (u : ℕ) (ut : u ≤ t) :
    (D : ℤ) < level f pos (roomAt RRRLL s 0) (run RRRLL s u).site ↔
      ∃ i, inside z d i (run RRRLL s u).site := by
  have b := F.before u (by omega)
  have c : Corner (run RRRLL s u).site (roomAt RRRLL s u) := corner_room _ _
  have upper : level f pos (roomAt RRRLL s 0) (run RRRLL s u).site ≤ (D:ℤ)+2 := by
    rcases F.axis with rfl|rfl <;> cases pos <;> simp [height,level,Corner] at c b ⊢ <;> omega
  obtain ⟨x,y,eq⟩ := cover z d (run RRRLL s u).site
  rw [eq,F.lvl] at upper ⊢
  constructor
  · intro h
    refine ⟨x/2,?_⟩
    simp only [inside,B,A,Z,Y,unique]
    omega
  · rintro ⟨i,h⟩
    simp only [inside,B,A,Z,Y,unique] at h
    omega

theorem walk (F : Frame D f pos s t z d) (u : ℕ) (ut : u < t) (i : ℤ)
    (p : inside z d i (run RRRLL s u).site) :
    Advances z d i (run RRRLL s u) := by
  have c : col (rightRoom (run RRRLL s u).site (run RRRLL s u).dir) = col (rightRoom z d) := by
    rw [← F.site,← F.dir]
    exact (col_roomAt _ _ _).trans (col_roomAt _ _ _).symm
  have b : height f pos (roomAt RRRLL s 0)
      (rightRoom (run RRRLL s u).site (run RRRLL s u).dir) < (D+2) := F.before u (by omega)
  have top (h : level f pos (roomAt RRRLL s 0) (run RRRLL s u).site = D+2) :
      letterAt RRRLL s u = .R := by
    apply Horizon.edgeR F.axis F.before ut
    cases pos <;> simp [level,Horizon.Edge] at h ⊢ <;> omega
  rcases p with p|p|p|p <;> rw [p] at c b
  · rcases heads.2.2.2 c with g|g
    · exact go0 p g
    · exact go1 p g
  · rcases heads.2.1 c with g|g
    · exact go5 p g
    · exact go4 p g
  · rcases heads.1 c with g|g
    · exact go2 p g (top (by rw [p,Z,F.lvl,add_zero]))
    · rw [g] at b; exact absurd (F.high i).1 (not_le.mpr b)
  · rcases heads.2.2.1 c with g|g
    · exact go3 p g (top (by rw [p,Y,F.lvl,add_zero]))
    · rw [g] at b; exact absurd (F.high i).2 (not_le.mpr b)

noncomputable def tiles (s : State 5) (t : ℕ) (z : Site) (d : Dir) :=
  (range (t+1)).image fun u => xcoord z d (run RRRLL s u).site / 2

theorem included {u : ℕ} (ut : u ≤ t) {i : ℤ} (p : inside z d i (run RRRLL s u).site) :
    i ∈ tiles s t z d := by
  refine mem_image.mpr ⟨u,mem_range.mpr (by omega),?_⟩
  rcases p with p|p|p|p <;> rw [p] <;> cases d <;> simp [xcoord,B,A,Z,Y,pt] <;> omega

theorem initial (F : Frame D f pos s t z d) (hd : 1 ≤ D) :
    ∀ i, ¬inside z d i s.site := by
  intro i h
  have k := (owned F 0 (Nat.zero_le _)).mpr ⟨i,h⟩
  have c : Corner (run RRRLL s 0).site (roomAt RRRLL s 0) := corner_room _ _
  rcases F.axis with rfl|rfl <;> cases pos <;> simp [level,Corner] at c k <;> omega

end WordAnt.Ridge
