import Lane

/- The ten geometric cases for the six kinds of arrival in Vault.lean. -/
open Finset AtlasBridge.Boundary
namespace WordAnt.Ridge
open Discount Classical RoomBound Stripes
set_option autoImplicit false
set_option maxHeartbeats 3000000

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
theorem geom0L (z : Site) (d : Dir) (i : ℤ) :
    let p := B z d i
    let g := turn .R d
    let h := turn .L g
    mode z d i p g = 0 ∧ tip z d p g = debit (zone i) ∧
    mode z d i (ahead p h) h = 2 ∧ tip z d (ahead p h) h = 0 := by
  dsimp only
  refine ⟨?_,enter z d i,?_,?_⟩
  all_goals cases d <;> simp [mode,tip,xcoord,B,A,Z,Y,pt,rev,turn,ahead,Prod.ext_iff] <;> (try split_ifs) <;> omega
theorem geom0R (z : Site) (d : Dir) (i : ℤ) :
    let p := B z d i
    let g := turn .R d
    let h := turn .R g
    mode z d i p g = 0 ∧ tip z d p g = debit (zone i) ∧
    mode z d i (ahead p h) h = 0 ∧ tip z d (ahead p h) h = 0 := by
  dsimp only
  refine ⟨?_,enter z d i,?_,?_⟩
  all_goals cases d <;> simp [mode,tip,xcoord,B,A,Z,Y,pt,rev,turn,ahead,Prod.ext_iff] <;> (try split_ifs) <;> omega

theorem geom1L (z : Site) (d : Dir) (i : ℤ) :
    let p := B z d i
    let g := turn .L d
    let h := turn .L g
    mode z d i p g = 1 ∧ tip z d p g = 0 ∧
    mode z d i (ahead p h) h = 0 ∧ tip z d (ahead p h) h = 0 := by
  dsimp only
  all_goals cases d <;> simp [mode,tip,xcoord,B,A,Z,Y,pt,rev,turn,ahead,Prod.ext_iff] <;> (try split_ifs) <;> omega
theorem geom1R (z : Site) (d : Dir) (i : ℤ) :
    let p := B z d i
    let g := turn .L d
    let h := turn .R g
    mode z d i p g = 1 ∧ tip z d p g = 0 ∧
    mode z d i (ahead p h) h = 2 ∧ tip z d (ahead p h) h = 0 := by
  dsimp only
  all_goals cases d <;> simp [mode,tip,xcoord,B,A,Z,Y,pt,rev,turn,ahead,Prod.ext_iff] <;> (try split_ifs) <;> omega

theorem geom2R (z : Site) (d : Dir) (i : ℤ) :
    let p := Z z d i
    let g := d
    let h := turn .R g
    mode z d i p g = 2 ∧ tip z d p g = 0 ∧
    mode z d i (ahead p h) h = 3 ∧ tip z d (ahead p h) h = 0 := by
  dsimp only
  all_goals cases d <;> simp [mode,tip,xcoord,B,A,Z,Y,pt,rev,turn,ahead,Prod.ext_iff] <;> (try split_ifs) <;> omega

theorem geom3R (z : Site) (d : Dir) (i : ℤ) :
    let p := Y z d i
    let g := turn .R d
    let h := turn .R g
    mode z d i p g = 3 ∧ tip z d p g = 0 ∧
    mode z d i (ahead p h) h = 4 ∧ tip z d (ahead p h) h = 0 := by
  dsimp only
  all_goals cases d <;> simp [mode,tip,xcoord,B,A,Z,Y,pt,rev,turn,ahead,Prod.ext_iff] <;> (try split_ifs) <;> omega

theorem geom4L (z : Site) (d : Dir) (i : ℤ) :
    let p := A z d i
    let g := rev d
    let h := turn .L g
    mode z d i p g = 4 ∧ tip z d p g = 0 ∧
    mode z d i (ahead p h) h = 0 ∧ tip z d (ahead p h) h = credit (zone i) := by
  dsimp only
  have cr := cross z d i
  rw [← cr]
  have eq : turn .L (rev d) = turn .R d := by cases d <;> rfl
  have sq : ahead (A z d i) (turn .R d) = B z d (i+1) := by
    cases d <;> simp [A,B,pt,turn,ahead] <;> omega
  rw [eq,sq]
  refine ⟨?_,?_,?_,rfl⟩
  all_goals cases d <;> simp [mode,tip,xcoord,B,A,Z,Y,pt,rev,turn,ahead,Prod.ext_iff] <;> (try split_ifs) <;> omega
theorem geom4R (z : Site) (d : Dir) (i : ℤ) :
    let p := A z d i
    let g := rev d
    let h := turn .R g
    mode z d i p g = 4 ∧ tip z d p g = 0 ∧
    mode z d i (ahead p h) h = 1 ∧ tip z d (ahead p h) h = 0 := by
  dsimp only
  all_goals cases d <;> simp [mode,tip,xcoord,B,A,Z,Y,pt,rev,turn,ahead,Prod.ext_iff] <;> (try split_ifs) <;> omega

theorem geom5L (z : Site) (d : Dir) (i : ℤ) :
    let p := A z d i
    let g := d
    let h := turn .L g
    mode z d i p g = 0 ∧ tip z d p g = 0 ∧
    mode z d i (ahead p h) h = 1 ∧ tip z d (ahead p h) h = 0 := by
  dsimp only
  all_goals cases d <;> simp [mode,tip,xcoord,B,A,Z,Y,pt,rev,turn,ahead,Prod.ext_iff] <;> (try split_ifs) <;> omega
theorem geom5R (z : Site) (d : Dir) (i : ℤ) :
    let p := A z d i
    let g := d
    let h := turn .R g
    mode z d i p g = 0 ∧ tip z d p g = 0 ∧
    mode z d i (ahead p h) h = 0 ∧ tip z d (ahead p h) h = credit (zone i) := by
  dsimp only
  have cr := cross z d i
  rw [← cr]
  have eq : turn .R (d) = turn .R d := by cases d <;> rfl
  have sq : ahead (A z d i) (turn .R d) = B z d (i+1) := by
    cases d <;> simp [A,B,pt,turn,ahead] <;> omega
  rw [eq,sq]
  refine ⟨?_,?_,?_,rfl⟩
  all_goals cases d <;> simp [mode,tip,xcoord,B,A,Z,Y,pt,rev,turn,ahead,Prod.ext_iff] <;> (try split_ifs) <;> omega

end WordAnt.Ridge
