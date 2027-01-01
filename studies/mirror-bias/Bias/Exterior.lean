import Bias.Memory
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {s : Rotor} {i : ℕ} {x : Mask} {A : Finset Cell}

theorem seedHome (h : Stored s i x A) : corner s home ∈ A := by
  have a := seedCorner h (show home.1 ∈ rect i by simp [home,rect];omega)
  rcases cornerEntry s proper_home with e|e
  · rw [e];exact a.1
  · rw [e];exact a.2

theorem stayHome (h : Stored s i x A) {z} (p : Walk f home z) (u : ¬ leaves i f) :
    addArc s A f = A := by
  apply Finset.union_eq_left.mpr
  intro a ha
  obtain ⟨j,l,rfl⟩ := Finset.mem_image.mp ha
  cases j with
  | zero => exact seedHome h
  | succ j =>
    have t : j < spanOf f := by simp at l;omega
    have d : (path f j).1 ∈ rect i := by
      by_contra b
      exact u ⟨_,⟨j,rfl,fun k hk => (validArc p).1.top k (by omega)⟩,b⟩
    exact afterCorner f (proper_follow f j) (seedCorner h d)

def graft (i : ℕ) (x : Mask) (u g : Tiles) := board x (weave (rect i) (g,u))

theorem graftInside (x : Mask) (u g : Tiles) (i : ℕ) :
    leaves i (graft i x u g) ↔ leaves i (board x u) := by
  have a (c) (d : c ∈ rect i) : graft i x u g c = board x u c := by
    simp [graft,board,force,weave,d]
  exact ⟨decidedInside (fun c m => (a c m).symm),decidedInside a⟩

/-- For comparison g is a complete fresh plane. Its interior values may
enlarge a cluster but none is needed to justify an exterior move. -/
theorem freshCover (h : Stored s i x A) (u g : Tiles)
    (p : graft i x u g ∈ fits x) :
    ∀ b ∈ addArc s A (graft i x u g), ∃ a ∈ A, Joined s g a b := by
  let r := graft i x u g
  intro b hb
  rcases Finset.mem_union.mp hb with k|k
  · exact ⟨_,k,.here⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp k
  refine reached (j:=j) (f:=r) (A:=(A : Set Cell)) (seedHome h) ?_
  intro n _ _ q t
  apply afterCorner (s:=s) (A:=A) r (proper_follow r n)
  let c := (path r n).1
  change r c = s at q
  change g c ≠ s at t
  by_cases d : c ∈ rect i
  · exact seedCorner h d
  by_cases l : pinned c x
  · apply h.2
    rw [← q]
    exact pinFits p l
  have a : r c = g c := by
    unfold pinned at l
    simp [r,graft,board,force,weave,l,d]
  exact (t (a.symm.trans q)).elim

end
end TurmiteLean.Redraw.Probability.Bias
