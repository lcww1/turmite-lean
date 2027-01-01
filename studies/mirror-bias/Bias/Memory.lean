import Bias.Planar
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

/-- The two endpoints of the s-bond of every interior tile. -/
def baseCorners (s : Rotor) (i : ℕ) :=
  (rect i).image (lo s) ∪ (rect i).image (hi s)

/-- Both the entry corner and the corner after the final turn are included. -/
def arcCorners (s : Rotor) (f : Tiles) :=
  (Finset.range (spanOf f+1)).image fun j => corner s (path f j)

def addArc (s : Rotor) (A : Finset Cell) (f : Tiles) := A ∪ arcCorners s f

def Stored (s : Rotor) (i : ℕ) (x : Mask) (A : Finset Cell) : Prop :=
  baseCorners s i ⊆ A ∧ ∀ c, (c,s) ∈ x → lo s c ∈ A ∧ hi s c ∈ A

theorem seedCorner {A : Finset Cell} {x i s} (h : Stored s i x A) {c} (e : c ∈ rect i) :
    lo s c ∈ A ∧ hi s c ∈ A :=
  ⟨h.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ e)),
   h.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ e))⟩

theorem cornerEntry (s : Rotor) {p : Position} (h : Proper p) :
    corner s p = lo s p.1 ∨ corner s p = hi s p.1 := by
  obtain ⟨⟨x,y⟩,d⟩ := p
  cases d <;> cases s <;> simp [Proper,Percolation.corner,lo,hi,rising] at * <;> split_ifs <;> simp_all

theorem openTile (s : Rotor) (f : Tiles) {p : Position} (h : Proper p) (u : f p.1 = s) :
    link s p.1 (corner s p) (corner s (next f p)) := by
  obtain ⟨⟨x,y⟩,d⟩ := p
  change f (x,y) = s at u
  cases d <;> cases s <;> simp [Proper,Percolation.corner,lo,hi,rising,link,next,u,Parity.turn,
    Parity.turnLeft,Parity.turnRight,neighbour] at * <;> split_ifs <;> simp_all

theorem afterCorner {A : Finset Cell} {s} {p : Position} (f : Tiles) (h : Proper p)
    (d : lo s p.1 ∈ A ∧ hi s p.1 ∈ A) : corner s (next f p) ∈ A := by
  rcases tile s f p h with e | ⟨_,⟨_,e⟩|⟨e,_⟩⟩
  · rw [e]
    rcases cornerEntry s h with m|m <;> rw [m];exact d.1;exact d.2
  · rw [e];exact d.2
  · rw [e];exact d.1

theorem arcMem {j : ℕ} (s : Rotor) (h : j ≤ spanOf f) : corner s (path f j) ∈ arcCorners s f :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))

theorem hitIndex {z} (p : Walk f home z) {c} (h : Hit f c) :
    ∃ j < spanOf f, (path f j).1 = c := by
  obtain ⟨j,e,m⟩ := h
  exact ⟨j,lt_of_not_ge fun a => (not_lt_of_ge (m _ a)) (validArc p).1.stop,e⟩

theorem remember {x y : Mask} {s i A} (h : Stored s i x A) (e : f ∈ event x y) :
    Stored s i y (addArc s A f) := by
  have m : A ⊆ addArc s A f := Finset.subset_union_left
  refine ⟨h.1.trans m,?_⟩
  intro c t
  by_cases u : (c,s) ∈ x
  · exact ⟨m (h.2 c u).1,m (h.2 c u).2⟩
  have a : Hit f c := hitOfChange e.2 (Finset.mem_symmDiff.mpr (.inr ⟨t,u⟩))
  obtain ⟨j,l,rfl⟩ := hitIndex e.2 a
  have q : corner s (path f j) ∈ addArc s A f := Finset.mem_union_right _ (arcMem s l.le)
  have w : corner s (next f (path f j)) ∈ addArc s A f :=
    Finset.mem_union_right _ (arcMem (j:=j+1) s l)
  rcases openTile s f (proper_follow f j) (matching e _ t) with ⟨k,b⟩|⟨b,k⟩
  · exact ⟨k ▸ q,b ▸ w⟩
  · exact ⟨b ▸ w,k ▸ q⟩

end
end TurmiteLean.Redraw.Probability.Bias
