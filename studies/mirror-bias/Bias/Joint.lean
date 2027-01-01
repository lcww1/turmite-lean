import Bias.Rate
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}
open Paired
open scoped symmDiff

def trunc (s : Finset Cell) (f : Tiles) : Tiles :=
  fun c => if upper c ∈ s then f (upper c) else .right

def Loop (r : Tiles) := Circuit (follow r home) 0 (period r) r

theorem truncLoop (s : Finset Cell) (f : Tiles) : Loop (trunc s f) := by
  let r := trunc s f
  have sym : ∀ c, r (mirror c) = r c := by simp [r,trunc,upper_mirror]
  have ext (c : Cell) (h : c ∉ (s ∪ s.image mirror).toList) : r c = .right := by
    apply ite_eq_right
    intro e
    apply h
    rw [Finset.mem_toList,Finset.mem_union]
    unfold upper at e
    split at e
    · exact .inl e
    · exact .inr (Finset.mem_image.mpr ⟨_,e,mirror_twice _⟩)
  obtain ⟨i,j,k⟩ := period_spec (contour_closes r _ _ ext home)
  exact ⟨⟨i,j,k⟩,sym,by simp⟩

theorem truncEvent {x y} (u : Up x) {f} (a : f ∈ event x y) :
    ∃ d : Finset Cell, ∀ s : Finset Cell, d ⊆ s → trunc s f ∈ event x y := by
  obtain ⟨d,b,c,h⟩ := local_up a.2
  refine ⟨(x ∪ d).image Prod.fst, fun s hs => ?_⟩
  have g : trunc s f ∈ fits (x ∪ d) := by
    intro i hi
    have e : 0 ≤ i.1.2 ∧ f i.1 = i.2 :=
      (Finset.mem_union.mp hi).elim (fun t => ⟨u _ t,a.1 _ t⟩) (fun t => ⟨b _ t,c _ t⟩)
    simp [trunc,show upper i.1 = i.1 from ite_eq_left e.1,hs (Finset.mem_image_of_mem _ hi),e.2]
  exact ⟨fun _ i => g _ (Finset.mem_union_left _ i),
    h _ (fun _ i => g _ (Finset.mem_union_right _ i))⟩

theorem joint {x y z} (u : Up x) {f g} (a : f ∈ event x y) (b : g ∈ event x z)
    (c : Cell) (p : 0 ≤ c.2) (same : ∀ i, i ≠ c → f i = g i) :
    ∃ r s, Loop r ∧ Loop s ∧ r ∈ event x y ∧ s ∈ event x z ∧
    r c = f c ∧ s c = g c ∧ r (0,0) = f (0,0) ∧ s (0,0) = g (0,0) ∧
    ∀ i : Cell, 0 ≤ i.2 → i ≠ c → r i = s i := by
  obtain ⟨d,h⟩ := truncEvent u a
  obtain ⟨e,k⟩ := truncEvent u b
  let T := insert c (insert (0,0) (d ∪ e))
  have eq (i) (y : 0 ≤ i.2) (m : i ∈ T) (v : Tiles) : trunc T v i = v i := by
    simp [trunc,show upper i = i from ite_eq_left y,m]
  refine ⟨trunc T f,trunc T g,truncLoop _ _,truncLoop _ _,h _ ?_,k _ ?_,
    eq c p (by simp [T]) f,eq c p (by simp [T]) g,eq _ (by simp) (by simp [T]) f,
    eq _ (by simp) (by simp [T]) g,?_⟩
  · intro i hi; simp [T,hi]
  · intro i hi; simp [T,hi]
  intro i y ne
  simp [trunc,show upper i = i from ite_eq_left y,same _ ne]

theorem homeTwice {x y : Mask} {r : Tiles} (C : Loop r) (e : r ∈ event x y)
    (h : (0,0) ∉ x.image Prod.fst) :
    OnContour r (flip home) ↔ (0,0) ∉ y.image Prod.fst := by
  obtain ⟨_,b,d⟩ := arc_counts C.closed C.sym
  rw [b.unique e.2] at d
  have t := d home.1 (r home.1)
  rw [passes_two r proper_home,ind_true (show OnContour r home from ⟨0,rfl⟩),
    Finset.mem_symmDiff] at t
  have q : (home.1,r home.1) ∉ x := fun i => h (Finset.mem_image_of_mem _ i)
  have m : (0,0) ∈ y.image Prod.fst ↔ (home.1,r home.1) ∈ y := by
    constructor
    · intro a
      obtain ⟨⟨c,z⟩,i,j⟩ := Finset.mem_image.mp a
      change c = home.1 at j
      subst c
      rw [show r home.1 = z from matching e _ i]
      exact i
    · exact fun i => Finset.mem_image_of_mem _ i
  rw [m]
  have up : 0 ≤ home.1.2 := by simp [home]
  by_cases s : OnContour r (flip home)
  · rw [ind_true s] at t
    simp [s];simp [up,q] at t;exact t
  · rw [ind_false s] at t
    simp [s];simp [up,q] at t;exact t

end
end TurmiteLean.Redraw.Probability.Bias
