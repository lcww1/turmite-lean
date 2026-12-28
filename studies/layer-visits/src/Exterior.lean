import LayerTest

/-!
A finite bound on all time outside a chosen face layer, from the visits
to that layer alone and the observed maximum site radius. Uses Josh Miller's
Window.faceSet_window (MIT) and the uniform-phase bridge.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Ant hiding box norm outside
open Window
open PhaseOne (box box_size outside)
variable (p : Fin 5)

noncomputable def H (r T : ℕ) := windowTime (outside r) (world p) T

theorem split_time (r T : ℕ) :
    H p r T = visits p r 0 T + H p (r+1) T := by
  classical
  unfold H visits windowTime
  rw [← Finset.card_union_of_disjoint]
  · apply congrArg Finset.card
    ext t
    rw [Finset.mem_union]
    constructor
    · intro h
      obtain ⟨ht,k⟩ := Finset.mem_filter.mp h
      change r ≤ Ant.norm (faceOf (walk (world p) t)) at k
      by_cases a : r = Ant.norm (faceOf (walk (world p) t))
      · left; exact Finset.mem_filter.mpr ⟨ht,⟨k,a.ge⟩⟩
      · right; exact Finset.mem_filter.mpr ⟨ht,Nat.lt_of_le_of_ne k a⟩
    · rintro (h|h)
      · obtain ⟨ht,k⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨ht,k.1⟩
      · obtain ⟨ht,k⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨ht, Nat.le_of_succ_le k⟩
  · rw [Finset.disjoint_left]
    intro t ht hu
    have b := (Finset.mem_filter.mp ht).2
    have c := (Finset.mem_filter.mp hu).2
    exact Nat.not_succ_le_self r (Nat.le_trans c b.2)

theorem pose_at (t : ℕ) :
    (walk (world p) t).p = (RRRLL.run (start p) t).site := by
  simpa only [world,add_zero] using ((RRRLL.rel_shifted 0 (start p)).run t).site

theorem distance {T t : ℕ} (ht : t ≤ T) :
    Ant.norm (RRRLL.run (start p) t).site ≤ R p T := by
  rw [sameRadius]
  have a : RRRLL.dist (RRRLL.run (start p) t).site (start p).site ≤
      RRRLL.farthest (start p) T := Finset.le_sup
        (f := fun u => RRRLL.dist (RRRLL.run (start p) u).site (start p).site)
        (Finset.mem_range.mpr (by omega : t < T+1))
  simpa [start, RRRLL.dist, Ant.norm] using a

theorem read_box (T : ℕ) : sitesRead (world p) T ⊆ box (R p T + 1) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
  rw [pose_at]
  have h := distance p (Finset.mem_range.mp ht).le
  simp only [box, Finset.mem_product, Finset.mem_Icc, Ant.norm] at *
  omega

theorem tail_bound (r T : ℕ) :
    (H p r T : ℝ) ≤ 50 * visits p r 0 T + 98 * weight p.val * ((R p T : ℝ)+1)^2 + 350 := by
  classical
  have dis : Disjoint (outside (r+1)) (offFaces (world p)) := by
    refine Set.disjoint_left.mpr ?_
    intro f a b
    have e : f = (0,0) := off p b
    change r+1 ≤ Ant.norm f at a
    simp [e,Ant.norm] at a
  have a := faceSet_window _ (pose p) _ dis T
  have b : (windowTime (expand (outside (r+1))) (world p) T : ℝ) ≤ H p r T := by
    exact_mod_cast windowTime_mono (expand_far r) (world p) T
  have u : stock (outside (r+1)) (world p) T ≤
      4*(R p T+1)*(R p T+1)*weight p.val := by
    let s := (sitesRead (world p) T).filter (Touches (outside (r+1)))
    have sub : s ⊆ box (R p T + 1) :=
      (Finset.filter_subset _ _).trans (read_box p T)
    have card := Finset.card_le_card sub
    rw [box_size] at card
    change (∑ _ ∈ s, weight p.val) ≤ _
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ card
  have c : (stock (outside (r+1)) (world p) T : ℝ) ≤
      4*((R p T:ℝ)+1)*(R p T+1)*weight p.val := by exact_mod_cast u
  have e : (H p r T:ℝ) = visits p r 0 T + (H p (r+1) T:ℝ) := by exact_mod_cast split_time p r T
  unfold H at *
  linarith

end TurmiteLean.Highways.Uniform
