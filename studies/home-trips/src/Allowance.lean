import Heights
import SixFaces
/-! The companion exact-depth criterion needs a two-face allowance already on
the blank walk to 328. Its proof uses no per-face allocation. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset Filter Asymptotics
open scoped Classical

def Allow (b d t : ℕ) : Prop := (leaders d t).card ≤ (reached d t).card + b

theorem face_count (d t : ℕ) : ((thirds d t).image outer).card = (leaders d t).card := by
  have e : (thirds d t).image outer = ((thirds d t).image owner).image Frame.f := by
    rw [image_image]; rfl
  have b : Set.InjOn Frame.f ↑((thirds d t).image owner) := by
    intro g hg l hl p
    obtain ⟨x,_,rfl⟩ := mem_image.mp hg
    obtain ⟨y,_,rfl⟩ := mem_image.mp hl
    exact faithful (aligned _) (aligned _) p
  rw [e,card_image_of_injOn b,← cover_leaders,card_image_of_injOn (one_leader _ _)]

theorem data328 :
    ((thirds 1 328).image outer).card = 10 ∧
      (reached 1 328).card = 8 := by
  decide +kernel

theorem necessary (b : ℕ) : Allow b 1 328 ↔ 2 ≤ b := by
  unfold Allow
  rw [← face_count,data328.1,data328.2]
  omega

theorem price {b d t : ℕ} (h : Allow b d t) : Budget.Paid 2 (4*b) d t := by
  have u := thirds_upper d t
  have a := two_sites d t
  have v := twice d t
  unfold Allow at h
  unfold Budget.Paid
  omega

theorem growth_by_allowance (b : ℕ)
    (h : ∀ d t, (∃ z ∈ leaders d t, whenRead z 3 = t) → Allow b d t) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  have paid (d t : ℕ) : Budget.Paid 2 (4*b) d t :=
    price (at_changes (d:=d) d t (fun a n => a ≤ n+b) (by simp) (by intros; omega)
      (fun i _ => h d i))
  apply Budget.budget_iff.mp
  refine ⟨2,4*b,1,0,fun t _ => ?_⟩
  simp only [one_mul, Nat.add_zero]
  generalize R t = n
  induction n with
  | zero => omega
  | succ i ih => rw [Budget.tally,ite_eq_left (paid i t)]; omega

end TurmiteLean.Highways.PhaseOne.Returns.Home
