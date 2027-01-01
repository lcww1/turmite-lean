import Bias.TransportNet
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {p q : ℝ} {E T A B S U : Patch} {s : Rotor} {x y z u w c e : Cell}

variable {t : Rotor}

def slideNet (a : rising s x) (b : rising t y) : Warp s t where
  pt := Equiv.addRight (y-x)
  tileMap := Equiv.addRight (y-x)
  edge := by
    intro c u w
    have r : rising t (c+(y-x)) ↔ rising s c := by
      simp only [rising,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at *
      omega
    have l : lo t (c+(y-x)) = lo s c + (y-x) := by
      rw [lo,lo];simp only [r];split <;> simp [Prod.ext_iff];omega
    have h : hi t (c+(y-x)) = hi s c + (y-x) := by
      rw [hi,hi];simp only [r];split <;> simp [Prod.ext_iff] <;> omega
    simp only [link,Equiv.coe_addRight,l,h,add_left_inj]

theorem endValid (l : link s c x y) : rising s x := by
  rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    cases s <;> simp [hi,lo,rising] <;> split <;> simp_all <;> omega

theorem netValid (n : x ≠ y) (t : Net s A x y) : rising s x := by
  cases reverseNet t with
  | self => contradiction
  | step _ _ l => exact endValid (revBond l)

theorem boxBound (S : Patch) (x : Cell) : ∃ n : ℕ, ∀ y ∈ S, taxicab (y-x) ≤ n :=
  ⟨∑ y ∈ S, taxicab (y-x),fun _ a => Finset.single_le_sum (f:=fun y => taxicab (y-x)) (fun _ _ => Nat.zero_le _) a⟩

def Discount (p : ℝ) : Prop :=
  ∃ s x S, rising s x ∧ x ∈ S ∧ toll s p S x < 1

theorem uniformToll (hp : 0 ≤ p) (hq : p ≤ 1) (d : Discount p) :
    ∃ (n : ℕ) (a : ℝ), 0 ≤ a ∧ a < 1 ∧
    ∀ s x, rising s x → ∃ S : Patch, x ∈ S ∧ toll s p S x = a ∧
      (∀ y ∈ S, taxicab (y-x) < n) ∧
      (∀ c ∈ incident s S, taxicab (otherBank s S c-x) ≤ n) := by
  obtain ⟨t,y,U,b,m,r⟩ := d
  obtain ⟨k,h⟩ := boxBound U y
  refine ⟨k+2,toll t p U y,avPos (F:=outlets t U y) ⟨hp,hq⟩ (fun A => Finset.sum_nonneg fun _ _ => (bitRange _).1),r,?_⟩
  intro s x l
  let f := slideNet b l
  have j : f.pt y = x := by change y+(x-y) = x;abel
  let S := U.image f.pt
  have z (u) (a : u ∈ S) : taxicab (u-x) ≤ k := by
    obtain ⟨v,i,rfl⟩ := Finset.mem_image.mp a
    change taxicab (v+(x-y)-x) ≤ k
    rw [show v+(x-y)-x = v-y by abel]
    exact h v i
  refine ⟨S, j ▸ Finset.mem_image_of_mem f.pt m,
    by simpa only [j] using warpToll f U y p,fun u i => by have := z u i;omega,?_⟩
  intro c a
  have w : taxicab (lo s c-x) ≤ k ∨ taxicab (hi s c-x) ≤ k :=
    (nearEnd.mp a).imp (z _) (z _)
  unfold otherBank
  split <;> by_cases o : rising s c <;> simp [lo,hi,taxicab,o] at w ⊢ <;> omega

theorem avWider {F : Patch → ℝ} (hp : p ∈ Icc (0:ℝ) 1) (m : Monotone F) (a : E ⊆ T) :
    av p E F ≤ av p T F := by
  rw [← avProject p a]
  exact avMono hp fun A _ => m Finset.inter_subset_left

end
end TurmiteLean.Redraw.Probability.Bias
