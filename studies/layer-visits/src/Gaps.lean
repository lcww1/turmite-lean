import Equivalent

/-!
Two ways of testing the one-layer condition. A verified prefix persists
even if the ant never returns. A sufficiently short maximum absence
certifies the prefix using only interval hits.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Window (weight windowTime faceOf walk)
variable (p : Fin 5)

theorem persists {r t T : ℕ} (a : Heavy p r t) (h : t ≤ T) : Heavy p r T := by
  classical
  refine lt_of_lt_of_le a ?_
  unfold visits windowTime
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

def Prepared (t m : ℕ) := ∀ r, 1 ≤ r → r ≤ m → Heavy p r t

theorem quarter_ready {m t T : ℕ} (a : Prepared p t m) (h : t ≤ T)
    (hp : 1 ≤ R p T) (fit : R p T ≤ 4*m) : Heavy p ((R p T+3)/4) T :=
  persists p (a _ (by omega) (by omega)) h

/-- Every full block of G successive pre-turn instants meets the layer. -/
def GapBound (r T G : ℕ) := ∀ s, s+G ≤ T →
    ∃ u, s ≤ u ∧ u < s+G ∧ faceOf (walk (world p) u) ∈ band r 0

theorem enough_blocks {r T G m : ℕ} (a : GapBound p r T G) (h : m*G ≤ T) :
    m ≤ visits p r 0 T := by
  classical
  have ex : ∀ i : Fin m, ∃ u, i.val * G ≤ u ∧ u < (i.val+1)*G ∧
      faceOf (walk (world p) u) ∈ band r 0 := by
    intro i
    rw [Nat.succ_mul]
    exact a _ (by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ i.isLt).trans h)
  choose f hf using ex
  have strict : StrictMono f := by
    intro x y xy
    exact lt_of_lt_of_le (hf x).2.1 ((Nat.mul_le_mul_right G
      (show x.val+1 ≤ y.val from xy)).trans (hf y).1)
  have sub : Finset.univ.image f ⊆
      (Finset.range T).filter (fun u => faceOf (walk (world p) u) ∈ band r 0) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    have ht := lt_of_lt_of_le (hf i).2.1 ((Nat.mul_le_mul_right G i.isLt).trans h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,(hf i).2.2⟩
  have c := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ strict.injective,Finset.card_univ,Fintype.card_fin] at c
  exact c

theorem of_gap {r T G : ℕ} (a : GapBound p r T G)
    (h : (19600 * weight p.val * r + 351)*G ≤ T) : Heavy p r T :=
  enough_blocks p a h

theorem gap_test (test : ∃ k b : ℕ, ∀ T, First p T → b < R p T →
    ∃ r G, R p T ≤ k*r ∧ GapBound p r T G ∧ (19600*weight p.val*r+351)*G ≤ T) :
    Frequent p := by
  obtain ⟨k,b,c⟩ := test
  refine ⟨k,b,fun T ft hb => ?_⟩
  obtain ⟨r,G,h,v,w⟩ := c T ft hb
  exact ⟨r,h,of_gap p v w⟩

end TurmiteLean.Highways.Uniform
