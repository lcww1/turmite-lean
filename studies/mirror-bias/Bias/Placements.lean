import Bias.Rays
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
variable {m n : ℕ} {i j : ℤ} {a b d : Cell}

variable {k : ℕ}

def place (x : Cell) := (2*x.1,2*x.2)

def relocate (x : Cell) : Warp .right .right :=
  slideNet (x:=(0,0)) (y:=place x) (by simp [rising]) (by simp [rising,place])

theorem placeV (z x : Cell) : (relocate x).pt z = z + place x := by
  change z+(place x-(0,0)) = _
  have z₀ : ((0,0) : Cell) = 0 := rfl
  rw [z₀,sub_zero]

theorem placeE (z x : Cell) : (relocate x).tileMap z = z + place x := placeV z x

theorem placeInjective (z : Cell) : Function.Injective (fun x => (relocate x).tileMap z) := by
  intro x y a
  simp [placeE,place,Prod.ext_iff] at a
  ext <;> omega

theorem fitV (a : x ∈ squareV k) (b : m+2*k ≤ n) :
    (squareV m).image (relocate x).pt ⊆ squareV n := by
  intro y u
  obtain ⟨z,r,rfl⟩ := Finset.mem_image.mp u
  rw [sqV] at a r ⊢
  simp only [placeV,place,Prod.fst_add,Prod.snd_add];omega

theorem fitE (a : x ∈ squareV k) (b : m+2*k ≤ n) :
    (squareE m).image (relocate x).tileMap ⊆ squareE n := by
  intro y u
  obtain ⟨z,r,rfl⟩ := Finset.mem_image.mp u
  rw [sqV] at a
  rw [sqE] at r ⊢
  simp only [placeE,place,Prod.fst_add,Prod.snd_add];omega

theorem surroundV (a : x ∈ squareV k) (b : n+2*k ≤ m) :
    squareV n ⊆ (squareV m).image (relocate x).pt := by
  intro y r
  refine Finset.mem_image.mpr ⟨y-place x,?_,by rw [placeV,sub_add_cancel]⟩
  rw [sqV] at a r ⊢
  simp only [place,Prod.fst_sub,Prod.snd_sub];omega

theorem surroundE (a : x ∈ squareV k) (b : n+2*k ≤ m) :
    squareE n ⊆ (squareE m).image (relocate x).tileMap := by
  intro y r
  refine Finset.mem_image.mpr ⟨y-place x,?_,by rw [placeE,sub_add_cancel]⟩
  rw [sqV] at a
  rw [sqE] at r ⊢
  simp only [place,Prod.fst_sub,Prod.snd_sub];omega

theorem countOverlaps (f : Cell → ℝ) (d : ∀ c, 0 ≤ f c) (h : m+2*k ≤ n) :
    (∑ z ∈ squareV k, ∑ c ∈ (squareE m).image (relocate z).tileMap, f c) ≤
    ((squareE m).card : ℝ) * ∑ c ∈ squareE n, f c := by
  simp only [Finset.sum_image (Equiv.injective _).injOn]
  rw [Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun c b => ?_
  rw [← Finset.sum_image (placeInjective c).injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => d i)
  intro i r
  obtain ⟨x,a,rfl⟩ := Finset.mem_image.mp r
  exact fitE a h (Finset.mem_image_of_mem _ b)

end
end TurmiteLean.Redraw.Probability.Bias
