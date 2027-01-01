import Phase.Trail
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}

variable {L R D : Patch} {V : Set Cell} {F : Cell → ℤ}
def cutSize (s : Rotor) (E : Patch) (V : Set Cell) :=
  ∑ c ∈ E, if gradient s V c = 0 then (0 : ℤ) else 1
def carries (s : Rotor) (E L R : Patch) (k : ℕ) (F : Cell → ℤ) :=
  (∀ c ∈ E, -1 ≤ F c ∧ F c ≤ 1) ∧ ∀ V, separates L R V → flux s E F V = k

theorem gradUnit (s V c) : gradient s V c = -1 ∨ gradient s V c = 0 ∨ gradient s V c = 1 := by
  unfold gradient side
  split <;> split <;> omega

theorem stepUp (h : carries s E L R k F) (b : ∀ V, separates L R V → (k:ℤ) < cutSize s E V) :
    ∃ G, carries s E L R (k+1) G := by
  let K := fun c z => -1 ≤ F c + z ∧ F c + z ≤ 1
  have a (V) (e : separates L R V) : ∃ c ∈ E, K c (gradient s V c) ∧ gradient s V c ≠ 0 := by
    by_contra! g
    apply not_le_of_gt (b V e)
    rw [← h.2 V e]
    apply Finset.sum_le_sum
    intro c m
    specialize g c m
    unfold K at g
    have j := h.1 c m
    rcases gradUnit s V c with d|d|d <;> rw [d] at g ⊢ <;> norm_num at g ⊢ <;> omega
  obtain ⟨x,d,y,i,D,t⟩ := trailExists a
  obtain ⟨q,_,g,l,z⟩ := trailFlux t
  let G := fun c => F c + if c ∈ D then g c else 0
  refine ⟨G,?_,?_⟩
  · intro c m
    by_cases e : c ∈ D
    · simpa only [G,ite_eq_left e] using l c e
    · simpa [G,e] using h.1 c m
  intro V v
  have w : flux s E G V = flux s E F V + flux s D g V := by
    simp only [flux,G,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,← Finset.sum_filter]
    congr 1
    exact Finset.sum_congr (by ext c;simp;exact fun e => q e) (fun _ _ => rfl)
  rw [w,h.2 V v,z]
  simp [side,v.1 x d,v.2 y i]

theorem getFlow (h : ∀ V, separates L R V → (k:ℤ) ≤ cutSize s E V) :
    ∃ F, carries s E L R k F := by
  induction k with
  | zero => exact ⟨fun _ => 0, by simp [carries,flux]⟩
  | succ k ih =>
    obtain ⟨F,t⟩ := ih (fun V v => by have := h V v;omega)
    exact stepUp t (fun V v => by have := h V v;omega)

theorem decompose (h : carries s E L R k F) :
    copies (bridge s L R) k E := by
  induction k generalizing E with
  | zero => trivial
  | succ k ih =>
    let K := fun c z => F c = z
    have a (V) (e : separates L R V) : ∃ c ∈ E, K c (gradient s V c) ∧ gradient s V c ≠ 0 := by
      by_contra! g
      have v : flux s E F V ≤ 0 := by
        apply Finset.sum_nonpos
        intro c m
        specialize g c m
        unfold K at g
        have j := h.1 c m
        rcases gradUnit s V c with d|d|d <;> rw [d] at g ⊢ <;> norm_num at g ⊢ <;> omega
      rw [h.2 V e] at v;omega
    obtain ⟨x,d,y,i,D,t⟩ := trailExists a
    obtain ⟨q,f,g,l,z⟩ := trailFlux t
    refine ⟨D,q,E \ D,Finset.sdiff_subset,Finset.disjoint_left.mpr (fun _ m n => (Finset.mem_sdiff.mp n).2 m),⟨x,d,y,i,f⟩,
      ih ⟨fun c m => h.1 c (Finset.mem_sdiff.mp m).1,?_⟩⟩
    intro V v
    have w : flux s (E \ D) F V + flux s D F V = flux s E F V :=
      Finset.sum_sdiff q
    have u : flux s D F V = flux s D g V :=
      Finset.sum_congr rfl fun c m => congrArg (fun r => r * gradient s V c) (l c m)
    rw [u,h.2 V v,z] at w
    simp [side,v.1 x d,v.2 y i] at w
    omega

theorem packing (h : ∀ V, separates L R V → (k:ℤ) ≤ cutSize s E V) :
    copies (bridge s L R) k E :=
  (getFlow h).elim fun _ w => decompose w

end
end TurmiteLean.Redraw.Probability.Phase
