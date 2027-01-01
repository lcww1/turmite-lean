import Phase.Disjoint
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


variable {P : EventP}
theorem sumGeom (z : 0 ≤ t) (h : t < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, t^(j+1)) ≤ t / (1-t) := by
  rw [le_div_iff₀ (sub_pos.mpr h)]
  have u : (∑ j ∈ Finset.range n, t^(j+1))*(1-t) = t - t^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,add_mul,ih,pow_succ t (n+1)];ring
  rw [u];exact sub_le_self _ (pow_nonneg z _)

/-- Each pair of long strands forces an additional disjoint crossing.
A finite bound N on the count suffices. -/
theorem capacity (hp : 0 ≤ p) (h : p ≤ 1/2) (l : inc P)
    (b : prob p E P < 1) (N : ℕ) (m : Patch → ℕ) (u : ∀ A ⊆ E, m A ≤ N)
    (flow : ∀ A ⊆ E, ∀ j, 2*j < m A → copies P (j+1) A) :
    av p E (fun A => (m A:ℝ)) ≤ 2 * (prob p E P / (1-prob p E P)) := by
  have a : p ∈ Icc (0:ℝ) 1 := ⟨hp,by linarith⟩
  let J := fun j A => Bias.bit (copies P (j+1) A)
  have w (A) (i : A ⊆ E) : (m A:ℝ) ≤ 2*∑ j ∈ Finset.range N, J j A := by
    let k := (m A+1)/2
    have v : m A ≤ 2*k := by unfold k;omega
    have r : k ≤ N := by have := u A i;unfold k;omega
    calc
      _ ≤ (2:ℝ) * k := by exact_mod_cast v
      _ = 2 * ∑ j ∈ Finset.range k, J j A := by
        have g : (∑ j ∈ Finset.range k, J j A) = ∑ _j ∈ Finset.range k, (1:ℝ) :=
          Finset.sum_congr rfl fun j d => ite_eq_left (flow A i j (by
            have := Finset.mem_range.mp d;unfold k at this;omega))
        rw [g];simp
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono r) (fun _ _ _ => (bitRange _).1)) (by norm_num)
  refine (avMono a w).trans ?_
  rw [avMul,avSum p E _ J]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (s:=Finset.range N) (fun j _ => copiesBound hp h l E (k:=j+1))).trans
    (sumGeom (avPos a fun _ => (bitRange _).1) b N)) (by norm_num)

end
end TurmiteLean.Redraw.Probability.Phase
