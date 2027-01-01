import Bias.Decay
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

def diagonals : Finset Cell := {(1,1),(1,-1),(-1,1),(-1,-1)}

def continuations (d : Cell) : Finset (Cell × Cell × Cell) :=
  (diagonals ×ˢ diagonals ×ˢ diagonals).filter fun ⟨a,b,c⟩ =>
    a+b ≠ 0 ∧ b+c ≠ 0 ∧ c+d ≠ 0 ∧ a+b+c+d ≠ 0

set_option maxRecDepth 24000 in
theorem twentyFive {d : Cell} (h : d ∈ diagonals) : (continuations d).card = 25 := by
  simp only [diagonals,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide

def itineraries : ℕ → Finset (List Cell)
  | 0 => diagonals.image fun d => [d]
  | k+1 => (itineraries k).biUnion fun ds =>
    (continuations (ds.headD 0)).image fun ⟨a,b,c⟩ => a::b::c::ds

theorem validHead {k : ℕ} {ds : List Cell} (h : ds ∈ itineraries k) :
    ds.headD 0 ∈ diagonals := by
  cases k with
  | zero =>
    obtain ⟨d,m,rfl⟩ := Finset.mem_image.mp h
    exact m
  | succ k =>
    rw [itineraries] at h
    obtain ⟨ys,_,b⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨a,b,c⟩,m,rfl⟩ := Finset.mem_image.mp b
    exact (Finset.mem_product.mp (Finset.mem_filter.mp m).1).1

theorem countPaths (k : ℕ) : (itineraries k).card ≤ 4*25^k := by
  induction k with
  | zero =>
    rw [itineraries]
    exact Finset.card_image_le.trans (by decide)
  | succ k ih =>
    rw [itineraries]
    refine Finset.card_biUnion_le.trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => 25) fun ds h =>
      Finset.card_image_le.trans (twentyFive (validHead h)).le) ?_
    simp only [Finset.sum_const,smul_eq_mul,pow_succ,← mul_assoc]
    exact Nat.mul_le_mul_right 25 ih

end
end TurmiteLean.Redraw.Probability.Bias
