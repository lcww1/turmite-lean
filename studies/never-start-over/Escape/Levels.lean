import Escape.Tree
import Escape.Potential
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {v : Word} {n B : ℕ}

def q (v : Word) := (low v).toReal
def value (v : Word) (N : ℕ) (x : Mask) := (pot v N x).toReal
def loadAt (v : Word) (N : ℕ) (x : Mask) := (cost v (pot v N) x).toReal

theorem q_pos (V : Both v) : 0 < q v :=
  ENNReal.toReal_pos (low_pos V).ne' ((low_le _).trans_lt ENNReal.one_lt_top).ne

theorem q_le (v : Word) : q v ≤ 1 := by
  simpa [q] using ENNReal.toReal_mono ENNReal.one_ne_top (low_le v)

theorem local_sum {ι : Type} [Fintype ι] {f : ι → Mask} (i : Function.Injective f)
    (g : Mask → ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) (a : ∑' x, g x ≤ b) :
    ∑ w, (g (f w)).toReal ≤ b.toReal := by
  have h := (ENNReal.tsum_comp_le_tsum_of_injective i g).trans a
  rw [tsum_fintype] at h
  have u (w : ι) (_ : w ∈ Finset.univ) : g (f w) ≠ ∞ :=
    ne_top_of_le_ne_top hb ((ENNReal.le_tsum (f := g) (f w)).trans a)
  rw [← ENNReal.toReal_sum u]
  exact ENNReal.toReal_mono hb h

theorem energy_fin (V : Both v) (N : ℕ) : 2*tail v (N+1) ∅ ≠ ∞ :=
  ENNReal.mul_ne_top (by simp) ((tail_le V _ _).trans_lt ENNReal.one_lt_top).ne

theorem load_sum (V : Both v) (N : ℕ) {f : Code B n → Mask} (i : Function.Injective f) :
    ∑ w, loadAt v N (f w) ≤ 2*(tail v (N+1) ∅).toReal := by
  simpa [loadAt,ENNReal.toReal_mul] using local_sum i _ (energy_fin V N) (energy V N)

theorem load_edge (V : Both v) (N : ℕ) {x y : Mask} {k : ℕ}
    (h : low v ^ k ≤ weight v x * kernel v x y) :
    q v ^ k * (value v N x - value v N y)^2 ≤ loadAt v N x := by
  have s : cost v (pot v N) x ≠ ∞ :=
    ne_top_of_le_ne_top (energy_fin V N) ((ENNReal.le_tsum x).trans (energy V N))
  have t : low v ^ k * sqdiff (pot v N x) (pot v N y) ≤ cost v (pot v N) x :=
    (mul_le_mul_left h _).trans (ENNReal.le_tsum (f := fun j =>
      weight v x * kernel v x j * sqdiff (pot v N x) (pot v N j)) y)
  simpa only [q,value,loadAt,sqdiff,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (sq_nonneg _)]
    using ENNReal.toReal_mono s t

theorem one_bridge (V : Both v) (N : ℕ) (t : Fin B) (w : Code B n) :
    q v ^ (12*n+8*B+6) * (value v N (node w) - value v N (node (extend w t)))^2 ≤
      2*loadAt v N (node w)+2*loadAt v N (node (extend w t)) := by
  obtain ⟨y,a,b⟩ := bridge v w t
  have h := load_edge V N a
  have k := load_edge V N b
  have d := mul_nonneg (pow_nonneg (q_pos V).le (12*n+8*B+6))
    (sq_nonneg (value v N (node w) + value v N (node (extend w t))-2*value v N y))
  linarith only [h,k,d]

theorem extends_inj (t : Fin B) :
    Function.Injective (fun w : Code B n => node (extend w t)) := by
  intro x y e
  funext i
  simpa [extend] using congrFun (code_inj e) i.castSucc

theorem step_energy (V : Both v) (N n : ℕ) (t : Fin B) :
    q v ^ (12*n+8*B+6) *
      (∑ w : Code B n, (value v N (node w) - value v N (node (extend w t)))^2)
      ≤ 8*(tail v (N+1) ∅).toReal := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun w _ => one_bridge V N t w)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [load_sum (B := B) (n := n) V N code_inj,load_sum (n := n) V N (extends_inj t)]

def total (v : Word) (N B n : ℕ) := ∑ w : Code B n, value v N (node w)

theorem total_bound (V : Both v) (N B n : ℕ) :
    (q v ^ 4)^n * total v N B n ≤ (N:ℝ)+1 := by
  have a := local_sum (code_inj (B := B) (n := n)) _ (by finiteness) (pot_mass V N)
  rw [total, Finset.mul_sum]
  refine le_trans (b := ∑ w : Code B n, (weight v (node w) * pot v N (node w)).toReal) ?_ ?_
  · apply Finset.sum_le_sum
    intro w _
    rw [ENNReal.toReal_mul,← pow_mul]
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    simpa only [q,weight,ENNReal.toReal_pow] using
      ENNReal.toReal_mono (measure_ne_top _ _) (node_weight v w)
  · rw [ENNReal.toReal_add (by simp) (by simp)] at a
    simpa using a

end
end TurmiteLean.Redraw.Probability.Escape
