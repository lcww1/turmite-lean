import Rate.Physical
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}

/-- A state observable may depend on the underlying word. -/
abbrev TestFn := Word → Mask → ℝ

def limited (f : TestFn) (B : ℝ) := ∀ v x, |f v x| ≤ B

def predict (f : TestFn) : TestFn :=
  fun v x => ∫ g, f v (advance x g) ∂plane v

def total (f : TestFn) : ℕ → TestFn
  | 0 => fun _ _ => 0
  | k+1 => fun v x => f v x + predict (total f k) v x

def avgCost (f : TestFn) (k : ℕ) (v : Word) (x : Mask) := total f k v x / k

variable {f g : TestFn} {B D : ℝ}

theorem predI (hf : limited f B) (v x) :
    Integrable (fun z => f v (advance x z)) (plane v) := by
  exact Integrable.of_bound ((measurable_of_countable (f v)).comp
    (advanceM x)).aestronglyMeasurable B (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs];exact hf v _)

theorem predB (hf : limited f B) : limited (predict f) B := by
  intro v x
  unfold predict
  rw [← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const (μ := plane v) (C := B)
    (f := fun z => f v (advance x z)) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs];exact hf v _))

theorem totalB (hf : limited f B) (k : ℕ) : limited (total f k) (k*B) := by
  induction k with
  | zero => intro v x;simp [total]
  | succ k ih =>
    intro v x
    rw [total]
    refine (abs_add_le _ _).trans ((add_le_add (hf v x) (predB ih v x)).trans ?_)
    push_cast;exact le_of_eq (by ring)

theorem avgB (hf : limited f B) (hn : 0 < n) (v x) : |avgCost f n v x| ≤ B := by
  rw [avgCost,abs_div,abs_of_pos (by positivity : (0:ℝ) < n),div_le_iff₀ (by positivity),mul_comm]
  exact totalB hf n v x

theorem avgConst (hn : 0 < n) (a : ℝ) (v x) :
    avgCost (fun _ _ => a) n v x = a := by
  have e (k : ℕ) (y) : total (fun _ _ => a) k v y = k*a := by
    induction k generalizing y with
    | zero => simp [total]
    | succ k ih => simp [total,predict,ih];ring
  rw [avgCost,e,mul_div_cancel_left₀ _ (by positivity)]

theorem avgAdd (hf : limited f B) (hg : limited g D) (n v x) :
    avgCost (fun a y => f a y + g a y) n v x = avgCost f n v x + avgCost g n v x := by
  have e (k : ℕ) (y) : total (fun a z => f a z + g a z) k v y =
      total f k v y + total g k v y := by
    induction k generalizing y with
    | zero => simp [total]
    | succ k ih =>
      simp only [total,predict,ih,integral_add (predI (totalB hf k) v y) (predI (totalB hg k) v y)]
      ring
  rw [avgCost,e,add_div];rfl

theorem avgMul (a : ℝ) (f : TestFn) (n v x) :
    avgCost (fun u y => a * f u y) n v x = a * avgCost f n v x := by
  have e (k : ℕ) (y) : total (fun u z => a * f u z) k v y = a * total f k v y := by
    induction k generalizing y with
    | zero => simp [total]
    | succ k ih => simp only [total,predict,ih,integral_const_mul,mul_add]
  rw [avgCost,e,mul_div_assoc];rfl

theorem avgPos (V : Both v) (hx : accessible v x)
    (h : ∀ y, accessible v y → 0 ≤ f v y) (n) : 0 ≤ avgCost f n v x := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  induction n generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    apply add_nonneg (h x hx)
    apply integral_nonneg_of_ae
    filter_upwards [move V hx] with g a
    exact ih a.2

theorem driftBound (hf : limited f B) (hn : 0 < n) (v x) :
    |avgCost (predict f) n v x - avgCost f n v x| ≤ 2*B/n := by
  have e (k : ℕ) (y) :
      |total (predict f) k v y - total f k v y + f v y| ≤ B := by
    induction k generalizing y with
    | zero => simpa [total] using hf v y
    | succ k ih =>
      let G : TestFn := fun a z => total (predict f) k a z - total f k a z + f a z
      have u : |predict G v y| ≤ B := by
        unfold predict
        rw [← Real.norm_eq_abs]
        simpa using (norm_integral_le_of_norm_le_const (μ := plane v) (C := B)
          (f := fun z => G v (advance y z)) (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs];exact ih _))
      have a := predI (totalB (predB hf) k) v y
      have b := predI (totalB hf k) v y
      unfold predict G at u
      have q := integral_add (a.sub b) (predI hf v y)
      simp only [Pi.sub_apply] at q
      rw [q,integral_sub a b] at u
      rw [total,total]
      rw [show ∀ i j l r z : ℝ, i+j-(l+r)+z = j-r+i+(z-l) from by intros;ring,sub_self,add_zero]
      exact u
  rw [avgCost,avgCost,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have t := abs_le.mp (e n x)
  have q := abs_le.mp (hf v x)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end TurmiteLean.Redraw.Probability.Rate

