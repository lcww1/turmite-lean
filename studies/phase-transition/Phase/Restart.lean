import Phase.Lap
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


def tail (n : ℕ) := directed ⁻¹' rightTail n
def spread (v : Word) := ∑' n, plane v (tail n)
def gain (g : Tiles) := ∑' n, (tail n).indicator (fun _ => (1:ℝ≥0∞)) g

theorem tailM (n : ℕ) : MeasurableSet (tail n) := by
  have m : Measurable directed := Measurable.of_eval
    (fun c => (show Measurable (turnAt c) from .of_discrete).comp (measurable_pi_apply c))
  exact m (rightTail_meas n)

theorem spreadMean (v : Word) : (∫⁻ g, gain g ∂plane v) = spread v := by
  unfold gain
  rw [lintegral_tsum (fun n => (measurable_const.indicator (tailM n)).aemeasurable)]
  simp [tailM,spread]

theorem gainLe {j : ℤ} (e : Arc (directed f) 0 j) (b : j.natAbs ≤ n) :
    gain f ≤ ((2*n : ℕ) : ℝ≥0∞) := by
  have z (i : ℕ) (h : i ∉ Finset.range n) : f ∉ tail i := by
    rintro ⟨l,k,w⟩
    have := e.unique w
    simp at h
    omega
  unfold gain
  rw [tsum_eq_sum (s:=Finset.range n) fun i h => Set.indicator_of_notMem (z i h) _]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (1:ℝ≥0∞) :=
      Finset.sum_le_sum fun i _ => by simp only [Set.indicator];split <;> simp
    _ ≤ _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one];exact_mod_cast
                  (show n ≤ 2*n by omega)

theorem emptyBoard (g : Tiles) : board ∅ g = g := by
  funext c;simp [Bias.board,force,weave]

theorem pairLower (V : Both v) : spread v ≤ expectation v ∅ 0 ∧ spread v ≤ expectation v ∅ 1 := by
  have k : AnyKey v ∅ := ⟨(home_good v).1,_,blank⟩
  have y : ∀ᵐ g ∂plane v, gain g ≤ ((2*spanOf (board ∅ g) : ℕ) : ℝ≥0∞) ∧
      gain g ≤ expectation v (advance ∅ g) 0 := by
    filter_upwards [(actualLap V k).2] with g h
    have m := (actualLap V h.2).2
    have j : ∀ᵐ u ∂plane v, gain g ≤ ((2*spanOf (board ∅ g) : ℕ) : ℝ≥0∞) ∧
        gain g ≤ ((2*spanOf (board (advance ∅ g) u) : ℕ) : ℝ≥0∞) := by
      filter_upwards [m] with u e
      obtain ⟨i,l,a,b⟩ := shared h.1 e.1
      rw [emptyBoard] at l
      exact ⟨gainLe l a,gainLe l b⟩
    obtain ⟨_,p,_⟩ := j.exists
    refine ⟨p,?_⟩
    rw [byPlane]
    simpa using (lintegral_mono_ae (μ:=plane v) (f:=fun _ => gain g)
      (g:=fun u => ((2*spanOf (board (advance ∅ g) u) : ℕ) : ℝ≥0∞)) (j.mono fun _ a => a.2))
  rw [← spreadMean,byPlane,byLap v ∅ 0]
  exact ⟨lintegral_mono_ae (y.mono fun _ a => a.1),lintegral_mono_ae (y.mono fun _ a => a.2)⟩

theorem firstShort {r : Rotor} {g : Tiles} (a : g ∈ fits (pairMask r)) :
    advance ∅ g = pairMask r := by
  change outcome ∅ (board ∅ g) = _
  rw [emptyBoard]
  apply Bias.actual
  exact ⟨by simp [fits],by rw [show (∅ : Mask) ∆ pairMask r = pairMask r by ext;simp [Finset.mem_symmDiff]];exact single_arc a⟩

theorem secondShort (r : Rotor) (g : Tiles) : advance (pairMask r) g = ∅ := by
  have p : fixedLocks (pairMask r) ∈ fits (pairMask r) := by
    have h : ∃ f, f ∈ fits (pairMask r) := by
      refine ⟨fun _ => r,?_⟩
      intro c a
      simp [pairMask] at a
      rcases a with rfl|rfl <;> rfl
    rw [fixedLocks,dite_eq_left h]
    exact Exists.choose_spec _
  have u : board (pairMask r) g ∈ fits (pairMask r) := by
    intro c a
    simpa [Bias.board,force,weave,Finset.mem_image_of_mem Prod.fst a] using p c a
  exact Bias.actual (show board (pairMask r) g ∈ event (pairMask r) ∅ from
    ⟨u,by rw [show pairMask r ∆ ∅ = pairMask r by ext;simp [Finset.mem_symmDiff]];exact single_arc u⟩)

theorem restart (v : Word) (r : Rotor) (k : ℕ) :
    (mass v {r})^2 * expectation v ∅ k ≤ expectation v ∅ (k+2) := by
  have g : expectation v (pairMask r) (k+1) = expectation v ∅ k := by
    rw [byLap];simp [secondShort]
  rw [byLap v ∅ (k+1),← pair_weight v r,weight,mul_comm,
    ← lintegral_indicator_const (mfit _)]
  apply lintegral_mono
  intro u
  dsimp only
  by_cases h : u ∈ fits (pairMask r)
  · rw [Set.indicator_of_mem h,firstShort h,g]
  · rw [Set.indicator_of_notMem h];exact zero_le

end
end TurmiteLean.Redraw.Probability.Phase
