import Rate.Clip
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}

/-- A uniform block estimate for all finite words in one neighbourhood. -/
def neighbourhoodBlock (A : ℝ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ v : Word, Both v → |chance v .right - 1/2| ≤ δ → block v A n

/-- A positive normalised invariant mean on bounded tests. Positivity
is local to accessible states arbitrarily close to balance. This does
not assert countable additivity on the discrete set of masks. -/
def obstruction (A : ℝ) (M : TestFn → ℝ) :=
  (∀ a, M (fun _ _ => a) = a) ∧
  (∀ f g B D, limited f B → limited g D →
    M (fun v y => f v y + g v y) = M f + M g) ∧
  (∀ a f B, limited f B → M (fun v y => a * f v y) = a * M f) ∧
  (∀ f B δ, limited f B → 0 < δ →
    (∀ v, Both v → |chance v .right - 1/2| ≤ δ → ∀ y, accessible v y → 0 ≤ f v y) →
    0 ≤ M f) ∧
  (∀ f B, limited f B → M (predict f) = M f) ∧
  (∀ m, M (price m) ≤ 4*A)

theorem compactAverage (u : ℕ → ℝ) (B : ℝ) (h : ∀ i, |u i| ≤ B)
    (U : Ultrafilter ℕ) : Tendsto u (U : Filter ℕ) (𝓝 ((U : Filter ℕ).limUnder u)) := by
  have t : (↑(Ultrafilter.map u U) : Filter ℝ) ≤ 𝓟 (Icc (-B) B) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact Eventually.of_forall fun i => abs_le.mp (h i)
  obtain ⟨a,_,e⟩ := isCompact_Icc.ultrafilter_le_nhds _ t
  rw [Ultrafilter.coe_map] at e
  exact tendsto_nhds_limUnder ⟨a,e⟩

theorem extractMean (bad : ¬neighbourhoodBlock A) :
    ∃ M, obstruction A M := by
  have chooseRun (i : ℕ) : ∃ v : Word, ∃ x : Mask,
      Both v ∧ |chance v .right - 1/2| ≤ 1/((i:ℝ)+1) ∧ accessible v x ∧
      (∫ w, capped (i+1) x w ∂weather v) < 4*A*↑(i+1 : ℕ) := by
    by_contra! no
    exact bad ⟨i+1,by omega,_,by positivity,fun v V d x hx => no v x V d hx⟩
  choose u y h using chooseRun
  let U : Filter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have hU : U ≤ atTop := Ultrafilter.of_le _
  have : U.NeBot := by unfold U;infer_instance
  let R := fun (f : TestFn) (i : ℕ) => avgCost f (i+1) (u i) (y i)
  let M := fun f => U.limUnder (R f)
  have converges {f B} (hf : limited f B) : Tendsto (R f) U (𝓝 (M f)) :=
    compactAverage _ _ (fun i => avgB hf (Nat.succ_pos i) _ _) _
  refine ⟨M,?_,?_,?_,?_,?_,?_⟩
  · intro a
    apply Tendsto.limUnder_eq
    · simp only [R,avgConst (Nat.succ_pos _)]
      exact tendsto_const_nhds
  · intro f g B D hf hg
    apply Tendsto.limUnder_eq
    exact ((converges hf).add (converges hg)).congr'
      (Eventually.of_forall fun i => (avgAdd hf hg _ _ _).symm)
  · intro a f B hf
    apply Tendsto.limUnder_eq
    exact ((converges hf).const_mul a).congr'
      (Eventually.of_forall fun i => (avgMul a f _ _ _).symm)
  · intro f B δ hf hd q
    apply ge_of_tendsto (converges hf)
    apply Eventually.filter_mono hU
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with i hi
    obtain ⟨V,d,r,_⟩ := h i
    exact avgPos V r (q _ V (d.trans (le_of_lt hi))) _
  · intro f B hf
    have z := (converges (predB hf)).sub (converges hf)
    have g : Tendsto (fun i : ℕ => 2*B / (↑(i+1 : ℕ) : ℝ)) U (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mono_left hU
    have q : Tendsto (fun i => R (predict f) i - R f i) U (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
        (fun _ => norm_nonneg _) (fun i => ?_)
      rw [sub_zero,Real.norm_eq_abs]
      exact driftBound hf (Nat.succ_pos i) _ _
    exact sub_eq_zero.mp (tendsto_nhds_unique z q)
  · intro m
    apply le_of_tendsto (converges (priceB m))
    apply Eventually.filter_mono hU
    filter_upwards [eventually_ge_atTop m] with i hi
    exact cheapPrice (Nat.succ_pos i) _ _ (h i).2.2.2 (Nat.le_succ_of_le hi)

end
end TurmiteLean.Redraw.Probability.Rate

