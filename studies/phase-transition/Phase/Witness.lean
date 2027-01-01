import Phase.Restart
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


theorem finitePath {P R : Position} (a : Ports.Path (directed f) P n R) :
    ∃ E : Patch, ∀ g : Tiles, (∀ c ∈ E, g c = f c) → Ports.Path (directed g) P n R := by
  induction a with
  | nil => exact ⟨∅,fun _ _ => .nil _⟩
  | @cons p q n h w ih =>
    obtain ⟨E,b⟩ := ih
    refine ⟨insert p.1 E,?_⟩
    intro g d
    have m : route (directed g) p = route (directed f) p := by
      simp [route,directed,d _ (Finset.mem_insert_self _ _)]
    exact .cons h (by rw [m];exact b g (fun _ i => d _ (Finset.mem_insert_of_mem i)))

theorem selection (f g : Tiles) (E : Patch) :
    selected .right E g = selected .right E f ↔ ∀ c ∈ E, g c = f c := by
  constructor
  · intro h c m
    have u := Finset.ext_iff.mp h c
    cases a : g c <;> cases b : f c <;> simp [selected,m,a,b] at u <;> rfl
  · intro h
    exact Finset.filter_congr fun c m => by rw [h c m]

abbrev Window := Finset ℕ × Patch

def prize (I : Window) (A : Patch) : ℝ :=
  ∑ n ∈ I.1, Bias.bit (∀ g, selected .right I.2 g = A → g ∈ tail n)

def award (I : Window) (f : Tiles) :=
  ENNReal.ofReal (prize I (selected .right I.2 f))

theorem prizePos (I A) : 0 ≤ prize I A := Finset.sum_nonneg fun _ _ => (bitRange _).1

theorem awardM (I : Window) : Measurable (award I) :=
  (measurable_of_countable fun A => ENNReal.ofReal (prize I A)).comp
    (measurable_to_countable' fun A => cylinderM .right I.2 A)

theorem awardMono : Monotone award := by
  intro I J h f
  apply ENNReal.ofReal_le_ofReal
  unfold prize
  refine le_trans (Finset.sum_le_sum (s:=I.1) ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    h.1 (fun _ _ _ => (bitRange _).1))
  intro n _
  apply bitLe
  intro a g e
  exact a g ((selection _ _ _).mpr fun _ d => (selection _ _ _).mp e _ (h.2 d))

theorem locality (f : Tiles) (N : Finset ℕ) :
    ∃ E : Patch, ∀ n ∈ N, f ∈ tail n → ∀ g : Tiles, (∀ c ∈ E, g c = f c) → g ∈ tail n := by
  induction N using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert n N _ ih =>
    obtain ⟨E,a⟩ := ih
    by_cases m : f ∈ tail n
    · obtain ⟨j,b,i,p⟩ := m
      obtain ⟨U,u⟩ := finitePath p
      refine ⟨U ∪ E,?_⟩
      intro k h d g e
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨j,b,i,u g (fun _ c => e _ (Finset.mem_union_left _ c))⟩
      · exact a k h d g (fun _ c => e _ (Finset.mem_union_right _ c))
    · exact ⟨E,fun k h d => a k ((Finset.mem_insert.mp h).resolve_left fun e => m (e ▸ d)) d⟩

theorem awardSum (I : Window) (f : Tiles) :
    award I f = ∑ n ∈ I.1, ENNReal.ofReal (Bias.bit
      (∀ g, selected .right I.2 g = selected .right I.2 f → g ∈ tail n)) := by
  unfold award prize
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (bitRange _).1)]

theorem capped (f : Tiles) : gain f = ⨆ I, award I f := by
  unfold gain
  rw [ENNReal.tsum_eq_iSup_sum]
  refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun I => ?_)
  · obtain ⟨E,b⟩ := locality f N
    refine le_iSup_of_le (N,E) ?_
    rw [awardSum]
    refine Finset.sum_le_sum fun n m => ?_
    by_cases d : f ∈ tail n
    · have a : ∀ g, selected .right E g = selected .right E f → g ∈ tail n :=
        fun g h => b n m d g ((selection _ _ _).mp h)
      rw [Set.indicator_of_mem d]
      change 1 ≤ ENNReal.ofReal (Bias.bit (∀ g, selected .right E g = selected .right E f → g ∈ tail n))
      rw [Bias.bit,ite_eq_left a,ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem d];exact zero_le
  · refine le_iSup_of_le I.1 ?_
    rw [awardSum]
    refine Finset.sum_le_sum fun n m => ?_
    by_cases d : f ∈ tail n
    · rw [Set.indicator_of_mem d]
      exact ENNReal.ofReal_le_one.mpr (bitRange _).2
    · have a : ¬∀ g, selected .right I.2 g = selected .right I.2 f → g ∈ tail n := fun t => d (t f rfl)
      simp [Bias.bit,a]

def polynomial (I : Window) (p : ℝ) := av p I.2 (prize I)

theorem continuousPrize (I : Window) : Continuous (polynomial I) := by
  unfold polynomial av atomWt
  refine continuous_finsetSum _ fun a _ => Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun c _ => ?_
  by_cases h : c ∈ a
  · simp only [h,ite_true];exact continuous_id
  · simp only [h,ite_false];fun_prop

theorem supPrize (v : Word) :
    spread v = ⨆ I, ENNReal.ofReal (polynomial I (chance v .right)) := by
  rw [← spreadMean]
  simp_rw [capped]
  rw [lintegral_iSup_directed_of_measurable awardM awardMono.directed_le]
  exact iSup_congr fun I => finiteMean (mass v) .right I.2 (prize I) (prizePos I)

end
end TurmiteLean.Redraw.Probability.Phase
