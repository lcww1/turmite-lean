import TurmiteLean.Parity.AxisCrossings
import TurmiteLean.Parity.ReflectionLap

/-!
# Axis exclusion at every stage, and the actual crossing history of the excluded edges

This is where the actual-history hypotheses enter. For a block-aligned, reflection-invariant start the stage
fields `lapIter i σ₀` are reflection-invariant (`lapIter_reflect`) and have a lap witness (`stageLap`, from
the finite-support chain), so the geometric exclusion lemma applies at EVERY stage (`stage_axis_exclusion`,
`stage_axis_exclusion_cross`, `stage_lap_even`) — derived, never assumed independently at a later stage.

**Actual counters.** The abstract counter update adds the Γ-indicator of the stage field, so the iterated
counters of an excluded edge stay zero (`countersIter_axis_zero`), and `W_returnTime_counters` transfers this
to the actual natural-number counters of the moves at every return (`return_axis_counter_zero`, and the
partner through cross-consistency). Counters never decrease along the genuine step (`step_counters_mono`,
from the step definition; `run_counters_mono`, `W_counters_mono`), and every time lies below some return
(`returnTime_ge`, the complete unbounded return sequence), so the count is zero at EVERY time
(`axis_never_counted`) and no move ever crosses such an edge (`axis_never_crossed`, through
`W_counters_eq_moves`). The counting convention is the existing one: time zero contributes no crossing, and
a completed lap's closing passage through the distinguished axis edge is counted once
(`counters_axis_returnTime`, recalled as `axisEdge_count_returnTime`); the excluded edges are never the axis
edge.

**Parity.** The crossing parity of every nonzero even-column axis edge is zero at every return
(`return_axis_parity_zero`), and curve-label constancy transfers zero to any current curve containing one of
these excluded-history edges (`axis_curve_parity_zero`). Blank-start corollaries instantiate σ₀ = 0. Zero is
never inferred from mirror equality: it comes from the exclusion and the actual counters.
-/

namespace TurmiteLean.Parity
open Classical

section Stages
variable (σ₀ : SymbolField) (hb : BlockAligned σ₀)

/-- Every stage lap has even length. -/
theorem stage_lap_even (hρ : ReflInvariant σ₀) (i : Nat) :
    (stageLap σ₀ hb.finiteRotorSupport i).length % 2 = 0 :=
  lap_even (lapIter_reflect i σ₀ hρ) _

/-- **Axis exclusion at every stage**, from the stage symmetry and the stage lap. -/
theorem stage_axis_exclusion (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (i : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    ¬ OnGamma (lapIter i σ₀) (axisHalfEdge k) :=
  axis_exclusion (lapIter_reflect i σ₀ hρ) (stageLap σ₀ hb.finiteRotorSupport i) k hk hk0

theorem stage_axis_exclusion_cross (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (i : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    ¬ OnGamma (lapIter i σ₀) (cross (axisHalfEdge k)) :=
  axis_exclusion_cross (lapIter_reflect i σ₀ hρ) (stageLap σ₀ hb.finiteRotorSupport i) k hk hk0

/-! ## The iterated and the actual counters -/

/-- The iterated abstract counters of an excluded edge stay zero. -/
theorem countersIter_axis_zero (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    ∀ i, countersIter i σ₀ zeroCounters (axisHalfEdge k) = 0
  | 0 => rfl
  | i + 1 => by
    rw [countersIter_succ']
    show countersIter i σ₀ zeroCounters (axisHalfEdge k) + gammaIndicator (lapIter i σ₀) (axisHalfEdge k) = 0
    rw [countersIter_axis_zero hb hρ k hk hk0 i,
      gammaIndicator_of_not _ _ (stage_axis_exclusion σ₀ hb hρ i k hk hk0)]

/-- **The actual crossing count of a nonzero even-column axis edge is zero at every return.** -/
theorem return_axis_counter_zero (hρ : ReflInvariant σ₀) (i : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters (axisHalfEdge k) = 0 := by
  rw [W_returnTime_counters σ₀ hb i]
  exact countersIter_axis_zero σ₀ hb hρ k hk hk0 i

theorem return_axis_counter_zero_cross (hρ : ReflInvariant σ₀) (i : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters (cross (axisHalfEdge k)) = 0 := by
  rw [W_crossConsistent σ₀ _ (axisHalfEdge k)]
  exact return_axis_counter_zero σ₀ hb hρ i k hk hk0

/-- The counting convention recalled: each completed lap's closing passage through the distinguished axis
edge is counted once, so the actual axis count at T_i is i. -/
theorem axisEdge_count_returnTime (i : Nat) :
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters axisEdge = i :=
  counters_axis_returnTime σ₀ hb i

end Stages

/-! ## Monotonicity of the actual counters, from the genuine step -/

/-- One genuine step never decreases a counter. -/
theorem step_counters_mono (w : WalkerState) (p : LatticeHalfEdge) : w.counters p ≤ (step w).counters p :=
  Nat.le_add_right _ _

theorem run_counters_mono (w : WalkerState) (p : LatticeHalfEdge) : ∀ n, w.counters p ≤ (run n w).counters p
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (run_counters_mono w p n) (step_counters_mono _ p)

/-- The actual counters are monotone in time. -/
theorem W_counters_mono (σ₀ : SymbolField) (p : LatticeHalfEdge) {m n : Nat} (h : m ≤ n) :
    (W σ₀ m).counters p ≤ (W σ₀ n).counters p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  show (run m _).counters p ≤ (run (m + d) _).counters p
  rw [run_add]
  exact run_counters_mono _ p d

section Always
variable (σ₀ : SymbolField) (hb : BlockAligned σ₀)

/-- **Never counted**: the actual count of a nonzero even-column axis edge is zero at every time, by
monotonicity below the return T_n ≥ n. -/
theorem axis_never_counted (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (n : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    (W σ₀ n).counters (axisHalfEdge k) = 0 :=
  Nat.le_antisymm
    (Nat.le_trans (W_counters_mono σ₀ _ (returnTime_ge σ₀ hb.finiteRotorSupport n))
      (Nat.le_of_eq (return_axis_counter_zero σ₀ hb hρ n k hk hk0)))
    (Nat.zero_le _)

theorem axis_never_counted_cross (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (n : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    (W σ₀ n).counters (cross (axisHalfEdge k)) = 0 := by
  rw [W_crossConsistent σ₀ n (axisHalfEdge k)]
  exact axis_never_counted σ₀ hb hρ n k hk hk0

/-- **Never crossed**: no move of the actual execution crosses a nonzero even-column axis edge. -/
theorem axis_never_crossed (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (n : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    ¬ crossesAt (initial σ₀ emptyVisited zeroCounters) n (axisHalfEdge k) := by
  intro hc
  have h0 := axis_never_counted σ₀ hb hρ (n + 1) k hk hk0
  rw [W_counters_eq_moves] at h0
  have := List.countP_eq_zero.mp h0 n (List.mem_range.mpr (Nat.lt_succ_self n))
  exact this (decide_eq_true hc)

/-! ## Zero crossing parity -/

/-- The crossing parity of a nonzero even-column axis edge is zero at every return. -/
theorem return_axis_parity_zero (hρ : ReflInvariant σ₀) (i : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    historyParity σ₀ hb i (axisHalfEdge k) = 0 := by
  apply Fin.ext
  show (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters (axisHalfEdge k) % 2 = 0
  rw [return_axis_counter_zero σ₀ hb hρ i k hk hk0]

theorem return_axis_parity_zero_cross (hρ : ReflInvariant σ₀) (i : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    historyParity σ₀ hb i (cross (axisHalfEdge k)) = 0 := by
  apply Fin.ext
  show (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters (cross (axisHalfEdge k)) % 2 = 0
  rw [return_axis_counter_zero_cross σ₀ hb hρ i k hk hk0]

/-- **Curve-label constancy transfers zero**: a current curve containing an excluded-history edge has
crossing parity zero at that return. -/
theorem axis_curve_parity_zero (hρ : ReflInvariant σ₀) (i : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0)
    {q : LatticeHalfEdge} (h : (tiling (lapIter i σ₀)).CurveConnected (axisHalfEdge k) q) :
    historyParity σ₀ hb i q = 0 := by
  apply Fin.ext
  show (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters q % 2 = 0
  rw [← history_constant_on_curve σ₀ hb i h, return_axis_counter_zero σ₀ hb hρ i k hk hk0]

end Always

/-! ## Blank-start corollaries -/

theorem blank_stage_axis_exclusion (i : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    ¬ OnGamma (lapIter i blank) (axisHalfEdge k) :=
  stage_axis_exclusion blank blank_blockAligned blank_reflInvariant i k hk hk0

theorem blank_axis_never_counted (n : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    (W blank n).counters (axisHalfEdge k) = 0 :=
  axis_never_counted blank blank_blockAligned blank_reflInvariant n k hk hk0

theorem blank_axis_never_crossed (n : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    ¬ crossesAt (initial blank emptyVisited zeroCounters) n (axisHalfEdge k) :=
  axis_never_crossed blank blank_blockAligned blank_reflInvariant n k hk hk0

theorem blank_return_axis_parity_zero (i : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    historyParity blank blank_blockAligned i (axisHalfEdge k) = 0 :=
  return_axis_parity_zero blank blank_blockAligned blank_reflInvariant i k hk hk0

theorem blank_axis_curve_parity_zero (i : Nat) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) {q : LatticeHalfEdge}
    (h : (tiling (lapIter i blank)).CurveConnected (axisHalfEdge k) q) :
    historyParity blank blank_blockAligned i q = 0 :=
  axis_curve_parity_zero blank blank_blockAligned blank_reflInvariant i k hk hk0 h

end TurmiteLean.Parity
