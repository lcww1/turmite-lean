import TurmiteLean.Parity.VisitFluxRuns
import TurmiteLean.Parity.AxisHistory
import TurmiteLean.Parity.History

/-!
# The axis column and the nonzero even columns (items 5(e) and 5(f))

Items 5(e) and 5(f) of the m6-finite-flux commission (`docs/m6_finite_flux_instruction_verbatim.md`). Prose
notation as in `VisitFlux.lean` and `VisitFluxRuns.lean`.

* `blank_counters_axisEdge`: t_k(axisEdge) = k, by induction on k through the counter recurrence `countersIter_succ'`
  and `onGamma_axis` (the axis edge lies on Γ of every symbol field) — the same induction as in the proof of the
  reviewed `counters_axis_returnTime`, carried out on the abstract lap counters, with no walker.
* 5(e) `axis_column_visit_flux`: for every k (k = 0 included) and every L such that the cell (0, L) is unvisited at
  stage k — an explicit valid cutoff — Σ_{a<L} (−1)^a · n_k(0, a) = k; `axis_column_symbol_flux_emod_four` is its
  modulo-four symbol corollary. Both are explicit formulas reading the full field.
* 5(f) `even_column_visit_flux_zero`: at a column j with j % 2 = 0 and j ≠ 0 the same half-column sum is 0, from the
  reviewed `countersIter_axis_zero` with its hypotheses unchanged; the origin column j = 0 is item 5(e), where the
  sum is k. Reflection enters this milestone only here, through that reviewed theorem and `blank_reflInvariant`; no
  new axis geometry is built.
-/

namespace TurmiteLean.Parity

/-- The lap counters of the blank history count the axis edge once per lap: t_k(axisEdge) = k. -/
theorem blank_counters_axisEdge : ∀ (k : Nat), countersIter k blank zeroCounters axisEdge = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [countersIter_succ']
    show countersIter k blank zeroCounters axisEdge + gammaIndicator (lapIter k blank) axisEdge = k + 1
    rw [ih, gammaIndicator_of _ _ (onGamma_axis _)]

/-- **Item 5(e), the axis formula**: with the explicit valid cutoff L (the cell (0, L) unvisited at stage k), the
alternating sum of the accumulated lap visits up the upper half of column zero is k; k = 0 included. -/
theorem axis_column_visit_flux : ∀ (k L : Nat), visitedIter k blank emptyVisited ((0 : Int), (L : Int)) = false → alternatingSum L (fun a => (blankVisitTotal k ((0 : Int), (a : Int)) : Int)) = (k : Int) := by
  intro k L h
  have h' : visitedIter k blank emptyVisited ((0 : Int), (0 : Int) + (L : Int)) = false := by
    rw [Int.zero_add]
    exact h
  have key := column_visit_flux_of_top_unvisited k L 0 0 h'
  have hf : (fun a : Nat => (blankVisitTotal k ((0 : Int), (0 : Int) + (a : Int)) : Int)) =
      (fun a : Nat => (blankVisitTotal k ((0 : Int), (a : Int)) : Int)) :=
    funext fun a => by rw [Int.zero_add]
  have hax : countersIter k blank zeroCounters ⟨((0 : Int), (0 : Int)), Side.south⟩ = k :=
    blank_counters_axisEdge k
  rw [hax] at key
  exact (congrArg (alternatingSum L) hf).symm.trans key

/-- **Item 5(e), the modulo-four symbol corollary** of the axis formula. -/
theorem axis_column_symbol_flux_emod_four : ∀ (k L : Nat), visitedIter k blank emptyVisited ((0 : Int), (L : Int)) = false → alternatingSum L (fun a => ((lapIter k blank ((0 : Int), (a : Int))).val : Int)) % 4 = (k : Int) % 4 := by
  intro k L h
  have hcongr := alternatingSum_emod_four_congr L (fun a => ((lapIter k blank ((0 : Int), (a : Int))).val : Int))
    (fun a => (blankVisitTotal k ((0 : Int), (a : Int)) : Int)) (fun a _ => by
      show ((lapIter k blank ((0 : Int), (a : Int))).val : Int) % 4 =
        ((blankVisitTotal k ((0 : Int), (a : Int)) : Nat) : Int) % 4
      rw [blank_symbol_val_eq_visitTotal_mod_four]
      omega)
  have hax := axis_column_visit_flux k L h
  omega

/-- **Item 5(f)**: at a nonzero even column, with the cutoff L unvisited, the upper half-column alternating sum of
the accumulated lap visits is 0 — a short corollary of the reviewed `countersIter_axis_zero`. -/
theorem even_column_visit_flux_zero : ∀ (k L : Nat) (j : Int), j % 2 = 0 → j ≠ 0 → visitedIter k blank emptyVisited (j, (L : Int)) = false → alternatingSum L (fun a => (blankVisitTotal k (j, (a : Int)) : Int)) = 0 := by
  intro k L j hj hj0 h
  have h' : visitedIter k blank emptyVisited (j, (0 : Int) + (L : Int)) = false := by
    rw [Int.zero_add]
    exact h
  have key := column_visit_flux_of_top_unvisited k L j 0 h'
  have hf : (fun a : Nat => (blankVisitTotal k (j, (0 : Int) + (a : Int)) : Int)) =
      (fun a : Nat => (blankVisitTotal k (j, (a : Int)) : Int)) :=
    funext fun a => by rw [Int.zero_add]
  have hz : countersIter k blank zeroCounters ⟨(j, (0 : Int)), Side.south⟩ = 0 :=
    countersIter_axis_zero blank blank_blockAligned blank_reflInvariant j hj hj0 k
  rw [hz] at key
  exact (congrArg (alternatingSum L) hf).symm.trans key

end TurmiteLean.Parity
