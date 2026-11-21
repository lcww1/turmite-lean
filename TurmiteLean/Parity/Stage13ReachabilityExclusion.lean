import TurmiteLean.Parity.Stage13ReturnWindow
import TurmiteLean.Parity.BlankEarlyStages
import TurmiteLean.Parity.BlankStage89
import TurmiteLean.Parity.BlankStage1011
import TurmiteLean.Parity.BlankStage1213

/-!
# O1 from the reviewed lists, and the exclusion of σ′ as an odd return with the visited set of return 13

The m6-stage13-reachability-exclusion milestone (`docs/m6_stage13_reachability_exclusion_instruction_verbatim.md`,
sections 7, 8 and 3). σ_s is `lapIter s blank`, V_s is `visitedIter s blank emptyVisited`, σ′ is the reviewed
`stage13Alternative`.

* **O1.** The witness cell (2, 2) is in neither of the literal lists `blankCore` and `blankRing` and is the cell of
  an entry of the literal list `blankLap10Trace`: three isolated membership facts, the only uses of `decide` in
  this module. The reviewed `visitedIter_nine_blank` and `visitedIter_thirteen_blank`, applied as theorems, turn
  them into V₉ (2, 2) = false and V₁₃ (2, 2) = true; hence V₉ ≠ V₁₃.
* **The principal exclusion.** With the window lemma `stage13Alternative_return_window` of the previous module,
  which is proved without these facts: no odd s has σ_s = σ′ together with the visited-set equality V_s = V₁₃.
  That hypothesis is part of both forms, the existential `stage13Alternative_not_return` and the pointwise
  `stage13Alternative_not_return_pointwise`.

Not claimed: that σ′ is the field of no return whatever its visited set, anything about another certified
alternative, `OddBlankReturnDataInjective`, determination on R or the absence of collisions. The visited sets of
stages 9 and 13 enter only through the two reviewed statements; no lap is replayed and no visited set recomputed.
The certified counterexample to universal zero forcing (`stage13_zero_forcing_counterexample`) is unchanged: the
change δ = `stage13Change` satisfies those static constraints and σ′ is its changed field; this module shows only
that this particular proposed actual-return realisation of σ′ is impossible.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## O1 — the witness cell (2, 2) -/

/-- **(2, 2) is not in the literal list `blankCore`** (`decide` on the isolated literal-list membership goal). -/
theorem cell_two_two_not_mem_blankCore : ((2, 2) : Cell) ∉ blankCore := by
  decide

/-- **(2, 2) is not in the literal list `blankRing`** (`decide` on the isolated literal-list membership goal). -/
theorem cell_two_two_not_mem_blankRing : ((2, 2) : Cell) ∉ blankRing := by
  decide

/-- **(2, 2) is the cell of an entry of the literal list `blankLap10Trace`** (`decide` on the isolated literal-list
membership goal, with `HalfEdge.cell` projected). -/
theorem cell_two_two_mem_blankLap10Cells : ((2, 2) : Cell) ∈ blankLap10Trace.map HalfEdge.cell := by
  decide

/-- **V₉ (2, 2) = false**: by the reviewed `visitedIter_nine_blank`, a visited (2, 2) would lie in `blankCore` or
`blankRing`, which `cell_two_two_not_mem_blankCore` and `cell_two_two_not_mem_blankRing` exclude. -/
theorem visitedIter_nine_blank_two_two : visitedIter 9 blank emptyVisited (2, 2) = false :=
  Bool.eq_false_iff.mpr fun h =>
    ((visitedIter_nine_blank (2, 2)).mp h).elim cell_two_two_not_mem_blankCore cell_two_two_not_mem_blankRing

/-- **V₁₃ (2, 2) = true**: the reviewed `visitedIter_thirteen_blank` with `cell_two_two_mem_blankLap10Cells`. -/
theorem visitedIter_thirteen_blank_two_two : visitedIter 13 blank emptyVisited (2, 2) = true :=
  (visitedIter_thirteen_blank (2, 2)).mpr (Or.inr (Or.inr cell_two_two_mem_blankLap10Cells))

/-- **O1: V₉ ≠ V₁₃** — the two visited sets differ at the witness cell (2, 2). -/
theorem visitedIter_nine_ne_thirteen_blank : visitedIter 9 blank emptyVisited ≠ visitedIter 13 blank emptyVisited :=
  fun h => Bool.false_ne_true
    (visitedIter_nine_blank_two_two.symm.trans ((congrFun h (2, 2)).trans visitedIter_thirteen_blank_two_two))

/-! ## The principal exclusion -/

/-- **The pointwise form**: for odd s WITH the visited-set hypothesis V_s = V₁₃, σ_s ≠ σ′ — the window lemma
would give V₉ = V₁₃, against O1. -/
theorem stage13Alternative_not_return_pointwise : ∀ s : Nat, s % 2 = 1 → visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited → lapIter s blank ≠ stage13Alternative :=
  fun s hs hv heq => visitedIter_nine_ne_thirteen_blank (stage13Alternative_return_window s hs heq hv).2.2.2

/-- **The principal exclusion**: there is no odd s with σ_s = σ′ AND the visited-set equality V_s = V₁₃. The
visited-set hypothesis is part of the statement; nothing is claimed about returns with another visited set. -/
theorem stage13Alternative_not_return : ¬ ∃ s : Nat, s % 2 = 1 ∧ lapIter s blank = stage13Alternative ∧ visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited :=
  fun h => Exists.elim h fun s hs => stage13Alternative_not_return_pointwise s hs.1 hs.2.2 hs.2.1

end TurmiteLean.Parity
