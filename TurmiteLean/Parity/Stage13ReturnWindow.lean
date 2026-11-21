import TurmiteLean.Parity.ReturnChronology
import TurmiteLean.Parity.Stage13ZeroForcing
import TurmiteLean.Parity.AdmissibleChange
import TurmiteLean.Parity.Returns
import TurmiteLean.Parity.CollisionRunConstraints
import TurmiteLean.Parity.ReturnDataBridge
import TurmiteLean.Parity.DecisionDomains
import TurmiteLean.Parity.Companions
import TurmiteLean.Parity.Transport
import TurmiteLean.Parity.VisitedSet
import TurmiteLean.Parity.VisitFluxAxis
import TurmiteLean.Parity.VisitFluxRuns
import TurmiteLean.Parity.ChangeSymbols
import TurmiteLean.Parity.ChangeParityCount
import TurmiteLean.Parity.AxisIncidence

/-!
# The stage-13 alternative as a return of the blank history: the later exclusion and the window

The m6-stage13-reachability-exclusion milestone (`docs/m6_stage13_reachability_exclusion_instruction_verbatim.md`,
sections 5 and 6). σ₁₃ is `lapIter 13 blank`, V₁₃ is `visitedIter 13 blank emptyVisited`, δ is the reviewed
`stage13Change` and σ′ the reviewed `stage13Alternative` (the changed field of δ at σ₁₃).

* **Section 5.** Every cell where σ′ differs from σ₁₃ is in the toggle mask of δ (`changedField_of_not`) and odd
  in σ₁₃ (`stage13Change_changeMask_iff`, `stage13Change_support_odd`); with the reviewed `stage13Alternative_rotor`
  the general `not_later_return_of_changed_odd` gives `stage13Alternative_not_later`: no return s > 13 has the
  field σ′ — with no visited-set and no oddness hypothesis. Return 13 itself is excluded by `stage13Alternative_ne`.
* **Section 6, the window.** Under the proposed second-return hypotheses (s odd, σ_s = σ′, V_s = V₁₃):
  `BlankReturnDataEq s 13` from the visited-set, rotor and record equalities; the actual-history change at return s
  from the reviewed `collision_change_data`; its changed cells off the origin curves of stages s, s + 1, s + 2
  (admissibility and the reviewed confinement `gammaCells_succ_subset`); s ≤ 9 through untouchedness and
  iteration; s % 4 = 1 from the axis-column symbol flux and the stronger half-column theorem at column zero, the
  `Int` modulus converted to `Nat` explicitly; V₉ = V₁₃ from visitedness monotonicity along the actual return
  times. Each part is proved from reviewed theorems, Lean core lemmas, the helper lemmas and the parts before it, with
  exactly the hypotheses it uses; none is proved from a later result; the final exclusion's module is not imported.

Facts about σ₁₃, V₁₃, δ and σ′ come only from the definition of σ′, from reviewed stage-13 theorems and from general
theorems applied at 13; stage 9 enters only as V₉ in two fixed statements, through visitedness monotonicity; every other
stage index is formed from s or quantified in a helper; iteration identities: the reviewed `lapIter_succ'`, `lapIter_add`.
Not claimed here: whether σ′ is an earlier return; anything about another alternative or base return; determination on R.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Helper lemmas (arbitrary arguments, or arithmetic over variables and numerals) -/

/-- Two different symbol fields differ at some cell. -/
theorem symbolField_exists_ne_of_ne {f g : SymbolField} (h : f ≠ g) : ∃ x, f x ≠ g x :=
  Classical.byContradiction fun hno => h (funext fun x => Classical.byContradiction fun hx => hno ⟨x, hx⟩)

/-- A natural number below three is 0, 1 or 2 (arithmetic over a natural-number variable). -/
theorem nat_lt_three_cases (k : Nat) (h : k < 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  omega

/-- **Untouched for up to three laps.** For any start σ₀, a cell on none of the origin curves of the stage fields
s, s + 1 and s + 2 keeps its symbol for n ≤ 3 laps from stage s: `iter_symbol` with `not_gammaCell_iff`, the
stage fields `lapIter k (lapIter s σ₀)` read as `lapIter (s + k) σ₀` through the reviewed `lapIter_add`. -/
theorem lapIter_add_eq_of_not_gammaCell (σ₀ : SymbolField) (s : Nat) (x : Cell)
    (h0 : ¬ GammaCell (lapIter s σ₀) x) (h1 : ¬ GammaCell (lapIter (s + 1) σ₀) x)
    (h2 : ¬ GammaCell (lapIter (s + 2) σ₀) x) (n : Nat) (hn : n ≤ 3) :
    lapIter (s + n) σ₀ x = lapIter s σ₀ x := by
  rewrite [lapIter_add s n σ₀]
  refine iter_symbol n x (fun k hk => ?_)
  rewrite [← lapIter_add s k σ₀]
  refine (not_gammaCell_iff (lapIter (s + k) σ₀) x).mp ?_
  rcases nat_lt_three_cases k (Nat.lt_of_lt_of_le hk hn) with hk0 | hk1 | hk2
  · rewrite [hk0, Nat.add_zero]
    exact h0
  · rewrite [hk1]
    exact h1
  · rewrite [hk2]
    exact h2

/-- Return times are monotone in the index (the reviewed strict `returnTime_lt_of_lt`, or equality). -/
theorem returnTime_le_of_le_index (σ₀ : SymbolField) (hs : FiniteRotorSupport σ₀) {a b : Nat} (hab : a ≤ b) :
    returnTime σ₀ hs a ≤ returnTime σ₀ hs b := by
  rcases Nat.eq_or_lt_of_le hab with heq | hlt
  · rewrite [heq]
    exact Nat.le_refl (returnTime σ₀ hs b)
  · exact Nat.le_of_lt (returnTime_lt_of_lt σ₀ hs hlt)

/-- **Visited sets grow along the returns.** For a block-aligned start, a cell visited by return a is visited by
every return b ≥ a: the reviewed `visited_mono_le` between the actual return times, which are monotone, read
through the reviewed bridge `W_returnTime_visited`. -/
theorem visitedIter_true_of_le (σ₀ : SymbolField) (hb : BlockAligned σ₀) {a b : Nat} (hab : a ≤ b) (x : Cell)
    (h : visitedIter a σ₀ emptyVisited x = true) : visitedIter b σ₀ emptyVisited x = true := by
  have hW : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport a)).visited x = true := by
    rewrite [W_returnTime_visited σ₀ hb a]
    exact h
  have hW' := visited_mono_le σ₀ (returnTime_le_of_le_index σ₀ hb.finiteRotorSupport hab) x hW
  rewrite [W_returnTime_visited σ₀ hb b] at hW'
  exact hW'

/-- For any visited set, the column-zero cutoff cell written (0, 0 + L) is the cell (0, L). -/
theorem visited_column_zero_cutoff (V : Cell → Bool) (L : Nat)
    (h : V ((0 : Int), (0 : Int) + (L : Int)) = false) : V ((0 : Int), (L : Int)) = false :=
  (congrArg (fun y : Int => V ((0 : Int), y)) (Int.zero_add (L : Int))).symm.trans h

/-- For any field, the alternating column-zero symbol sum written over the cells (0, 0 + a) is the one written over
the cells (0, a). -/
theorem alternatingSum_column_zero_add (τ : SymbolField) (L : Nat) :
    alternatingSum L (fun a => ((τ ((0 : Int), (0 : Int) + (a : Int))).val : Int)) =
      alternatingSum L (fun a => ((τ ((0 : Int), (a : Int))).val : Int)) :=
  congrArg (alternatingSum L)
    (funext fun a => congrArg (fun y : Int => ((τ ((0 : Int), y)).val : Int)) (Int.zero_add (a : Int)))

/-- Twice the value of a zero parity is zero (a closed two-case table over the variable parity). -/
theorem parity_two_mul_val_eq_zero : ∀ p : Parity, p = 0 → 2 * (p.val : Int) = 0 := by
  decide

/-- **The Nat/Int modulus step of the axis-flux argument** (integer arithmetic over variables): if A ≡ 13 and
B ≡ s modulo four in `Int`, and B − A ≡ 0, then s % 4 = 1 in `Nat`. -/
theorem nat_mod_four_eq_one_of_flux (A B C : Int) (s : Nat) (hA : A % 4 = ((13 : Nat) : Int) % 4)
    (hB : B % 4 = (s : Int) % 4) (hBA : B - A = C) (hC : C % 4 = 0) : s % 4 = 1 := by
  omega

/-- Arithmetic over a natural-number variable: for s above 9 the truncated difference 13 - s is at most three. -/
theorem nat_thirteen_sub_le_three (s : Nat) (h : ¬ s ≤ 9) : 13 - s ≤ 3 := by
  omega

/-- Arithmetic over a natural-number variable: s + 2 is s + 1 + 1. -/
theorem nat_add_two_eq_add_one_add_one (s : Nat) : s + 2 = s + 1 + 1 := by
  omega

/-- Closed arithmetic: 13 is odd. -/
theorem nat_thirteen_mod_two : 13 % 2 = 1 := by
  omega

/-- Closed arithmetic: 9 ≤ 13. -/
theorem nat_nine_le_thirteen : 9 ≤ 13 := by
  omega

/-! ## Section 5 — the alternative against the later returns -/

/-- **Every cell where σ′ differs from σ₁₃ is in the toggle mask of δ** (contraposition of the reviewed
`changedField_of_not`; σ′ is the changed field of δ). -/
theorem stage13Alternative_changed_changeMask : ∀ x : Cell, stage13Alternative x ≠ lapIter 13 blank x → changeMask stage13Change x :=
  fun x hne => Classical.byContradiction fun hnm =>
    hne (changedField_of_not (σ := lapIter 13 blank) (x := x) hnm)

/-- **Every such cell is odd in σ₁₃** (`stage13Change_changeMask_iff`, then the reviewed
`stage13Change_support_odd`). -/
theorem stage13Alternative_changed_odd : ∀ x : Cell, stage13Alternative x ≠ lapIter 13 blank x → parity (lapIter 13 blank x) = 1 := by
  intro x hne
  obtain ⟨s, hs⟩ := (stage13Change_changeMask_iff x).mp (stage13Alternative_changed_changeMask x hne)
  exact stage13Change_support_odd x s hs

/-- **No return after 13 has the field σ′** — the unconditional later-return exclusion: the general
`not_later_return_of_changed_odd` at the blank start and the base return 13, with the reviewed rotor identity
`stage13Alternative_rotor` and `stage13Alternative_changed_odd`. Neither a visited-set equality nor oddness is a
hypothesis. -/
theorem stage13Alternative_not_later : ∀ s : Nat, 13 < s → lapIter s blank ≠ stage13Alternative :=
  not_later_return_of_changed_odd blank blank_blockAligned 13 stage13Alternative stage13Alternative_rotor
    stage13Alternative_changed_odd

/-- **Return 13 does not have the field σ′** (the reviewed `stage13Alternative_ne`). -/
theorem stage13Alternative_not_at_thirteen : lapIter 13 blank ≠ stage13Alternative :=
  fun h => stage13Alternative_ne h.symm

/-- **A return with the field σ′ comes before 13** (`stage13Alternative_not_at_thirteen` and
`stage13Alternative_not_later`). -/
theorem stage13Alternative_return_lt_thirteen : ∀ s : Nat, lapIter s blank = stage13Alternative → s < 13 := by
  intro s h
  rcases Nat.lt_or_ge s 13 with hlt | hge
  · exact hlt
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · subst heq
      exact absurd h stage13Alternative_not_at_thirteen
    · exact absurd h (stage13Alternative_not_later s hgt)

/-! ## Section 6 — the window of a proposed second return -/

/-- **`BlankReturnDataEq s 13`** from the visited-set equality, the rotor identity `stage13Alternative_rotor` and
the complete stage-record identity `stage13Alternative_stageRecord` (the reviewed `blankReturnDataEq_iff`); the
rotor clause of the pair (s, 13) is the reversed rotor identity. -/
theorem stage13Alternative_return_dataEq : ∀ s : Nat, lapIter s blank = stage13Alternative → visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited → BlankReturnDataEq s 13 := by
  intro s heq hv
  have hrot : ∀ x, rotorOf (lapIter 13 blank x) = rotorOf (lapIter s blank x) := by
    rewrite [heq]
    exact fun x => (stage13Alternative_rotor x).symm
  have hrec : stageRecord (lapIter s blank) (visitedIter s blank emptyVisited) =
      stageRecord (lapIter 13 blank) (visitedIter 13 blank emptyVisited) := by
    rewrite [heq, hv]
    exact stage13Alternative_stageRecord
  exact (blankReturnDataEq_iff s 13).mpr ⟨hv, hrot, hrec⟩

/-- **The actual-history change at the earlier return**: the reviewed `collision_change_data` at the odd pair
(s, 13) makes `blankReturnChange s 13` admissible for (σ_s, V_s) with σ₁₃ its changed field. -/
theorem stage13Alternative_return_change : ∀ s : Nat, s % 2 = 1 → lapIter s blank = stage13Alternative → visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited → AdmissibleChange (lapIter s blank) (visitedIter s blank emptyVisited) (blankReturnChange s 13) ∧ lapIter 13 blank = changedField (lapIter s blank) (blankReturnChange s 13) := by
  intro s hs heq hv
  obtain ⟨_, _, _, hadm, hfield⟩ :=
    collision_change_data s 13 hs nat_thirteen_mod_two (stage13Alternative_return_dataEq s heq hv)
  exact ⟨hadm, hfield⟩

/-- **Its changed cells avoid the origin curves of stages s, s + 1 and s + 2.** A cell where σ₁₃ and σ_s differ is
in the toggle mask of the change (`changedField_of_not`), so the change is nonzero on one of its entry sides; the
admissibility fields `gamma_zero` and `next_gamma_zero` (with `lapIter_succ'`) keep it off the first two curves, and
the reviewed confinement `gammaCells_succ_subset` reduces the third curve to the second and to the companions of
lap s + 1, which `companion_zero` excludes. -/
theorem stage13Alternative_return_changed_off_gamma : ∀ s : Nat, s % 2 = 1 → lapIter s blank = stage13Alternative → visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited → ∀ x : Cell, lapIter 13 blank x ≠ lapIter s blank x → ¬ GammaCell (lapIter s blank) x ∧ ¬ GammaCell (lapIter (s + 1) blank) x ∧ ¬ GammaCell (lapIter (s + 2) blank) x := by
  intro s hs heq hv x hx
  obtain ⟨hadm, hfield⟩ := stage13Alternative_return_change s hs heq hv
  have hmask : changeMask (blankReturnChange s 13) x := Classical.byContradiction fun hnm =>
    hx ((congrFun hfield x).trans (changedField_of_not hnm))
  have h0 : ¬ GammaCell (lapIter s blank) x := fun hg =>
    hmask ((hadm.gamma_zero x hg (entryPair (oddColour x)).1).trans
      (hadm.gamma_zero x hg (entryPair (oddColour x)).2).symm)
  have h1 : ¬ GammaCell (lapIter (s + 1) blank) x := by
    intro hg
    rewrite [lapIter_succ' s blank] at hg
    exact hmask ((hadm.next_gamma_zero x hg (entryPair (oddColour x)).1).trans
      (hadm.next_gamma_zero x hg (entryPair (oddColour x)).2).symm)
  have h2 : ¬ GammaCell (lapIter (s + 2) blank) x := by
    intro hg
    rewrite [nat_add_two_eq_add_one_add_one s] at hg
    rcases gammaCells_succ_subset blank (s + 1) x hg with hg1 | hc1
    · exact h1 hg1
    · have hc : CompanionCell (lapIter (s + 1) blank) x := hc1
      rewrite [lapIter_succ' s blank] at hc
      exact hmask ((hadm.companion_zero x hc (entryPair (oddColour x)).1).trans
        (hadm.companion_zero x hc (entryPair (oddColour x)).2).symm)
  exact ⟨h0, h1, h2⟩

/-- **s ≤ 9.** Some cell changes before return 13 (σ_s = σ′ ≠ σ₁₃); it lies on none of the origin curves of stages
s, s + 1, s + 2, so if s > 9 — hence 13 = s + n with n ≤ 3, as s < 13 — it would be untouched by the laps from s to
13 and keep its symbol (`lapIter_add_eq_of_not_gammaCell`), a contradiction. -/
theorem stage13Alternative_return_le_nine : ∀ s : Nat, s % 2 = 1 → lapIter s blank = stage13Alternative → visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited → s ≤ 9 := by
  intro s hs heq hv
  apply Classical.byContradiction
  intro hgt
  have hlt : s < 13 := stage13Alternative_return_lt_thirteen s heq
  have hne : lapIter 13 blank ≠ lapIter s blank := fun h => stage13Alternative_not_at_thirteen (h.trans heq)
  obtain ⟨x, hx⟩ := symbolField_exists_ne_of_ne hne
  obtain ⟨h0, h1, h2⟩ := stage13Alternative_return_changed_off_gamma s hs heq hv x hx
  have hkeep := lapIter_add_eq_of_not_gammaCell blank s x h0 h1 h2 (13 - s) (nat_thirteen_sub_le_three s hgt)
  rewrite [Nat.add_sub_of_le (Nat.le_of_lt hlt)] at hkeep
  exact hx hkeep

/-- **s % 4 = 1.** For an unvisited cell (0, L) of V₁₃ (`column_unvisited_cutoff_exists`), unvisited at stage s too,
the axis-column symbol flux (`axis_column_symbol_flux_emod_four`) gives the alternating column-zero sums ≡ 13 at σ₁₃
and ≡ s at σ_s = σ′ modulo four in `Int`. Their difference is the alternating sum of the change contributions of δ
(`column_changedField_sum_sub`), ≡ twice the half-column parity at column zero (`column_change_sum_emod_four`, with
the cross and arc constancy of `stage13Change_admissible`, δ = 0 at the axis half-edge by
`stage13Change_zero_of_meetsLine` and `origin_meetsLine`, and δ = 0 at the unvisited (0, L)); that parity is 0 by
the stronger `stage13Change_half_column` at column zero. The `Int` congruences give s % 4 = 1 in `Nat`
(`nat_mod_four_eq_one_of_flux`). -/
theorem stage13Alternative_return_mod_four : ∀ s : Nat, lapIter s blank = stage13Alternative → visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited → s % 4 = 1 := by
  intro s heq hv
  obtain ⟨L, hL⟩ := column_unvisited_cutoff_exists 13 0 0
  have hV13 : visitedIter 13 blank emptyVisited ((0 : Int), (0 : Int) + (L : Int)) = false := hL L (Nat.le_refl L)
  have hV13' : visitedIter 13 blank emptyVisited ((0 : Int), (L : Int)) = false :=
    visited_column_zero_cutoff (visitedIter 13 blank emptyVisited) L hV13
  have hVs : visitedIter s blank emptyVisited ((0 : Int), (L : Int)) = false := by
    rewrite [hv]
    exact hV13'
  have hflux13 := axis_column_symbol_flux_emod_four 13 L hV13'
  have hfluxs := axis_column_symbol_flux_emod_four s L hVs
  rewrite [heq] at hfluxs
  have hdiff : alternatingSum L (fun a => ((stage13Alternative ((0 : Int), (0 : Int) + (a : Int))).val : Int)) -
      alternatingSum L (fun a => ((lapIter 13 blank ((0 : Int), (0 : Int) + (a : Int))).val : Int)) =
      alternatingSum L (fun a => changeContribution (lapIter 13 blank) stage13Change ((0 : Int), (0 : Int) + (a : Int))) :=
    column_changedField_sum_sub (lapIter 13 blank) stage13Change L 0 0
  rewrite [alternatingSum_column_zero_add stage13Alternative L,
    alternatingSum_column_zero_add (lapIter 13 blank) L] at hdiff
  have h0 : stage13Change ⟨((0 : Int), (0 : Int)), Side.south⟩ = 0 :=
    stage13Change_zero_of_meetsLine axisEdge (origin_meetsLine (lapIter 13 blank))
  have hLz : stage13Change ⟨((0 : Int), (0 : Int) + (L : Int)), Side.south⟩ = 0 :=
    stage13Change_admissible.unvisited_zero _ hV13 Side.south
  have hC := column_change_sum_emod_four (lapIter 13 blank) stage13Change L 0 0
    stage13Change_admissible.cross_consistent stage13Change_admissible.arc_constant h0 hLz
  rewrite [parity_two_mul_val_eq_zero _ (stage13Change_half_column 0 L hV13')] at hC
  exact nat_mod_four_eq_one_of_flux _ _ _ s hflux13 hfluxs hdiff hC

/-- **V₉ = V₁₃** for s ≤ 9 with V_s = V₁₃: V_s ⊆ V₉ ⊆ V₁₃ = V_s by `visitedIter_true_of_le` (visitedness
monotonicity along the actual return times). -/
theorem stage13Alternative_return_visited_nine : ∀ s : Nat, s ≤ 9 → visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited → visitedIter 9 blank emptyVisited = visitedIter 13 blank emptyVisited := by
  intro s hs hv
  refine funext fun x => Bool.eq_iff_iff.mpr ⟨visitedIter_true_of_le blank blank_blockAligned nat_nine_le_thirteen x,
    fun h13 => ?_⟩
  have hs13 : visitedIter s blank emptyVisited x = true := by
    rewrite [hv]
    exact h13
  exact visitedIter_true_of_le blank blank_blockAligned hs x hs13

/-- **The window lemma.** A proposed second odd return s with the field σ′ and the visited set V₁₃ satisfies
s < 13, s ≤ 9, s % 4 = 1 and V₉ = V₁₃: the conjunction of `stage13Alternative_return_lt_thirteen`,
`stage13Alternative_return_le_nine`, `stage13Alternative_return_mod_four` and
`stage13Alternative_return_visited_nine`, each proved above with its own hypotheses. -/
theorem stage13Alternative_return_window : ∀ s : Nat, s % 2 = 1 → lapIter s blank = stage13Alternative → visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited → s < 13 ∧ s ≤ 9 ∧ s % 4 = 1 ∧ visitedIter 9 blank emptyVisited = visitedIter 13 blank emptyVisited := by
  intro s hs heq hv
  have h9 : s ≤ 9 := stage13Alternative_return_le_nine s hs heq hv
  exact ⟨stage13Alternative_return_lt_thirteen s heq, h9, stage13Alternative_return_mod_four s heq hv,
    stage13Alternative_return_visited_nine s h9 hv⟩

end TurmiteLean.Parity
