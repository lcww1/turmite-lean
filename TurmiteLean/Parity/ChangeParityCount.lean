import TurmiteLean.Parity.ChangeLabelBalance

/-!
# The parity-count formulation Q_H and its equivalence with the run-wise constraint N1 (item 5)

Item 5 of the m6-collision-constraints commission (`docs/m6_collision_constraints_instruction_verbatim.md`). On a
canonical finite interval H — the column interval H(a) = (j, y₀ + a) or the row interval H(a) = (x₀ + a, y),
a < L — put M(x) := `changeMask δ x` and B(x) := `bothArcs δ x` (δ is 1 on both entry sides, one per arc).

* `positionCount L P` is the number of positions a < L with P a: the length of `List.range L` filtered by P, each
  position of the canonical interval once, in order (never an arbitrary list). `positionCount_zero` and
  `positionCount_succ` are its unfolding lemmas.
* Q_H is `columnChangeCount` / `rowChangeCount`: the number of positions with M and parity (σ (H a)) = 1, plus the
  number of positions with B. q_H is `columnChangeParity` / `rowChangeParity`, the reviewed `natParity` of Q_H.
* `entryLabelSum_eq_mask_add_two_both`: d₁(x).val + d₂(x).val = [M(x)] + 2[B(x)] in natural numbers (the case
  M ∧ B is excluded by the reviewed `not_changeMask_of_both`). With ε_σ = 1 − 2[parity σ = 1] it gives the
  pointwise `Int` identity `changeContribution_eq_labelSum_sub` (a helper):
  D_σ,δ(x) = (d₁(x).val + d₂(x).val) − 2·([M(x) ∧ parity (σ x) = 1] + [B(x)]).
* `change_sum_emod_four_of_label_balance` (a helper along an arbitrary cell sequence): when the alternating sum of
  the entry-label sums is 0, (Σ_{a<L} (−1)^a · D_σ,δ(H a)) % 4 = 2 · q_H.val in `Int`. Its instances are
  `column_change_sum_emod_four` and `row_change_sum_emod_four` under the explicit arc, cross and boundary
  conditions, and `column_run_change_sum_emod_four` and `row_run_change_sum_emod_four` for an `AdmissibleChange`
  and a reviewed maximal run.
* The equivalences: `columnChangeParity_eq_zero_iff` and `rowChangeParity_eq_zero_iff` (q_H = 0 ↔ Q_H even, with
  no hypothesis); `column_run_change_sum_zero_iff` and `row_run_change_sum_zero_iff` (signed sum ≡ 0 modulo 4 ↔
  q_H = 0); the failure form `column_run_change_sum_of_parity_one` and `row_run_change_sum_of_parity_one` (q_H = 1
  makes the signed sum ≡ 2 modulo 4).

**Where the signs disappear.** The integer identities keep the factors (−1)^a: the exact symbol difference, the
label telescoping with both boundary terms, the pointwise identity and the zero balance. Under the balance the
signed sum equals 0 − 2·A, where A = Σ_{a<L} (−1)^a · ([M ∧ parity 1] + [B]) at H(a) still carries its signs.
Because of the factor 2, the residue of −2·A modulo 4 depends only on A modulo 2, and modulo 2 every factor (−1)^a
is 1: `alternatingSum_indicators_emod_two` is the one step that drops the signs, turning A into the plain count
Q_H modulo 2. Quadratic polarisation of q_H and the classification of its kernel are not treated here.
-/

namespace TurmiteLean.Parity
open Classical

/-- **B(x)**: δ is 1 on both entry sides of x (one per arc), d₁(x) = 1 ∧ d₂(x) = 1. -/
def bothArcs (δ : Labels) (x : Cell) : Prop :=
  δ ⟨x, (entryPair (oddColour x)).1⟩ = 1 ∧ δ ⟨x, (entryPair (oddColour x)).2⟩ = 1

/-- **The number of positions** a < L satisfying P: the length of `List.range L` filtered by P (each position of
the canonical interval once, in order). -/
noncomputable def positionCount (L : Nat) (P : Nat → Prop) : Nat :=
  ((List.range L).filter fun a => decide (P a)).length

/-- **Q_H on the column interval** (j, y₀ + a), a < L: the positions with M and parity 1, plus the positions
with B. -/
noncomputable def columnChangeCount (σ : SymbolField) (δ : Labels) (j y₀ : Int) (L : Nat) : Nat :=
  positionCount L (fun a => changeMask δ (j, y₀ + (a : Int)) ∧ parity (σ (j, y₀ + (a : Int))) = 1) +
    positionCount L (fun a => bothArcs δ (j, y₀ + (a : Int)))

/-- **Q_H on the row interval** (x₀ + a, y), a < L: the positions with M and parity 1, plus the positions with
B. -/
noncomputable def rowChangeCount (σ : SymbolField) (δ : Labels) (x₀ y : Int) (L : Nat) : Nat :=
  positionCount L (fun a => changeMask δ (x₀ + (a : Int), y) ∧ parity (σ (x₀ + (a : Int), y)) = 1) +
    positionCount L (fun a => bothArcs δ (x₀ + (a : Int), y))

/-- **q_H on the column interval**: the parity of Q_H, through the reviewed `natParity`. -/
noncomputable def columnChangeParity (σ : SymbolField) (δ : Labels) (j y₀ : Int) (L : Nat) : Parity :=
  natParity (columnChangeCount σ δ j y₀ L)

/-- **q_H on the row interval**: the parity of Q_H, through the reviewed `natParity`. -/
noncomputable def rowChangeParity (σ : SymbolField) (δ : Labels) (x₀ y : Int) (L : Nat) : Parity :=
  natParity (rowChangeCount σ δ x₀ y L)

/-- The empty interval has no position. -/
theorem positionCount_zero : ∀ (P : Nat → Prop), positionCount 0 P = 0 :=
  fun _ => rfl

/-- One more position: the count grows by one exactly when P holds at L. -/
theorem positionCount_succ : ∀ (L : Nat) (P : Nat → Prop), positionCount (L + 1) P = positionCount L P + (if P L then 1 else 0) := by
  intro L P
  show ((List.range (L + 1)).filter fun a => decide (P a)).length =
    ((List.range L).filter fun a => decide (P a)).length + (if P L then 1 else 0)
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : P L
  · rw [List.filter_cons_of_pos (p := fun a => decide (P a)) (a := L) (l := []) (decide_eq_true h),
      ite_eq_left h]
    rfl
  · have hp : ¬ decide (P L) = true := by
      rw [decide_eq_false h]
      exact Bool.false_ne_true
    rw [List.filter_cons_of_neg (p := fun a => decide (P a)) (a := L) (l := []) hp, ite_eq_right h]
    rfl

/-- **Item 5, the pointwise identity** d₁(x).val + d₂(x).val = [M(x)] + 2[B(x)] (natural numbers; a closed
`Parity` table in each case; M and B exclude each other). -/
theorem entryLabelSum_eq_mask_add_two_both : ∀ (δ : Labels) (x : Cell), entryLabelSum δ x = (if changeMask δ x then 1 else 0) + 2 * (if bothArcs δ x then 1 else 0) := by
  intro δ x
  have t1 : ∀ a b : Parity, a ≠ b → a.val + b.val = 1 + 2 * 0 := by decide
  have t2 : ∀ a b : Parity, a = 1 → b = 1 → a.val + b.val = 0 + 2 * 1 := by decide
  have t3 : ∀ a b : Parity, ¬ a ≠ b → ¬ (a = 1 ∧ b = 1) → a.val + b.val = 0 + 2 * 0 := by decide
  show (δ ⟨x, (entryPair (oddColour x)).1⟩).val + (δ ⟨x, (entryPair (oddColour x)).2⟩).val = _
  by_cases hM : changeMask δ x
  · have hB : ¬ bothArcs δ x := fun hb => not_changeMask_of_both hb.1 hb.2 hM
    rw [ite_eq_left hM, ite_eq_right hB]
    exact t1 _ _ hM
  · by_cases hB : bothArcs δ x
    · rw [ite_eq_right hM, ite_eq_left hB]
      exact t2 _ _ hB.1 hB.2
    · rw [ite_eq_right hM, ite_eq_right hB]
      exact t3 _ _ hM hB

/-- **ε_σ = 1 − 2[parity σ = 1] combined with the pointwise identity** (a helper, in `Int`):
D_σ,δ(x) = (d₁(x).val + d₂(x).val) − 2·([M(x) ∧ parity (σ x) = 1] + [B(x)]). -/
theorem changeContribution_eq_labelSum_sub : ∀ (σ : SymbolField) (δ : Labels) (x : Cell), changeContribution σ δ x = (entryLabelSum δ x : Int) - 2 * ((if changeMask δ x ∧ parity (σ x) = 1 then (1 : Int) else 0) + (if bothArcs δ x then (1 : Int) else 0)) := by
  intro σ δ x
  have hS := entryLabelSum_eq_mask_add_two_both δ x
  by_cases hM : changeMask δ x
  · have hB : ¬ bothArcs δ x := fun hb => not_changeMask_of_both hb.1 hb.2 hM
    rw [ite_eq_left hM, ite_eq_right hB] at hS
    have hI2 : (if bothArcs δ x then (1 : Int) else 0) = 0 := ite_eq_right hB
    rcases parity_cases (parity (σ x)) with hp | hp
    · have hn : ¬ (changeMask δ x ∧ parity (σ x) = 1) := fun h => absurd (hp.symm.trans h.2) (by decide)
      have hI1 : (if changeMask δ x ∧ parity (σ x) = 1 then (1 : Int) else 0) = 0 := ite_eq_right hn
      have hD : changeContribution σ δ x = 1 := (changeContribution_of σ δ x hM).trans (ite_eq_left hp)
      omega
    · have hne : ¬ parity (σ x) = 0 := fun h => absurd (h.symm.trans hp) (by decide)
      have hI1 : (if changeMask δ x ∧ parity (σ x) = 1 then (1 : Int) else 0) = 1 :=
        ite_eq_left (And.intro hM hp)
      have hD : changeContribution σ δ x = -1 := (changeContribution_of σ δ x hM).trans (ite_eq_right hne)
      omega
  · have hn : ¬ (changeMask δ x ∧ parity (σ x) = 1) := fun h => hM h.1
    have hI1 : (if changeMask δ x ∧ parity (σ x) = 1 then (1 : Int) else 0) = 0 := ite_eq_right hn
    have hD : changeContribution σ δ x = 0 := changeContribution_of_not σ δ x hM
    rw [ite_eq_right hM] at hS
    by_cases hB : bothArcs δ x
    · rw [ite_eq_left hB] at hS
      have hI2 : (if bothArcs δ x then (1 : Int) else 0) = 1 := ite_eq_left hB
      omega
    · rw [ite_eq_right hB] at hS
      have hI2 : (if bothArcs δ x then (1 : Int) else 0) = 0 := ite_eq_right hB
      omega

/-- **Linearity of the alternating sum** (a helper): a constant factor moves out of it. -/
theorem alternatingSum_mul_left : ∀ (L : Nat) (c : Int) (f : Nat → Int), alternatingSum L (fun a => c * f a) = c * alternatingSum L f := by
  intro L c f
  induction L with
  | zero =>
    rw [alternatingSum_zero, alternatingSum_zero, Int.mul_zero]
  | succ L ih =>
    rw [alternatingSum_succ, alternatingSum_succ, ih, Int.mul_add, Int.mul_left_comm]

/-- **Modulo 2 the alternating signs disappear** (a helper): the alternating sum of two 0/1 indicators is
congruent modulo 2 to the number of positions a < L at which the first holds plus the number at which the second
holds, because each factor (−1)^a is ±1, hence ≡ 1 modulo 2. -/
theorem alternatingSum_indicators_emod_two : ∀ (L : Nat) (P Q : Nat → Prop), alternatingSum L (fun a => (if P a then (1 : Int) else 0) + (if Q a then (1 : Int) else 0)) % 2 = ((positionCount L P + positionCount L Q : Nat) : Int) % 2 := by
  have hpow : ∀ n : Nat, (-1 : Int) ^ n = 1 ∨ (-1 : Int) ^ n = -1 := by
    intro n
    induction n with
    | zero => exact Or.inl (Int.pow_zero _)
    | succ n ihn =>
      rw [Int.pow_succ]
      rcases ihn with h | h
      · rw [h, Int.one_mul]
        exact Or.inr rfl
      · rw [h, Int.neg_one_mul, Int.neg_neg]
        exact Or.inl rfl
  have hind : ∀ R : Prop, (if R then (1 : Int) else 0) = ((if R then (1 : Nat) else 0 : Nat) : Int) := by
    intro R
    by_cases h : R
    · rewrite [ite_eq_left h, ite_eq_left h]
      rfl
    · rewrite [ite_eq_right h, ite_eq_right h]
      rfl
  intro L P Q
  induction L with
  | zero =>
    rewrite [alternatingSum_zero, positionCount_zero, positionCount_zero]
    omega
  | succ L ih =>
    rw [alternatingSum_succ, positionCount_succ, positionCount_succ, hind (P L), hind (Q L)]
    rcases hpow L with hs | hs
    · rw [hs]
      omega
    · rw [hs]
      omega

/-- **Item 5, the modulo-four reduction along an arbitrary cell sequence** (a helper): if the alternating sum of
the entry-label sums is 0, the signed change sum is, modulo 4, twice the parity of the count. The summand is
rewritten by `changeContribution_eq_labelSum_sub`; the sum splits by `alternatingSum_sub` and
`alternatingSum_mul_left`; the balance removes the first part; `alternatingSum_indicators_emod_two` reads the rest
modulo 2. The two `Decidable` instances of the conjunction indicator (the structural one of the pointwise
identity and the classical one of the generic count) are identified by `Subsingleton.elim`. -/
theorem change_sum_emod_four_of_label_balance : ∀ (σ : SymbolField) (δ : Labels) (H : Nat → Cell) (L : Nat), alternatingSum L (fun a => (entryLabelSum δ (H a) : Int)) = 0 → alternatingSum L (fun a => changeContribution σ δ (H a)) % 4 = 2 * ((natParity (positionCount L (fun a => changeMask δ (H a) ∧ parity (σ (H a)) = 1) + positionCount L (fun a => bothArcs δ (H a)))).val : Int) := by
  intro σ δ H L hbal
  have hpt : alternatingSum L (fun a => changeContribution σ δ (H a)) =
      alternatingSum L (fun a => (entryLabelSum δ (H a) : Int) -
        2 * ((if changeMask δ (H a) ∧ parity (σ (H a)) = 1 then (1 : Int) else 0) +
          (if bothArcs δ (H a) then (1 : Int) else 0))) :=
    congrArg (alternatingSum L) (funext fun a => changeContribution_eq_labelSum_sub σ δ (H a))
  have hinst : alternatingSum L (fun a => (if changeMask δ (H a) ∧ parity (σ (H a)) = 1 then (1 : Int) else 0) +
        (if bothArcs δ (H a) then (1 : Int) else 0)) =
      alternatingSum L (fun a => @ite Int (changeMask δ (H a) ∧ parity (σ (H a)) = 1)
          (Classical.propDecidable (changeMask δ (H a) ∧ parity (σ (H a)) = 1)) 1 0 +
        (if bothArcs δ (H a) then (1 : Int) else 0)) :=
    congrArg (alternatingSum L) (funext fun a =>
      congrArg (fun t => t + (if bothArcs δ (H a) then (1 : Int) else 0))
        (congrArg (fun i => @ite Int (changeMask δ (H a) ∧ parity (σ (H a)) = 1) i (1 : Int) 0)
          (Subsingleton.elim _ _)))
  have hmod := alternatingSum_indicators_emod_two L (fun a => changeMask δ (H a) ∧ parity (σ (H a)) = 1)
    (fun a => bothArcs δ (H a))
  have hnp : (natParity (positionCount L (fun a => changeMask δ (H a) ∧ parity (σ (H a)) = 1) +
      positionCount L (fun a => bothArcs δ (H a)))).val =
      (positionCount L (fun a => changeMask δ (H a) ∧ parity (σ (H a)) = 1) +
        positionCount L (fun a => bothArcs δ (H a))) % 2 := rfl
  rw [hpt, alternatingSum_sub, alternatingSum_mul_left, hbal, hinst]
  omega

/-- **Item 5 along a column, under the explicit arc, cross and boundary conditions**: (Σ_{a<L} (−1)^a ·
D_σ,δ(j, y₀ + a)) % 4 = 2 · q_H.val. -/
theorem column_change_sum_emod_four : ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (j y₀ : Int), (∀ p, δ (cross p) = δ p) → (∀ p, δ ((tiling σ).internal p) = δ p) → δ ⟨(j, y₀), Side.south⟩ = 0 → δ ⟨(j, y₀ + (L : Int)), Side.south⟩ = 0 → alternatingSum L (fun a => changeContribution σ δ (j, y₀ + (a : Int))) % 4 = 2 * ((columnChangeParity σ δ j y₀ L).val : Int) :=
  fun σ δ L j y₀ hcross harc h0 hL =>
    change_sum_emod_four_of_label_balance σ δ (fun a => (j, y₀ + (a : Int))) L
      (column_label_balance_of_zero_boundary σ δ L j y₀ hcross harc h0 hL)

/-- **Item 5 along a row, under the explicit arc, cross and boundary conditions**: (Σ_{a<L} (−1)^a ·
D_σ,δ(x₀ + a, y)) % 4 = 2 · q_H.val. -/
theorem row_change_sum_emod_four : ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (x₀ y : Int), (∀ p, δ (cross p) = δ p) → (∀ p, δ ((tiling σ).internal p) = δ p) → δ ⟨(x₀, y), Side.west⟩ = 0 → δ ⟨(x₀ + (L : Int), y), Side.west⟩ = 0 → alternatingSum L (fun a => changeContribution σ δ (x₀ + (a : Int), y)) % 4 = 2 * ((rowChangeParity σ δ x₀ y L).val : Int) :=
  fun σ δ L x₀ y hcross harc h0 hL =>
    change_sum_emod_four_of_label_balance σ δ (fun a => (x₀ + (a : Int), y)) L
      (row_label_balance_of_zero_boundary σ δ L x₀ y hcross harc h0 hL)

/-- **Item 5 for an admissible change on a maximal column run**. -/
theorem column_run_change_sum_emod_four : ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange σ V δ → MaximalColumnRun V j y₀ L → alternatingSum L (fun a => changeContribution σ δ (j, y₀ + (a : Int))) % 4 = 2 * ((columnChangeParity σ δ j y₀ L).val : Int) :=
  fun σ V δ L j y₀ hδ hrun =>
    change_sum_emod_four_of_label_balance σ δ (fun a => (j, y₀ + (a : Int))) L
      (column_run_label_balance σ V δ L j y₀ hδ hrun)

/-- **Item 5 for an admissible change on a maximal row run**. -/
theorem row_run_change_sum_emod_four : ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (x₀ y : Int), AdmissibleChange σ V δ → MaximalRowRun V x₀ y L → alternatingSum L (fun a => changeContribution σ δ (x₀ + (a : Int), y)) % 4 = 2 * ((rowChangeParity σ δ x₀ y L).val : Int) :=
  fun σ V δ L x₀ y hδ hrun =>
    change_sum_emod_four_of_label_balance σ δ (fun a => (x₀ + (a : Int), y)) L
      (row_run_label_balance σ V δ L x₀ y hδ hrun)

/-- **q_H = 0 exactly when Q_H is even** (column interval; no hypothesis). -/
theorem columnChangeParity_eq_zero_iff : ∀ (σ : SymbolField) (δ : Labels) (j y₀ : Int) (L : Nat), columnChangeParity σ δ j y₀ L = 0 ↔ columnChangeCount σ δ j y₀ L % 2 = 0 := by
  intro σ δ j y₀ L
  constructor
  · intro h
    exact congrArg Fin.val h
  · intro h
    exact Fin.ext h

/-- **q_H = 0 exactly when Q_H is even** (row interval; no hypothesis). -/
theorem rowChangeParity_eq_zero_iff : ∀ (σ : SymbolField) (δ : Labels) (x₀ y : Int) (L : Nat), rowChangeParity σ δ x₀ y L = 0 ↔ rowChangeCount σ δ x₀ y L % 2 = 0 := by
  intro σ δ x₀ y L
  constructor
  · intro h
    exact congrArg Fin.val h
  · intro h
    exact Fin.ext h

/-- **Item 5, the equivalence on a maximal column run**: the signed change sum is ≡ 0 modulo 4 exactly when
q_H = 0. -/
theorem column_run_change_sum_zero_iff : ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange σ V δ → MaximalColumnRun V j y₀ L → (alternatingSum L (fun a => changeContribution σ δ (j, y₀ + (a : Int))) % 4 = 0 ↔ columnChangeParity σ δ j y₀ L = 0) := by
  intro σ V δ L j y₀ hδ hrun
  have h := column_run_change_sum_emod_four σ V δ L j y₀ hδ hrun
  have h2 : (0 : Parity).val = 0 := rfl
  constructor
  · intro hz
    apply Fin.ext
    omega
  · intro hq
    have h1 := congrArg Fin.val hq
    omega

/-- **Item 5, the equivalence on a maximal row run**: the signed change sum is ≡ 0 modulo 4 exactly when
q_H = 0. -/
theorem row_run_change_sum_zero_iff : ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (x₀ y : Int), AdmissibleChange σ V δ → MaximalRowRun V x₀ y L → (alternatingSum L (fun a => changeContribution σ δ (x₀ + (a : Int), y)) % 4 = 0 ↔ rowChangeParity σ δ x₀ y L = 0) := by
  intro σ V δ L x₀ y hδ hrun
  have h := row_run_change_sum_emod_four σ V δ L x₀ y hδ hrun
  have h2 : (0 : Parity).val = 0 := rfl
  constructor
  · intro hz
    apply Fin.ext
    omega
  · intro hq
    have h1 := congrArg Fin.val hq
    omega

/-- **Item 5, the failure form on a maximal column run**: q_H = 1 makes the signed change sum ≡ 2 modulo 4. -/
theorem column_run_change_sum_of_parity_one : ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange σ V δ → MaximalColumnRun V j y₀ L → columnChangeParity σ δ j y₀ L = 1 → alternatingSum L (fun a => changeContribution σ δ (j, y₀ + (a : Int))) % 4 = 2 := by
  intro σ V δ L j y₀ hδ hrun hq
  have h := column_run_change_sum_emod_four σ V δ L j y₀ hδ hrun
  have h1 := congrArg Fin.val hq
  have h2 : (1 : Parity).val = 1 := rfl
  omega

/-- **Item 5, the failure form on a maximal row run**: q_H = 1 makes the signed change sum ≡ 2 modulo 4. -/
theorem row_run_change_sum_of_parity_one : ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (x₀ y : Int), AdmissibleChange σ V δ → MaximalRowRun V x₀ y L → rowChangeParity σ δ x₀ y L = 1 → alternatingSum L (fun a => changeContribution σ δ (x₀ + (a : Int), y)) % 4 = 2 := by
  intro σ V δ L x₀ y hδ hrun hq
  have h := row_run_change_sum_emod_four σ V δ L x₀ y hδ hrun
  have h1 := congrArg Fin.val hq
  have h2 : (1 : Parity).val = 1 := rfl
  omega

end TurmiteLean.Parity
