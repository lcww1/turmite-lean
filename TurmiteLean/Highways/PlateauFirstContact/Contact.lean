import TurmiteLean.Highways.PlateauFirstContact.LocalLaws
import TurmiteLean.Highways.PlateauSeparation.Shadow
import TurmiteLean.Parity.ReturnSeparation

/-!
# The first single-pass contact of the return mask, chosen from the lower segment (new module)

New in the M2 plateau first-single-pass milestone of 2026-11-27; it changes no existing module, definition or theorem
statement. It imports `LocalLaws`, the plateau-separation shadow module and `TurmiteLean.Parity.ReturnSeparation` (for
`blank_stage_field_injective`); no plateau geometry.

**Definitions.** For return indices `i` and `j` of the blank start, with the return mask M = `returnMask i j`:
`SinglePass i j k x` (the commission's S_k(x)) says that the cell x lies in M and is passed exactly once by the lap at
offset `k` of the lower segment, the lap of `lapIter (i + k) Parity.blank`; `FirstSinglePass i j τ` says that τ is the
least such offset. Both read the lower segment only (the stage fields at `i + k`), with the mask of `i` and `j`.

**What is proved.** Under the collision hypotheses `i % 2 = 1`, `j % 2 = 1`, `i < j` and `BlankReturnDataEq i j` (each
statement takes exactly the ones its proof uses):
* `returnMask_nonempty`: M is not empty (otherwise `field_eq_toggle` gives equal stage fields at `i` and `j`, against
  `blank_stage_field_injective`);
* `mask_cell_single_pass`: EVERY cell of M is passed exactly once by some lap at `i + k` with `i + k < j`: the toggle
  reverses its parity between `i` and `j`, while laps passing it zero or two times keep that parity
  (`parity_constant_of_no_single_pass`, an interval induction on the actual symbol update);
* `single_pass_in_interval`: some offset `k` with `i + k < j` has a singly passed mask cell;
* `firstSinglePass_exists`: a least such offset τ exists, with `i + τ < j`; `firstSinglePass_unique` (no collision
  hypothesis): two least offsets are equal, so every later clause speaks of the same τ; `firstSinglePass_lt`:
  `i + τ < j`; `firstSinglePass_three_le` (no order hypothesis): `3 ≤ τ`, from the inherited zero counts of M at the
  offsets 0, 1 and 2.

The contact is chosen here, from the lower segment alone, before any claim about later pairs of fields. The
least-element step is proved by induction on a bound (`exists_least_of_lt`); no library search function is used.

**Inherited, not reproved.** `field_eq_toggle`, `returnMask_visitCount_zero`, `returnMask_visitCount_one_zero`,
`returnMask_visitCount_two_zero` and the definition `returnMask` (plateau-separation shadow module);
`blank_stage_field_injective`, `lapIter_succ'`, `parity_add`, `parity_increment_two`, `add_increment_zero`,
`parity_add_zero`, `parity_toggleOn`, `toggleOn_of_not`, `visitCount_cases` and `parity_add_one_ne`.

**Still open, and deferred.** The theorems on a pair of returns assume a collision, except `firstSinglePass_unique`,
which concerns least offsets only; the two helpers assume none (one is an interval induction at a single index, the
other the least-element step). Nothing here says that a collision exists; whether any collision exists, and
determination on R, stay open. Deferred: the classification of the data of shifted pairs, persistence of
the components of the support of the label difference, one-sided attachment, mirror symmetry of the contact, the
terminal normal form, terminal sliding and later admissibility of the label difference. Offsets are added to the
variable indices `i` and `j` only; no stage is evaluated at a concrete index.
-/

namespace TurmiteLean.Highways.PlateauFirstContact
open TurmiteLean.Parity PlateauSeparation

/-- The commission's S_k(x): the cell `x` lies in the return mask of `i` and `j` and is passed exactly once by the lap
at offset `k` of the lower segment (the lap of the stage field at `i + k`). -/
def SinglePass (i j k : Nat) (x : Cell) : Prop :=
  returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1

/-- `τ` is the least offset with a singly passed mask cell: some cell satisfies `SinglePass i j τ`, and no cell
satisfies `SinglePass i j k` at any smaller offset `k`. It reads the lower segment only. -/
def FirstSinglePass (i j τ : Nat) : Prop :=
  (∃ x, SinglePass i j τ x) ∧ ∀ k, k < τ → ∀ x, ¬ SinglePass i j k x

/-- Helper (the interval induction): if no lap at `i + k` with `k < n` passes the cell `x` exactly once, the symbol at
`x` has the same parity at `i + n` as at `i`. Each lap adds the increment of the visit count, and the counts 0 and 2
add an even increment. -/
theorem parity_constant_of_no_single_pass (i n : Nat) (x : Cell)
    (hno : ∀ k, k < n → visitCount (lapIter (i + k) Parity.blank) x ≠ 1) :
    parity (lapIter (i + n) Parity.blank x) = parity (lapIter i Parity.blank x) := by
  induction n with
  | zero => rw [Nat.add_zero]
  | succ n ih =>
    have step : parity (lapIter (i + n) Parity.blank x) = parity (lapIter i Parity.blank x) :=
      ih (fun k hk => hno k (Nat.lt_succ_of_lt hk))
    have e : i + (n + 1) = (i + n) + 1 := (Nat.add_assoc i n 1).symm
    rw [e, lapIter_succ']
    show parity (lapIter (i + n) Parity.blank x + increment (visitCount (lapIter (i + n) Parity.blank) x)) = _
    rcases visitCount_cases (lapIter (i + n) Parity.blank) x with c | c | c
    · rw [c, add_increment_zero]
      exact step
    · exact absurd c (hno n (Nat.lt_succ_self n))
    · rw [c, parity_add, parity_increment_two, parity_add_zero]
      exact step

/-- Helper (the least-element step, by induction on a bound `n`): a predicate on the natural numbers that holds at some
number below `n` has a least witness. -/
theorem exists_least_of_lt (P : Nat → Prop) :
    ∀ n, (∃ m, m < n ∧ P m) → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  intro n
  induction n with
  | zero =>
    intro hex
    obtain ⟨m, hm, _⟩ := hex
    exact absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
    intro hex
    obtain ⟨m, hm, pm⟩ := hex
    rcases Classical.em (∃ m', m' < n ∧ P m') with hlow | hlow
    · exact ih hlow
    · refine ⟨m, pm, fun k hk pk => hlow ⟨k, ?_, pk⟩⟩
      omega

/-- **The mask is not empty.** For odd returns `i < j` with equal data some cell lies in the return mask: if none did,
the toggle would change nothing, `field_eq_toggle` would give equal stage fields at `i` and `j`, and
`blank_stage_field_injective` would give `i = j`. -/
theorem returnMask_nonempty (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (h : BlankReturnDataEq i j) : ∃ x, returnMask i j x := by
  apply Classical.byContradiction
  intro hne
  have same : toggleOn (lapIter i Parity.blank) (returnMask i j) = lapIter i Parity.blank := by
    funext x
    exact toggleOn_of_not _ (fun hx => hne ⟨x, hx⟩)
  have e : i = j := blank_stage_field_injective i j ((field_eq_toggle i j hi hj h).trans same).symm
  exact absurd e (Nat.ne_of_lt hij)

/-- **Every mask cell is singly passed before `j`.** For odd returns `i < j` with equal data and every cell `x` of the
mask, some lap at `i + k` with `i + k < j` passes `x` exactly once: at `j` the toggle has reversed the parity at `x`
(`field_eq_toggle`, `parity_toggleOn`), whereas without a single pass the parity would be the same at `j` as at `i`
(`parity_constant_of_no_single_pass`). -/
theorem mask_cell_single_pass (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (h : BlankReturnDataEq i j) :
    ∀ x, returnMask i j x → ∃ k, i + k < j ∧ visitCount (lapIter (i + k) Parity.blank) x = 1 := by
  intro x hx
  apply Classical.byContradiction
  intro hne
  have hno : ∀ k, k < j - i → visitCount (lapIter (i + k) Parity.blank) x ≠ 1 := by
    intro k hk c
    exact hne ⟨k, by omega, c⟩
  have hp := parity_constant_of_no_single_pass i (j - i) x hno
  rw [Nat.add_sub_of_le (Nat.le_of_lt hij), field_eq_toggle i j hi hj h, parity_toggleOn, ite_eq_left hx] at hp
  exact parity_add_one_ne _ hp

/-- **A singly passed mask cell in the interval.** For odd returns `i < j` with equal data, some offset `k` with
`i + k < j` has a mask cell passed exactly once by the lap at `i + k`. -/
theorem single_pass_in_interval (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (h : BlankReturnDataEq i j) : ∃ k, i + k < j ∧ ∃ x, SinglePass i j k x := by
  obtain ⟨x, hx⟩ := returnMask_nonempty i j hi hj hij h
  obtain ⟨k, hk, c⟩ := mask_cell_single_pass i j hi hj hij h x hx
  exact ⟨k, hk, x, hx, c⟩

/-- **The least offset τ exists.** For odd returns `i < j` with equal data there is a least offset τ with a singly
passed mask cell, and `i + τ < j`. It is chosen from the lower segment alone. -/
theorem firstSinglePass_exists (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (h : BlankReturnDataEq i j) : ∃ τ, FirstSinglePass i j τ ∧ i + τ < j := by
  obtain ⟨k₀, hk₀, x₀, hx₀⟩ := single_pass_in_interval i j hi hj hij h
  obtain ⟨τ, hex, hmin⟩ :=
    exists_least_of_lt (fun k => ∃ x, SinglePass i j k x) (k₀ + 1) ⟨k₀, Nat.lt_succ_self k₀, x₀, hx₀⟩
  have hle : τ ≤ k₀ := Nat.le_of_not_gt (fun hgt => hmin k₀ hgt ⟨x₀, hx₀⟩)
  exact ⟨τ, ⟨hex, fun k hk y hy => hmin k hk ⟨y, hy⟩⟩, Nat.lt_of_le_of_lt (Nat.add_le_add_left hle i) hk₀⟩

/-- **The least offset is unique.** Two least offsets of the same pair are equal; no collision hypothesis is needed. -/
theorem firstSinglePass_unique (i j τ τ' : Nat) (h₁ : FirstSinglePass i j τ) (h₂ : FirstSinglePass i j τ') :
    τ = τ' := by
  rcases Nat.lt_trichotomy τ τ' with lt | eq | gt
  · obtain ⟨x, hx⟩ := h₁.1
    exact absurd hx (h₂.2 τ lt x)
  · exact eq
  · obtain ⟨x, hx⟩ := h₂.1
    exact absurd hx (h₁.2 τ' gt x)

/-- **The first single pass comes before `j`.** For odd returns `i < j` with equal data, the least offset τ satisfies
`i + τ < j`. -/
theorem firstSinglePass_lt (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (h : BlankReturnDataEq i j) (hτ : FirstSinglePass i j τ) : i + τ < j := by
  obtain ⟨τ', hτ', hlt⟩ := firstSinglePass_exists i j hi hj hij h
  rw [firstSinglePass_unique i j τ τ' hτ hτ']
  exact hlt

/-- **The first single pass is at offset 3 or later.** For odd returns with equal data, the least offset τ satisfies
`3 ≤ τ`: the mask has visit count zero at the offsets 0, 1 and 2 (the inherited zero-count theorems), so no mask cell
is singly passed there. No order between `i` and `j` is used. -/
theorem firstSinglePass_three_le (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) : 3 ≤ τ := by
  obtain ⟨x, hx, c⟩ := hτ.1
  apply Nat.le_of_not_gt
  intro hlt
  have z : visitCount (lapIter (i + τ) Parity.blank) x = 0 := by
    rcases (show τ = 0 ∨ τ = 1 ∨ τ = 2 by omega) with e | e | e
    · rw [e, Nat.add_zero]
      exact returnMask_visitCount_zero i j hi hj h x hx
    · rw [e]
      exact returnMask_visitCount_one_zero i j hi hj h x hx
    · rw [e]
      exact returnMask_visitCount_two_zero i j hi hj h x hx
  exact absurd (z.symm.trans c) Nat.zero_ne_one

#print axioms SinglePass
#print axioms FirstSinglePass
#print axioms parity_constant_of_no_single_pass
#print axioms exists_least_of_lt
#print axioms returnMask_nonempty
#print axioms mask_cell_single_pass
#print axioms single_pass_in_interval
#print axioms firstSinglePass_exists
#print axioms firstSinglePass_unique
#print axioms firstSinglePass_lt
#print axioms firstSinglePass_three_le

end TurmiteLean.Highways.PlateauFirstContact
