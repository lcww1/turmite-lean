import TurmiteLean.Parity.ComponentToggle

/-!
# The two local laws of a low-bit toggle under one lap, and the H1 lemma (new module)

New in the M2 plateau first-single-pass milestone of 2026-11-27; it changes no existing module, definition or theorem
statement. It imports one existing Parity module and no Highways module, and it uses no stage certificate: both laws
and the H1 lemma hold for an ARBITRARY symbol field σ and an ARBITRARY cell predicate T.

**What is proved.**
* `lapSymbols_toggleOn_iff` (the first law): the lap commutes with the toggle on T,
  `lapSymbols (toggleOn σ T) = toggleOn (lapSymbols σ) T`, exactly when no cell of T has visit count 1. A double pass
  commutes with the low-bit toggle (`flip0_add_increment_two`), a single pass does not
  (`flip0_add_increment_one_ne`). This sharpens the inherited `lapSymbols_toggleOn`, whose hypothesis is count 0 on T.
* `rotorOf_lapSymbols_toggleOn_ne_iff` (the second law, pointwise at every cell x): after one lap the rotors of the
  toggled and of the untoggled field differ at x exactly when T x holds and x has visit count 1.
* `no_double_pass_of_H1` (the H1 lemma): if σ and `toggleOn σ T` both satisfy H1, no cell of T has visit count 2. A
  double pass would give both symbols parity zero at x, whereas the toggle reverses the parity there.

**How.** `visitCount_toggleOn` (a toggle keeps every visit count) and the three cases 0, 1 and 2 of
`visitCount_cases`; the symbol and parity identities are finite case tables over the four symbols and the two
parities (`flip0_add_increment_two`, `flip0_add_increment_one_ne`, `rotorOf_flip0_add_increment_one_ne`,
`parity_zero_add_one_ne_zero`, and the inherited `add_increment_zero`, `rotorOf_flip0`, `rotorOf_add_two`,
`parity_flip0`).

**Generic helpers for the sibling modules.** `gammaParity_toggleOn` (a toggle keeps the origin-curve indicator) and
the parity tables `parity_add_add_self_cancel` and `parity_add_add_swap`; like the laws they hold for every field and
every predicate and use no stage certificate.

**Inherited, not reproved.** `visitCount_toggleOn`, `onGamma_toggleOn`, `toggleOn_of`, `toggleOn_of_not`,
`visitCount_cases`, `add_increment_zero`, `rotorOf_flip0`, `rotorOf_add_two`, `parity_flip0`, `gammaParity_of`,
`gammaParity_of_not`, and the definitions `lapSymbols`, `toggleOn`, `flip0`, `increment`, `visitCount`, `rotorOf`,
`parity`, `gammaParity`, `OnGamma` and `H1`.

**Still open, and deferred.** Nothing here concerns a collision; whether any collision exists, and determination on
R, stay open. Deferred (not stated here or in the sibling modules): the classification of the data of shifted pairs,
persistence of the components of the support of the label difference, one-sided attachment, mirror symmetry of the
contact, the terminal normal form, terminal sliding and later admissibility of the label difference. No stage of any
execution is constructed or evaluated.
-/

namespace TurmiteLean.Highways.PlateauFirstContact
open TurmiteLean.Parity

/-- Helper (a four-case table over the symbols): a double pass commutes with the low-bit toggle,
`flip0 a + increment 2 = flip0 (a + increment 2)`. -/
theorem flip0_add_increment_two (a : Symbol) : flip0 a + increment 2 = flip0 (a + increment 2) := by
  revert a; decide

/-- Helper (a four-case table over the symbols): a single pass does not commute with the low-bit toggle,
`flip0 a + increment 1 ≠ flip0 (a + increment 1)` (the two differ by 2). -/
theorem flip0_add_increment_one_ne (a : Symbol) : flip0 a + increment 1 ≠ flip0 (a + increment 1) := by
  revert a; decide

/-- Helper (a four-case table over the symbols): after a single pass the rotors of a symbol and of its low-bit toggle
differ (one of the two symbols is odd, and a single pass switches the rotor of an odd symbol only). -/
theorem rotorOf_flip0_add_increment_one_ne (a : Symbol) :
    rotorOf (flip0 a + increment 1) ≠ rotorOf (a + increment 1) := by
  revert a; decide

/-- Helper (a parity table): one added to an even parity is not even, `0 + 1 ≠ 0` in `Parity`. -/
theorem parity_zero_add_one_ne_zero : (0 : Parity) + 1 ≠ 0 := by
  decide

/-- **The first local law.** For every symbol field σ and every cell predicate T, lapping the toggled field gives the
toggle of the lapped field exactly when no cell of T is passed exactly once. -/
theorem lapSymbols_toggleOn_iff (σ : SymbolField) (T : Cell → Prop) :
    lapSymbols (toggleOn σ T) = toggleOn (lapSymbols σ) T ↔ ∀ x, T x → visitCount σ x ≠ 1 := by
  constructor
  · intro heq x hx h1
    have l : lapSymbols (toggleOn σ T) x = flip0 (σ x) + increment 1 := by
      show toggleOn σ T x + increment (visitCount (toggleOn σ T) x) = _
      rw [visitCount_toggleOn, h1, toggleOn_of σ hx]
    have r : toggleOn (lapSymbols σ) T x = flip0 (σ x + increment 1) := by
      rw [toggleOn_of (lapSymbols σ) hx]
      show flip0 (σ x + increment (visitCount σ x)) = _
      rw [h1]
    exact flip0_add_increment_one_ne (σ x) (l.symm.trans ((congrFun heq x).trans r))
  · intro hno
    funext x
    show toggleOn σ T x + increment (visitCount (toggleOn σ T) x) = toggleOn (lapSymbols σ) T x
    rw [visitCount_toggleOn]
    rcases Classical.em (T x) with hx | hx
    · rw [toggleOn_of σ hx, toggleOn_of (lapSymbols σ) hx]
      show flip0 (σ x) + increment (visitCount σ x) = flip0 (σ x + increment (visitCount σ x))
      rcases visitCount_cases σ x with c | c | c
      · rw [c, add_increment_zero (flip0 (σ x)), add_increment_zero (σ x)]
      · exact absurd c (hno x hx)
      · rw [c]
        exact flip0_add_increment_two (σ x)
    · rw [toggleOn_of_not σ hx, toggleOn_of_not (lapSymbols σ) hx]
      rfl

/-- **The second local law, pointwise.** For every symbol field σ, cell predicate T and cell x, after one lap the
rotor of the toggled field differs from the rotor of the untoggled field at x exactly when x satisfies T and is passed
exactly once. -/
theorem rotorOf_lapSymbols_toggleOn_ne_iff (σ : SymbolField) (T : Cell → Prop) (x : Cell) :
    rotorOf (lapSymbols (toggleOn σ T) x) ≠ rotorOf (lapSymbols σ x) ↔ T x ∧ visitCount σ x = 1 := by
  have l : lapSymbols (toggleOn σ T) x = toggleOn σ T x + increment (visitCount σ x) := by
    show toggleOn σ T x + increment (visitCount (toggleOn σ T) x) = _
    rw [visitCount_toggleOn]
  have r : lapSymbols σ x = σ x + increment (visitCount σ x) := rfl
  rw [l, r]
  rcases Classical.em (T x) with hx | hx
  · rw [toggleOn_of σ hx]
    rcases visitCount_cases σ x with c | c | c
    · rw [c, add_increment_zero (flip0 (σ x)), add_increment_zero (σ x), rotorOf_flip0]
      exact ⟨fun hne => (hne rfl).elim, fun hc => absurd hc.2 Nat.zero_ne_one⟩
    · rw [c]
      exact ⟨fun _ => ⟨hx, rfl⟩, fun _ => rotorOf_flip0_add_increment_one_ne (σ x)⟩
    · rw [c, rotorOf_add_two (flip0 (σ x)), rotorOf_add_two (σ x), rotorOf_flip0]
      exact ⟨fun hne => (hne rfl).elim, fun hc => absurd hc.2 (by decide)⟩
  · rw [toggleOn_of_not σ hx]
    exact ⟨fun hne => (hne rfl).elim, fun hc => absurd hc.1 hx⟩

/-- **The H1 lemma.** If σ and its toggle on T both satisfy H1, no cell of T is passed twice: a double pass would give
both symbols parity zero at the cell (H1 for each field, the toggle keeping the visit count), whereas the toggle
reverses the parity there (`parity_flip0`). -/
theorem no_double_pass_of_H1 (σ : SymbolField) (T : Cell → Prop) (h1 : H1 σ) (h2 : H1 (toggleOn σ T)) :
    ∀ x, T x → visitCount σ x ≠ 2 := by
  intro x hx c
  have p1 : parity (σ x) = 0 := h1 x c
  have c' : visitCount (toggleOn σ T) x = 2 := by
    rw [visitCount_toggleOn]
    exact c
  have p2 : parity (toggleOn σ T x) = 0 := h2 x c'
  rw [toggleOn_of σ hx, parity_flip0, p1] at p2
  exact parity_zero_add_one_ne_zero p2

/-- Helper: a toggle keeps the origin-curve indicator, `gammaParity (toggleOn σ T) = gammaParity σ`, for every symbol
field σ and cell predicate T (the toggle keeps the tiling, hence the origin curve, `onGamma_toggleOn`). -/
theorem gammaParity_toggleOn (σ : SymbolField) (T : Cell → Prop) : gammaParity (toggleOn σ T) = gammaParity σ := by
  funext p
  rcases Classical.em (OnGamma σ p) with hp | hp
  · have hp' : OnGamma (toggleOn σ T) p := by
      rw [onGamma_toggleOn]
      exact hp
    rw [gammaParity_of _ _ hp', gammaParity_of _ _ hp]
  · have hp' : ¬ OnGamma (toggleOn σ T) p := by
      rw [onGamma_toggleOn]
      exact hp
    rw [gammaParity_of_not _ _ hp', gammaParity_of_not _ _ hp]

/-- Helper (a parity table): `a + (a + b) = b`. -/
theorem parity_add_add_self_cancel (a b : Parity) : a + (a + b) = b := by
  revert a b; decide

/-- Helper (a parity table): `a + b + c = a + c + b`. -/
theorem parity_add_add_swap (a b c : Parity) : a + b + c = a + c + b := by
  revert a b c; decide

#print axioms flip0_add_increment_two
#print axioms flip0_add_increment_one_ne
#print axioms rotorOf_flip0_add_increment_one_ne
#print axioms parity_zero_add_one_ne_zero
#print axioms lapSymbols_toggleOn_iff
#print axioms rotorOf_lapSymbols_toggleOn_ne_iff
#print axioms no_double_pass_of_H1
#print axioms gammaParity_toggleOn
#print axioms parity_add_add_self_cancel
#print axioms parity_add_add_swap

end TurmiteLean.Highways.PlateauFirstContact
