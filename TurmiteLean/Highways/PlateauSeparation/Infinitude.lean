import TurmiteLean.Highways.PlateauSeparation.EndStrip

/-!
# Infinitely many isolated odd returns (new module)

New in the M2 plateau end-strip milestone of 2026-11-26; it is not one of the M5 sources, and it changes no existing
module, definition or theorem statement. It completes in Lean the sketch of Appendix A.8 of the plateau-separation
audit.

**What is proved, one transition at a time.**
* `H4_lower` and `H4_unbounded`: an unbounded rank gives unbounded first-hit times `H4 m` on the positive ranks
  (from `rank_rises`; `H4_lower` uses only `rank_rises` and `0 ≤ H4 1`, never the value of `H4 1`);
* `tour_H4_mono` and `tour_H4_unbounded`: the discovery-tour index `tour (H4 m)` is nondecreasing on the positive
  ranks (`tour_mono`) and unbounded (`le_tour_iff`, from the unbounded first-hit times);
* `tour_H4_strict_increase`: the discovery-tour index has arbitrarily late strict increases (by contradiction: without
  a strict increase from some rank on, the index would stay at its value there, against its unboundedness);
* `late_nonempty_plateau`: a strict increase at `m` makes the plateau of `m` nonempty, hence proper, with an
  arbitrarily late first return;
* `infinitely_many_isolated_odd_returns`: the last odd return `lastReturn m - 1` of such a plateau is isolated among
  all odd returns (`last_odd_return_isolated`), so beyond every `N` lies an isolated odd return index.
No hypothesis of infinitely many nonempty plateaus or of isolated returns is assumed anywhere.

**Read plainly.** Infinitely many isolated odd returns does not mean that every odd return is isolated. No density or
frequency estimate is proved. No algorithm for identifying such returns from permitted input is supplied.
Determination on R remains neither proved nor refuted.

**Inherited, not reproved.** `rank_rises`, `tour` and `H4` (zero tours and area clock), `tour_mono` and `le_tour_iff`
(plateau geometry), `T` (growth clock), and, from the end-strip module, `nonempty_proper`, `last_odd_return_mem` and
`last_odd_return_isolated`. No discovery time, tour index or return is evaluated.
-/

namespace TurmiteLean.Highways.PlateauSeparation
open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Plateau

/-- The first-hit times keep up with the ranks: `m ≤ H4 m + 1` for every positive rank `m` (induction with
`rank_rises`; at `m = 1` only `0 ≤ H4 1` is used). -/
theorem H4_lower (m : Nat) (pos : 0 < m) : m ≤ H4 m + 1 := by
  induction m with
  | zero => exact absurd pos (Nat.lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact Nat.succ_le_succ (Nat.zero_le _)
    · have rise := rank_rises n hn
      have prev := ih hn
      omega

/-- The first-hit times of the positive ranks are unbounded: for every `N` some positive rank `m` has `N < H4 m`. -/
theorem H4_unbounded (N : Nat) : ∃ m : Nat, 0 < m ∧ N < H4 m := by
  have lower := H4_lower (N + 2) (by omega)
  exact ⟨N + 2, by omega, by omega⟩

/-- The discovery-tour index is nondecreasing on the positive ranks: `tour (H4 m) ≤ tour (H4 n)` for `0 < m ≤ n`
(induction with `rank_rises` and `tour_mono`). -/
theorem tour_H4_mono (m n : Nat) (pos : 0 < m) (h : m ≤ n) : tour (H4 m) ≤ tour (H4 n) := by
  induction n with
  | zero => exact absurd pos (by omega)
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with lt | ge
    · have hmn : m ≤ n := by omega
      have step := tour_mono (Nat.le_of_lt (rank_rises n (by omega)))
      exact Nat.le_trans (ih hmn) step
    · have e : m = n + 1 := by omega
      subst e
      exact Nat.le_refl _

/-- The discovery-tour index is unbounded on the positive ranks: for every `N` some positive rank `m` has
`N < tour (H4 m)` (a first-hit time beyond the return time `T (N + 1)`, and `le_tour_iff`). -/
theorem tour_H4_unbounded (N : Nat) : ∃ m : Nat, 0 < m ∧ N < tour (H4 m) := by
  obtain ⟨m, pos, big⟩ := H4_unbounded (T (N + 1))
  have reached := (le_tour_iff (N + 1) (H4 m)).mpr (Nat.le_of_lt big)
  exact ⟨m, pos, by omega⟩

/-- Helper: without a strict increase of the discovery-tour index from the rank `m₀` on, the index stays at most its
value at `m₀`: `tour (H4 (m₀ + d)) ≤ tour (H4 m₀)` for every `d` (induction on `d`). -/
theorem tour_H4_flat_of_no_increase (m₀ : Nat)
    (flat : ∀ k : Nat, m₀ ≤ k → ¬ tour (H4 k) < tour (H4 (k + 1))) :
    ∀ d : Nat, tour (H4 (m₀ + d)) ≤ tour (H4 m₀) := by
  intro d
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have hd := flat (m₀ + d) (Nat.le_add_right m₀ d)
    have e : m₀ + (d + 1) = m₀ + d + 1 := by omega
    rw [e]
    omega

/-- The discovery-tour index has arbitrarily late strict increases: for every `N` some positive rank `m` has
`N < tour (H4 m)` and `tour (H4 m) < tour (H4 (m + 1))`. Classical: if there were none from a late rank `m₀` on, the
index would stay at its value at `m₀`, against its unboundedness. -/
theorem tour_H4_strict_increase (N : Nat) :
    ∃ m : Nat, 0 < m ∧ N < tour (H4 m) ∧ tour (H4 m) < tour (H4 (m + 1)) := by
  obtain ⟨m₀, pos₀, late⟩ := tour_H4_unbounded N
  obtain ⟨m₁, pos₁, above⟩ := tour_H4_unbounded (tour (H4 m₀))
  apply Classical.byContradiction
  intro hno
  have flat : ∀ k : Nat, m₀ ≤ k → ¬ tour (H4 k) < tour (H4 (k + 1)) := by
    intro k hk inc
    exact hno ⟨k, by omega, Nat.lt_of_lt_of_le late (tour_H4_mono m₀ k pos₀ hk), inc⟩
  rcases Nat.lt_or_ge m₀ m₁ with lt | ge
  · have stays := tour_H4_flat_of_no_increase m₀ flat (m₁ - m₀)
    have e : m₀ + (m₁ - m₀) = m₁ := by omega
    rw [e] at stays
    omega
  · have back := tour_H4_mono m₁ m₀ pos₁ ge
    omega

/-- Arbitrarily late nonempty plateaus: for every `N` some positive rank `m` has `N < firstReturn m` and
`firstReturn m < lastReturn m`. A strict increase of the discovery-tour index at `m` gives
`firstReturn m = tour (H4 m) + 1 ≤ tour (H4 (m + 1)) = lastReturn m`, a nonempty and hence proper plateau. -/
theorem late_nonempty_plateau (N : Nat) :
    ∃ m : Nat, 0 < m ∧ N < firstReturn m ∧ firstReturn m < lastReturn m := by
  obtain ⟨m, pos, late, inc⟩ := tour_H4_strict_increase N
  have nonempty : firstReturn m ≤ lastReturn m := by
    show tour (H4 m) + 1 ≤ tour (H4 (m + 1))
    omega
  refine ⟨m, pos, ?_, nonempty_proper m pos nonempty⟩
  show N < tour (H4 m) + 1
  omega

/-- **Infinitely many isolated odd returns**, in the commission's explicit unbounded form: for every `N` there is an
odd return index `k > N` such that every odd `l` with the data of `k` is `k`. The index is the last odd return
`lastReturn m - 1` of a late nonempty plateau. This does not say that every odd return is isolated. -/
theorem infinitely_many_isolated_odd_returns (N : Nat) :
    ∃ k : Nat, N < k ∧ k % 2 = 1 ∧ ∀ l : Nat, l % 2 = 1 → BlankReturnDataEq k l → l = k := by
  obtain ⟨m, pos, late, proper⟩ := late_nonempty_plateau N
  have ne : firstReturn m ≤ lastReturn m := Nat.le_of_lt proper
  obtain ⟨lo, _, odd, _⟩ := last_odd_return_mem m pos ne
  exact ⟨lastReturn m - 1, by omega, odd, last_odd_return_isolated m pos ne⟩

#print axioms H4_lower
#print axioms H4_unbounded
#print axioms tour_H4_mono
#print axioms tour_H4_unbounded
#print axioms tour_H4_flat_of_no_increase
#print axioms tour_H4_strict_increase
#print axioms late_nonempty_plateau
#print axioms infinitely_many_isolated_odd_returns

end TurmiteLean.Highways.PlateauSeparation
