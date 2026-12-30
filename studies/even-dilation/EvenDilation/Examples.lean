import EvenDilation.EvenRuns

/-! # Named words, and the counterexample for shifted words -/

namespace TurmiteLean.EvenDilation
open TurmiteLean.Highways

def LLLLRRRR : Word := ⟨[.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩

/-- The repository's `LLRR` is `LR` with letters doubled, and `LLLLRRRR` is `LLRR` with letters doubled. -/
theorem llrr_eq : dilate ⟨[.left,.right], by decide⟩ 2 (by decide) = llrr := rfl
theorem LLLLRRRR_eq : dilate llrr 2 (by decide) = LLLLRRRR := rfl

/-- Cyclic letters repeat, so runs only need to be checked in one period. -/
theorem evenRuns_of_paired (u : Word) (h2 : 2 ∣ u.turns.length) (e : Nat)
    (pairs : ∀ a, a < u.turns.length → a % 2 = e % 2 → cyclic u a = cyclic u (a+1)) : EvenRuns u := by
  have periodic : ∀ a, cyclic u (a % u.turns.length) = cyclic u a ∧
      cyclic u (a % u.turns.length + 1) = cyclic u (a+1) := by
    intro a
    simp only [cyclic, Nat.mod_mod, Nat.mod_add_mod, and_self]
  have all : ∀ a, a % 2 = e % 2 → cyclic u a = cyclic u (a+1) := by
    intro a ha
    rw [← (periodic a).1, ← (periodic a).2]
    exact pairs _ (Nat.mod_lt _ (length_pos u)) (by rw [Nat.mod_mod_of_dvd _ h2]; exact ha)
  refine ⟨h2, fun i j _ hi hj _ => ?_⟩
  have a : i % 2 ≠ e % 2 := fun c => hi (all i c)
  have b : j % 2 ≠ e % 2 := fun c => hj (all j c)
  omega

theorem llrr_evenRuns : EvenRuns llrr := evenRuns_of_paired _ (by decide) 0 (by decide)

/-- `LRRL`: even cyclic runs that do not start at the first letter. -/
theorem lrrl_evenRuns : EvenRuns ⟨[.left,.right,.right,.left], by decide⟩ :=
  evenRuns_of_paired _ (by decide) 1 (by decide)

/-- A word with an odd run is excluded: `LRR` with letters `L`, `RR`. -/
theorem lrr_not_evenRuns : ¬ EvenRuns ⟨[.left,.right,.right], by decide⟩ :=
  fun h => absurd h.1 (by decide)

/-- `LLLRRR` has even length and odd runs. -/
theorem lllrrr_not_evenRuns : ¬ EvenRuns ⟨[.left,.left,.left,.right,.right,.right], by decide⟩ := by
  intro h
  have := h.2 2 5 (by decide) (by decide) (by decide) (fun m h1 h2 => by
    rcases (show m = 3 ∨ m = 4 by omega) with rfl | rfl <;> decide)
  omega

/-- The three rules named in the slow-ants note, as repeated words. -/
theorem R8L4_eq : dilate ⟨[.right,.right,.left], by decide⟩ 4 (by decide) =
    ⟨[.right,.right,.right,.right,.right,.right,.right,.right,.left,.left,.left,.left], by decide⟩ := rfl
theorem R4L4_eq : dilate ⟨[.right,.left], by decide⟩ 4 (by decide) =
    ⟨[.right,.right,.right,.right,.left,.left,.left,.left], by decide⟩ := rfl
theorem R6L6_eq : dilate ⟨[.right,.left], by decide⟩ 6 (by decide) =
    ⟨[.right,.right,.right,.right,.right,.right,.left,.left,.left,.left,.left,.left], by decide⟩ := rfl

def RRLLLLRR : Word := ⟨[.right,.right,.left,.left,.left,.left,.right,.right], by decide⟩

/-- If the letter changes only after indices congruent to `c` modulo `g`, every cyclic run is a multiple of `g`. -/
theorem runsDivisible_of_changes (u : Word) (g c : Nat) (hg : g ∣ u.turns.length)
    (same : ∀ b, b < u.turns.length → b % g ≠ c → cyclic u b = cyclic u (b+1)) : RunsDivisible g u := by
  have all : ∀ a, a % g ≠ c → cyclic u a = cyclic u (a+1) := by
    intro a ha
    have s := same (a % u.turns.length) (Nat.mod_lt _ (length_pos u)) (by rwa [Nat.mod_mod_of_dvd _ hg])
    simpa only [cyclic, Nat.mod_mod, Nat.mod_add_mod] using s
  refine ⟨hg, fun i j lt hi hj _ => ?_⟩
  have a : i % g = c := Classical.byContradiction fun h => hi (all i h)
  have b : j % g = c := Classical.byContradiction fun h => hj (all j h)
  exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (b.trans a.symm))

theorem RRLLLLRR_runs : RunsDivisible 4 RRLLLLRR := runsDivisible_of_changes _ 4 1 (by decide) (by decide)

/-- `count_mod_runs` applies to `LLLLRRRR` with `g = 4`. -/
theorem LLLLRRRR_count (t : Nat) (ht : pose (orbit LLLLRRRR t) = home) (p : Position) (hp : Proper p) :
    crossings (orbit LLLLRRRR) (next (shown LLLLRRRR (orbit LLLLRRRR t)) p) t % 4 =
      crossings (orbit LLLLRRRR) p t % 4 :=
  count_mod_runs (by decide) (by decide) (runsDivisible_of_changes _ 4 3 (by decide) (by decide))
    (Or.inl (by decide)) t ht p hp

/-- All cyclic runs of `RRLLLLRR` are multiples of 4, and the walker is at `e₀` at move 8. The next side after
`e₀` on the contour then shown has been crossed 0 times and `e₀` twice, so the counts are not constant modulo 4. -/
theorem shifted_count_fails :
    pose (orbit RRLLLLRR 8) = home ∧
    crossings (orbit RRLLLLRR) home 8 = 2 ∧
    crossings (orbit RRLLLLRR) (next (shown RRLLLLRR (orbit RRLLLLRR 8)) home) 8 = 0 := by
  decide

end TurmiteLean.EvenDilation
