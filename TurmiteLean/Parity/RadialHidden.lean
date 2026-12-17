import TurmiteLean.Parity.RadialSweep

/-! A site can hide from the endpoint sweep only after at least
two full LLRR cycles. In particular the sweep covers all sites with
one through seven departures, regardless of the length of the gap. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial

variable {σ : SymbolField} {a n : Nat} {x : Cell}

private theorem avoid {d : Side} (zero : ports σ a x d n = 0) {j : Nat} (lt : j < n)
    (loc : (W σ (a+j)).cell = x) :
    (W σ (a+j)).heading.opposite ≠ d ∧ exitSide (W σ (a+j)) ≠ d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ports] at zero
    by_cases eq : j = n
    · subst j
      simp [pin,outPin,loc] at zero
      exact ⟨zero.1.2,zero.2⟩
    · exact ih (by omega) (by omega)

/-- Empty adjacent ports determine the rotor read on every visit.
This counts the first input as part of its turn. -/
theorem empty_corner {d e : Side} (ne : d ≠ e) (opp : d ≠ e.opposite)
    (u : ports σ a x d n = 0) (v : ports σ a x e n = 0) :
    departureCount σ a n x ≤ 2 := by
  apply Nat.le_of_not_lt
  intro many
  have read (j : Nat) (lt : j < n) (loc : (W σ (a+j)).cell = x)
      (k : Nat) (count : departureCount σ a j x = k) :
      let w := W σ (a+j)
      let r := rotorOf ((W σ a).symbols x + increment k)
      entryB (oddColour x) w.heading.opposite = true ∧
      w.heading.opposite ≠ d ∧ w.heading.opposite ≠ e ∧ turn r w.heading ≠ d ∧ turn r w.heading ≠ e := by
    have eq : (W σ (a+j)).symbols x = (W σ a).symbols x + increment (departureCount σ a j x) :=
      W_symbols_interval σ a j x
    rw [count] at eq
    have l := avoid u lt loc
    have m := avoid v lt loc
    unfold exitSide at l m
    rw [loc,eq] at l m
    exact ⟨loc ▸ arrival_W σ (a+j),l.1,m.1,l.2,m.2⟩
  obtain ⟨i,hi,xi,ci⟩ := exists_departure_with_count σ a x n 0 (by omega)
  have r := read i hi xi 0 ci
  have same (k : Nat) (h : k < departureCount σ a n x) :
      rotorOf ((W σ a).symbols x + increment k) = rotorOf ((W σ a).symbols x + increment 0) := by
    obtain ⟨j,hj,xj,cj⟩ := exists_departure_with_count σ a x n k h
    have s := read j hj xj k cj
    exact (corner_forced_unique d e _ _ _ _ _ ne opp s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
      r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2).2
  exact no_three_same_rotor ((W σ a).symbols x) _
    ⟨rfl,same 1 (by omega),same 2 many⟩

theorem hidden (final : x ≠ (W σ (a+n)).cell)
    (off : ¬ Visible (snap σ a) (snap σ (a+n)) x) :
    departureCount σ a n x % 4 = 0 ∧
      (departureCount σ a n x = 0 ∨ 8 ≤ departureCount σ a n x) := by
  have mult (d : Side) : edge σ a n x d % 4 = 0 :=
    Classical.byContradiction fun h => off ⟨final,d,(live_iff σ a n x d).mpr h⟩
  have unchanged : (W σ a).symbols x = (W σ (a+n)).symbols x :=
    Classical.byContradiction fun h => off (changed_visible final h)
  have div : departureCount σ a n x % 4 = 0 := by
    have eq := change_mod σ a n x
    simp [change,snap,unchanged] at eq
    omega
  refine ⟨div,?_⟩
  have endpin (d : Side) : pin (W σ (a+n)) x d = 0 := by simp [pin,Ne.symm final]
  have clean (d : Side) : ports σ a x d n % 4 = 0 := by
    have eq := degree σ a n x d
    have p := shift σ a n x d
    have := mult d
    have := mult d.opposite
    have lo : ends (W σ a) x d ≤ 2 := by unfold ends pin; split <;> split <;> decide
    have bound : pin (W σ a) x d ≤ ends (W σ a) x d := Nat.le_add_right _ _
    rw [show ends (W σ (a+n)) x d = 0 by simp [ends,endpin]] at eq
    rw [endpin] at p
    omega
  by_cases four : departureCount σ a n x = 4
  · have side (d : Side) : ports σ a x d n = 0 ∨ ports σ a x d.opposite n = 0 := by
      have := total σ a n x d
      have := clean d
      have := clean d.opposite
      omega
    rcases side .east with u|u <;> rcases side .north with v|v <;>
      have := empty_corner (by decide) (by decide) u v <;> omega
  · omega

theorem light_visible (final : x ≠ (W σ (a+n)).cell)
    (pos : 0 < departureCount σ a n x) (le : departureCount σ a n x ≤ 7) :
    Visible (snap σ a) (snap σ (a+n)) x := by
  apply Classical.byContradiction
  intro off
  have := hidden final off
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial
