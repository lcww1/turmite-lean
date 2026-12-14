import TurmiteLean.Parity.OlderFrequency
import TurmiteLean.Parity.CornerVisits

/-! A quantitative corner bound on any physical interval. One neighbour
is on the entry axis and the other on the exit axis. Charge a visit
against the preceding or following clock, reserving the two endpoints. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access

open Excursion

private def credit (i o : Side) (s : Symbol) : Nat :=
  if turn .left i = o then
    match s.val with
    | 0 => 0
    | 2 => 2
    | _ => 1
  else
    match s.val with
    | 0 => 2
    | 2 => 0
    | _ => 1

private theorem credit_le (i o : Side) (s : Symbol) : credit i o s ≤ 2 := by
  unfold credit
  split <;> split <;> decide

private theorem local_step : ∀ (b : Bool) (i o h : Side) (s : Symbol),
    entryB b i = true → entryB b o = false → entryB b h.opposite = true →
    1 + credit i o (s+1) ≤ credit i o s +
      2 * ((if h.opposite = i then 1 else 0) + (if turn (rotorOf s) h = o then 1 else 0)) := by
  intro b i o h
  cases b <;> cases i <;> cases o <;> cases h <;> decide

private def here (σ : SymbolField) (a : Nat) (c : Cell) : Nat :=
  if (W σ a).cell = c then 1 else 0

private theorem step (σ : SymbolField) (u : Nat) (c : Cell) (i o : Side)
    (hi : entryB (oddColour c) i = true) (ho : entryB (oddColour c) o = false) :
    here σ (u+1) c + credit i o ((W σ (u+2)).symbols c) ≤
    credit i o ((W σ (u+1)).symbols c) +
      2*(here σ u (neighbour c i) + here σ (u+2) (neighbour c o)) := by
  have update : (W σ (u+2)).symbols c = if c = (W σ (u+1)).cell then
      (W σ (u+1)).symbols c + 1 else (W σ (u+1)).symbols c := by
    change (if c = (W σ (u+1)).cell then _ else _) = _
    split <;> rfl
  rw [update]
  by_cases eq : (W σ (u+1)).cell = c
  · rw [ite_eq_left eq.symm,show here σ (u+1) c = 1 by simp [here,eq]]
    have arr : entryB (oddColour c) (W σ (u+1)).heading.opposite = true := by
      rw [← eq]
      exact arrival_W σ _
    apply Nat.le_trans (local_step _ _ _ _ ((W σ (u+1)).symbols c) hi ho arr)
    have prev := W_pred_cell σ u
    have next : (W σ (u+2)).cell = neighbour (W σ (u+1)).cell
        (turn (rotorOf ((W σ (u+1)).symbols (W σ (u+1)).cell)) (W σ (u+1)).heading) := rfl
    rw [eq] at prev next
    unfold here
    split <;> split <;> split <;> split <;> grind
  · rw [ite_eq_right (Ne.symm eq),show here σ (u+1) c = 0 by simp [here,eq]]
    omega

private theorem one (σ : SymbolField) (a : Nat) (c : Cell) :
    departureCount σ a 1 c = here σ a c := by
  by_cases h : (W σ a).cell = c
  · rw [departureCount_succ_of_eq σ a 0 c h]
    simp [here,h,departureCount_zero]
  · rw [departureCount_succ_of_ne σ a 0 c h]
    simp [here,h,departureCount_zero]

private theorem interior (σ : SymbolField) (a n : Nat) (c : Cell) (i o : Side)
    (hi : entryB (oddColour c) i = true) (ho : entryB (oddColour c) o = false) :
    departureCount σ (a+1) n c + credit i o ((W σ (a+n+1)).symbols c) ≤
    credit i o ((W σ (a+1)).symbols c) +
      2*(departureCount σ a n (neighbour c i) + departureCount σ (a+2) n (neighbour c o)) := by
  induction n with
  | zero => simp [departureCount_zero]
  | succ n ih =>
    rw [departureCount_add σ (a+1) n 1,departureCount_add σ a n 1,
      departureCount_add σ (a+2) n 1,one,one,one,show a+1+n = a+n+1 by omega,
      show a+2+n = a+n+2 by omega,show a+(n+1)+1 = a+n+2 by omega]
    have := step σ (a+n) c i o hi ho
    omega

private theorem ordered (σ : SymbolField) (a n : Nat) (c : Cell) (i o : Side)
    (hi : entryB (oddColour c) i = true) (ho : entryB (oddColour c) o = false) :
    departureCount σ a n c ≤
      2*(departureCount σ a n (neighbour c i) + departureCount σ a n (neighbour c o)) + 6 := by
  match n with
  | 0 => simp [departureCount_zero]
  | 1 => rw [one]; unfold here; split <;> omega
  | n+2 =>
    have b := interior σ a n c i o hi ho
    have lim := credit_le i o ((W σ (a+1)).symbols c)
    have l := departureCount_add σ a n 2 (neighbour c i)
    have r := departureCount_add σ a 2 n (neighbour c o)
    rw [Nat.add_comm 2 n] at r
    have eq := departureCount_add σ a 1 (n+1) c
    rw [Nat.add_comm 1 (n+1),show n+1+1 = n+2 by omega,departureCount_add σ (a+1) n 1 c,one,one] at eq
    have small (t : Nat) : here σ t c ≤ 1 := by unfold here; split <;> decide
    have := small a
    have := small (a+1+n)
    omega

/-- In any two adjacent directions, at least half the visits, up to
three units of loss, must pass through the two neighbouring cells. -/
theorem traffic (σ : SymbolField) (a n : Nat) (c : Cell) (s t : Side)
    (ne : s ≠ t) (adj : s ≠ t.opposite) :
    departureCount σ a n c ≤
      2*(departureCount σ a n (neighbour c s) + departureCount σ a n (neighbour c t)) + 6 := by
  have axes : ∀ (b : Bool) (s t : Side), s ≠ t → s ≠ t.opposite →
      (entryB b s = true ∧ entryB b t = false) ∨ (entryB b t = true ∧ entryB b s = false) := by
    intro b s t
    cases b <;> cases s <;> cases t <;> decide
  rcases axes (oddColour c) s t ne adj with h|h
  · exact ordered σ a n c s t h.1 h.2
  · rw [Nat.add_comm (departureCount σ a n (neighbour c s))]
    exact ordered σ a n c t s h.1 h.2

theorem trace_count (σ : SymbolField) (a n : Nat) (c : Cell) :
    (exits c (trace σ a n)).length = departureCount σ a n c := by
  induction n generalizing a with
  | zero => simp [trace,exits,departureCount_zero]
  | succ n ih =>
    have add := departureCount_add σ a 1 n c
    rw [Nat.add_comm 1 n,one] at add
    rw [add,← ih]
    by_cases h : (W σ a).cell = c <;> simp [trace,exits,here,h,Nat.add_comm]

theorem positive_touched (σ : SymbolField) (a n : Nat) (c : Cell)
    (pos : 0 < departureCount σ a n c) : c ∈ touched (trace σ a n) := by
  rw [← trace_count] at pos
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨⟨x,y⟩,mem,eq⟩ := List.mem_filterMap.mp hd
  by_cases h : x = c
  · subst x
    exact touched_mem _ (c,y) mem
  · simp [h] at eq

theorem light (σ : SymbolField) (a n : Nat) (c : Cell)
    (pos : 0 < departureCount σ a n c) (lim : departureCount σ a n c ≤ 32) :
    c ∈ pool 32 (trace σ a n) :=
  List.mem_filter.mpr ⟨positive_touched _ _ _ _ pos,by simpa [trace_count] using lim⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access
