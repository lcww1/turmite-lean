import TurmiteLean.Parity.RadialFlux
import TurmiteLean.Parity.HeavyRoutes

/-! A spatial certificate using just the positions and phases at two
clocks. The sweep does not inspect the path, counters or visited sets. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial

open Peak.ReturnBias.Record.Level.Survival.Older.Access

structure View where
  cell : Cell
  symbols : SymbolField

def snap (σ : SymbolField) (t : Nat) : View := ⟨(W σ t).cell,(W σ t).symbols⟩

def atInput (v : View) (x : Cell) (d : Side) : Int :=
  if v.cell = x ∧ entryB (oddColour x) d then 1 else 0

theorem input_eq (σ : SymbolField) (t : Nat) (x : Cell) (d : Side) :
    atInput (snap σ t) x d = (ends (W σ t) x d : Int) := by
  by_cases pos : (W σ t).cell = x
  · have hit : entryB (oddColour x) (W σ t).heading.opposite = true := pos ▸ arrival_W σ t
    simp only [atInput,snap,ends,pin,pos,true_and]
    cases c : oddColour x <;> cases h : (W σ t).heading <;> cases d <;>
      simp [c,h] at hit <;> first | contradiction | decide
  · simp [atInput,snap,ends,pin,pos]

def change (u v : View) (x : Cell) : Int :=
  (v.symbols x).val - ((u.symbols x).val : Int)

theorem change_mod (σ : SymbolField) (a n : Nat) (x : Cell) :
    change (snap σ a) (snap σ (a+n)) x % 4 = (departureCount σ a n x : Int) % 4 := by
  have h : (W σ (a+n)).symbols x = (W σ a).symbols x + increment (departureCount σ a n x) :=
    W_symbols_interval σ a n x
  simp only [change,snap,h,Fin.val_add,increment]
  omega

def degreeMod (u v : View) (x : Cell) (d : Side) : Int :=
  (change u v x + atInput v x d - atInput u x d) % 4

theorem local_mod (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) :
    degreeMod (snap σ a) (snap σ (a+n)) x d =
      ((edge σ a n x d : Int) + edge σ a n x d.opposite) % 4 := by
  rw [degreeMod,input_eq,input_eq]
  have := degree σ a n x d
  have := change_mod σ a n x
  omega

/-- Scan inwards from an edge m steps away in direction d.
An unused far edge has value zero. -/
def sweep (u v : View) (x : Cell) (d : Side) : Nat → Int
  | 0 => 0
  | m+1 => (degreeMod u v (neighbour x d) d - sweep u v (neighbour x d) d m) % 4

private theorem travel (σ : SymbolField) (a n : Nat) (d : Side) :
    along (W σ (a+n)).cell d ≤ along (W σ a).cell d + (n : Int) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have one (x : Cell) (e : Side) : along (neighbour x e) d ≤ along x d + 1 := by
      cases d <;> cases e <;> simp [along,neighbour] <;> omega
    have step : (W σ (a+(n+1))).cell = neighbour (W σ (a+n)).cell (exitSide (W σ (a+n))) := rfl
    rw [step]
    exact Int.le_trans (one _ _) (by omega)

private theorem beyond (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side)
    (far : along (W σ a).cell d + n < along x d) : edge σ a n x d = 0 := by
  have absent (k : Nat) (h : k ≤ n) : (W σ (a+k)).cell ≠ x := by
    have := travel σ a k d
    intro e
    rw [e] at this
    omega
  have zero : departureCount σ a n x = 0 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨k,hk,hit,_⟩ := exists_departure_with_count σ a x n 0 (by omega)
    exact absent k (by omega) hit
  have eq := degree σ a n x d
  simp only [ends,pin,absent n (by omega),false_and,ite_false,zero] at eq
  omega

/-- For all sufficiently distant cuts, the endpoint sweep gives the
actual physical edge traffic modulo four, even for open intervals. -/
theorem exact_sweep (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) (m : Nat)
    (far : along (W σ a).cell d + n < along x d + (m : Int)) :
    sweep (snap σ a) (snap σ (a+n)) x d m = (edge σ a n x d : Int) % 4 := by
  induction m generalizing x with
  | zero => rw [sweep,beyond σ a n x d (by omega)]; rfl
  | succ m ih =>
    have next : along (neighbour x d) d = along x d + 1 := by
      cases d <;> simp [along,neighbour] <;> omega
    rw [sweep,local_mod,ih _ (by omega),← twin]
    omega

/-- Allow the finite cut to move out. This version takes no duration
argument. Only the two symbol fields and positions occur in the test. -/
def Live (u v : View) (x : Cell) (d : Side) :=
  ∃ k, ∀ m ≥ k, sweep u v x d m ≠ 0

theorem live_iff (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) :
    Live (snap σ a) (snap σ (a+n)) x d ↔ edge σ a n x d % 4 ≠ 0 := by
  let k := (along (W σ a).cell d + n + 1 - along x d).toNat
  have bound (m : Nat) (h : k ≤ m) :
      sweep (snap σ a) (snap σ (a+n)) x d m = (edge σ a n x d : Int) % 4 := by
    apply exact_sweep
    unfold k at h
    omega
  constructor
  · rintro ⟨j,h⟩
    have hit := h (max k j) (Nat.le_max_right _ _)
    rw [bound _ (Nat.le_max_left _ _)] at hit
    omega
  · exact fun h => ⟨k,fun m le => by rw [bound m le]; omega⟩

/-- The last arrival can be a fresh cell, hence is excluded even if
its incoming edge is detected. -/
def Visible (u v : View) (x : Cell) := x ≠ v.cell ∧ ∃ d, Live u v x d

theorem visible_touched {σ : SymbolField} {a n : Nat} {x : Cell}
    (h : Visible (snap σ a) (snap σ (a+n)) x) : x ∈ touched (trace σ a n) := by
  obtain ⟨ne,d,hit⟩ := h
  rw [live_iff] at hit
  have eq := degree σ a n x d
  change x ≠ (W σ (a+n)).cell at ne
  have e : ends (W σ (a+n)) x d = 0 := by simp [ends,pin,Ne.symm ne]
  exact positive_touched _ _ _ _ (by omega)

theorem changed_visible {σ : SymbolField} {a n : Nat} {x : Cell}
    (ne : x ≠ (W σ (a+n)).cell)
    (h : (W σ a).symbols x ≠ (W σ (a+n)).symbols x) :
    Visible (snap σ a) (snap σ (a+n)) x := by
  refine ⟨ne,?_⟩
  apply Classical.byContradiction
  intro hidden
  have mult (d : Side) : edge σ a n x d % 4 = 0 :=
    Classical.byContradiction fun e => hidden ⟨d,(live_iff σ a n x d).mpr e⟩
  have zero : departureCount σ a n x % 4 = 0 := by
    have axis (d : Side) (ha : ends (W σ a) x d = 0) : departureCount σ a n x % 4 = 0 := by
      have eq := degree σ a n x d
      have final : ends (W σ (a+n)) x d = 0 := by simp [ends,pin,Ne.symm ne]
      have := mult d
      have := mult d.opposite
      omega
    cases hh : (W σ a).heading
    · exact axis .east (by simp [ends,pin,hh,Side.opposite])
    · exact axis .north (by simp [ends,pin,hh,Side.opposite])
    · exact axis .east (by simp [ends,pin,hh,Side.opposite])
    · exact axis .north (by simp [ends,pin,hh,Side.opposite])
  have eq : (W σ (a+n)).symbols x = (W σ a).symbols x + increment (departureCount σ a n x) :=
    W_symbols_interval σ a n x
  have same : increment (departureCount σ a n x) = 0 := Fin.ext zero
  rw [same] at eq
  exact h (by simpa using eq.symm)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial
