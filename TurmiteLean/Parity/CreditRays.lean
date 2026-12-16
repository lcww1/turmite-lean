import TurmiteLean.Parity.SupplierOverlap
import TurmiteLean.Parity.LapTrace
import TurmiteLean.Parity.HeavyRoutes

/-! Reconstruct double visits from the change of the low bit at a
return. The ray omits the centre cell, even when it is single. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit

open Classical

/-- Membership of one side in the frozen origin curve. -/
noncomputable def port (σ : SymbolField) (x : Cell) (d : Side) : Bool :=
  decide (OnGamma σ ⟨x,d⟩)

theorem across (σ : SymbolField) (x : Cell) (d : Side) :
    port σ (neighbour x d) d.opposite = port σ x d := by
  apply Bool.eq_iff_iff.mpr
  simp only [port,decide_eq_true_eq]
  exact onGamma_cross σ ⟨x,d⟩

theorem opposite_sum (σ : SymbolField) (x : Cell) (d : Side) :
    visitCount σ x = (port σ x d).toNat + (port σ x d.opposite).toNat := by
  have val (s : Side) :
      (port σ x s).toNat =
      gammaIndicator σ ⟨x,arcEntry (oddColour x) (tiling σ x) s⟩ := by
    simp only [port,gammaIndicator,onGamma_arcEntry]
    split <;> simp_all
  have ne : d.opposite ≠ d := by cases d <;> decide
  have apart : d.opposite ≠ (tiling σ x).mate d := by
    cases d <;> cases tiling σ x <;> decide
  rw [val,val,visitCount]
  rcases arcEntry_pair (oddColour x) (tiling σ x) d d.opposite ne apart with h|h <;>
    rw [h.1,h.2] <;> first | rfl | exact Nat.add_comm _ _

noncomputable def changed (σ : SymbolField) (x : Cell) : Bool :=
  parity (σ x) != parity (lapSymbols σ x)

/-- The change mask is exactly the set of single visits. -/
theorem changed_iff (σ : SymbolField) (x : Cell) :
    changed σ x = true ↔ visitCount σ x = 1 := by
  have localBit : ∀ (s : Symbol) (j : Nat), j ≤ 2 →
      ((parity s != parity (s + increment j)) = true ↔ j = 1) := by
    intro s j h
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> revert s <;> decide
  exact localBit _ _ (visitCount_le_two σ x)

theorem toggle (σ : SymbolField) (x : Cell) (d : Side) :
    changed σ x = (port σ x d != port σ x d.opposite) := by
  apply Bool.eq_iff_iff.mpr
  rw [changed_iff,opposite_sum σ x d]
  cases port σ x d <;> cases port σ x d.opposite <;> decide

def move (x : Cell) (d : Side) : Nat → Cell
  | 0 => x
  | m+1 => move (neighbour x d) d m

/-- Odd parity of changes at distances 1 through m along d. -/
def ray (mask : Cell → Bool) (x : Cell) (d : Side) : Nat → Bool
  | 0 => false
  | m+1 => mask (neighbour x d) != ray mask (neighbour x d) d m

/-- With an arbitrary cut, only the far edge correction survives. -/
theorem telescope (σ : SymbolField) (x : Cell) (d : Side) (m : Nat) :
    ray (changed σ) x d m = (port σ x d != port σ (move x d m) d) := by
  induction m generalizing x with
  | zero => simp [ray,move]
  | succ m ih =>
    rw [ray,move,ih,toggle σ _ d,across]
    cases port σ x d <;> cases port σ (neighbour x d) d <;>
      cases port σ (move (neighbour x d) d m) d <;> decide

/-- Beyond the finite lap, the two open half-lines determine the
multiplicity at the omitted cell from single visits alone. -/
theorem recover (σ : SymbolField) (x : Cell) (d : Side) (l r : Nat)
    (a : port σ (move x d l) d = false)
    (b : port σ (move x d.opposite r) d.opposite = false) :
    visitCount σ x =
      (ray (changed σ) x d l).toNat + (ray (changed σ) x d.opposite r).toNat := by
  rw [telescope,telescope,a,b]
  simpa using opposite_sum σ x d


theorem distance (x : Cell) (d : Side) (m : Nat) :
    along (move x d m) d = along x d + m := by
  induction m generalizing x with
  | zero => simp [move]
  | succ m ih =>
    rw [move,ih]
    cases d <;> simp [neighbour,along] <;> omega

private theorem upper (d : Side) (l : List Cell) :
    ∃ b : Int, ∀ z ∈ l, along z d < b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨max b (along x d + 1),fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|member
    · omega
    · have := hb z member
      omega

theorem far {σ : SymbolField} (lap : Lap σ) (x : Cell) (d : Side) :
    ∃ N, ∀ m ≥ N, port σ (move x d m) d = false := by
  let path := (List.range lap.length).map fun k => (itinerary σ k).cell
  obtain ⟨b,bound⟩ := upper d path
  refine ⟨(b - along x d).toNat,fun m hm => ?_⟩
  have out : move x d m ∉ path := by
    intro h
    have := bound _ h
    rw [distance] at this
    omega
  have zero : visitCount σ (move x d m) = 0 := by
    rw [visitCount_eq_count_itinerary_cells σ lap]
    exact List.count_eq_zero_of_not_mem out
  rw [opposite_sum σ _ d] at zero
  cases h : port σ (move x d m) d <;> simp_all

def OddRay (mask : Cell → Bool) (x : Cell) (d : Side) :=
  ∃ N, ∀ m ≥ N, ray mask x d m = true

def Bracket (mask : Cell → Bool) (x : Cell) (d : Side) :=
  OddRay mask x d ∧ OddRay mask x d.opposite

theorem oddRay_iff {σ : SymbolField} (lap : Lap σ) (x : Cell) (d : Side) :
    OddRay (changed σ) x d ↔ port σ x d = true := by
  obtain ⟨N,h⟩ := far lap x d
  constructor
  · rintro ⟨M,a⟩
    have := a (max N M) (Nat.le_max_right _ _)
    simpa [telescope,h _ (Nat.le_max_left N M)] using this
  · exact fun yes => ⟨N,fun m hm => by simp [telescope,h m hm,yes]⟩

/-- Either axis alone gives a necessary and sufficient test. The
input consists of the single sites, with no double sites marked. -/
theorem bracket_iff {σ : SymbolField} (lap : Lap σ) (x : Cell) (d : Side) :
    Bracket (changed σ) x d ↔ visitCount σ x = 2 := by
  rw [Bracket,oddRay_iff lap,oddRay_iff lap,opposite_sum σ x d]
  cases port σ x d <;> cases port σ x d.opposite <;> decide

theorem same_counts {σ τ : SymbolField} (l : Lap σ) (r : Lap τ)
    (eq : changed σ = changed τ) : visitCount σ = visitCount τ := by
  funext x
  have one := changed_iff σ x
  have two := bracket_iff l x .north
  rw [eq,changed_iff] at one
  rw [eq,bracket_iff r] at two
  have := visitCount_le_two σ x
  have := visitCount_le_two τ x
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit
