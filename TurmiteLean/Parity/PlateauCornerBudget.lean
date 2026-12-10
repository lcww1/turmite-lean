import TurmiteLean.Parity.CornerAvoidance

/-! A computable potential on a finite list of corners of the blank LLRR
visited set. On an interval of returns with unchanged visited set, each
departure at a listed corner consumes exactly one unit. -/

namespace TurmiteLean.Parity.PlateauCornerBudget

private noncomputable abbrev T (i : Nat) := returnTime blank blank_blockAligned.finiteRotorSupport i

/-- Computed from the opening/closing symbols and the chosen corner coordinates.
A symbol-1 corner has one further possible departure before the footprint changes. -/
def budget (field : SymbolField) (corners : List Cell) : Nat :=
  (corners.map (fun c => 2 - (field c).val)).sum

/-- Physical departures in the half-open time interval, counted at listed cells.
Use a duplicate-free list to count each actual move with weight one. -/
noncomputable def contacts (i j : Nat) (corners : List Cell) : Nat :=
  (corners.map (departureCount blank (T i) (T j - T i))).sum

private theorem symbol_is_count (i : Nat) (c : Cell)
    (corner : IsCornerCell (visitedIter i blank emptyVisited) c) :
    (lapIter i blank c).val = departureCount blank 0 (T i) c := by
  have h := blank_corner_departureCount i c corner
  rw [blank_return_symbol_eq_increment]
  exact Nat.mod_eq_of_lt (by omega)

/-- Exact balance across any two distinct returns with the same visited set.
No equality of endpoint rotors, history labels or stored records is required. -/
theorem balance {i j : Nat} (lt : i < j)
    (fixed : visitedIter i blank emptyVisited = visitedIter j blank emptyVisited)
    (corners : List Cell) (valid : ∀ c ∈ corners, IsCornerCell (visitedIter i blank emptyVisited) c) :
    budget (lapIter j blank) corners + contacts i j corners = budget (lapIter i blank) corners := by
  induction corners with
  | nil => rfl
  | cons c cs ih =>
    have first := valid c List.mem_cons_self
    have last : IsCornerCell (visitedIter j blank emptyVisited) c := fixed ▸ first
    have initial := symbol_is_count i c first
    have final := symbol_is_count j c last
    have bounds := blank_corner_departureCount j c last
    have delta := blank_return_count_decomposition i j lt c
    have tail := ih (fun x hx => valid x (List.mem_cons_of_mem c hx))
    simp only [budget, contacts, List.map_cons, List.sum_cons] at tail ⊢
    change departureCount blank 0 (T j) c = departureCount blank 0 (T i) c +
      departureCount blank (T i) (T j - T i) c at delta
    change departureCount blank 0 (T j) c = 1 ∨ departureCount blank 0 (T j) c = 2 at bounds
    omega

/-- The budget decreases exactly on the intervals that touch a listed corner. -/
theorem decreases_iff_contact {i j : Nat} (lt : i < j)
    (fixed : visitedIter i blank emptyVisited = visitedIter j blank emptyVisited)
    (corners : List Cell) (valid : ∀ c ∈ corners, IsCornerCell (visitedIter i blank emptyVisited) c) :
    budget (lapIter j blank) corners < budget (lapIter i blank) corners ↔
      0 < contacts i j corners := by
  have := balance lt fixed corners valid
  omega

/-- At most one further departure per opening corner on the whole interval.
For a list of distinct corners the left side counts actual moves without repetition. -/
theorem contacts_le_length {i j : Nat} (lt : i < j)
    (fixed : visitedIter i blank emptyVisited = visitedIter j blank emptyVisited)
    (corners : List Cell) (valid : ∀ c ∈ corners, IsCornerCell (visitedIter i blank emptyVisited) c) :
    contacts i j corners ≤ corners.length := by
  have bound : budget (lapIter i blank) corners ≤ corners.length := by
    induction corners with
    | nil => exact Nat.le_refl 0
    | cons c cs ih =>
      have tail := ih (fun x hx => valid x (List.mem_cons_of_mem c hx))
      have hc := valid c List.mem_cons_self
      have count := blank_corner_departureCount i c hc
      have sym := symbol_is_count i c hc
      change departureCount blank 0 (T i) c = 1 ∨ departureCount blank 0 (T i) c = 2 at count
      simp only [budget, List.map_cons, List.sum_cons, List.length_cons] at tail ⊢
      omega
  have := balance lt fixed corners valid
  omega

end TurmiteLean.Parity.PlateauCornerBudget
