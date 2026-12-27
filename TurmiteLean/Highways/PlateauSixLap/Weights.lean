import TurmiteLean.Highways.PlateauSixLap.MirrorCrossings
import TurmiteLean.Highways.PlateauFirstContact.Bounds
import TurmiteLean.Parity.ChangeLabelBalance

/-!
# Six-lap weights (R1–R3 of the S6 argument)

For a stage `u` of the blank history and the six laps `u, …, u + 5`, the weight of a half-edge is the sum of its Γ
indicators and the visit total of a cell is the sum of its visit counts. Symbolic in `u` throughout.
-/

namespace TurmiteLean.Highways.PlateauSixLap
open TurmiteLean.Parity PlateauFirstContact PlateauSeparation

/-- The Γ indicator of `p` at the lap `u + k` of the blank history. -/
noncomputable def ind (u k : Nat) (p : LatticeHalfEdge) : Nat :=
  gammaIndicator (lapIter (u + k) Parity.blank) p

/-- The six-lap weight of a half-edge. -/
noncomputable def weight (u : Nat) (p : LatticeHalfEdge) : Nat :=
  ind u 0 p + ind u 1 p + ind u 2 p + ind u 3 p + ind u 4 p + ind u 5 p

/-- The visit count of `x` at the lap `u + k`. -/
noncomputable def vis (u k : Nat) (x : Cell) : Nat := visitCount (lapIter (u + k) Parity.blank) x

/-- The six-lap visit total of a cell. -/
noncomputable def visits (u : Nat) (x : Cell) : Nat :=
  vis u 0 x + vis u 1 x + vis u 2 x + vis u 3 x + vis u 4 x + vis u 5 x

theorem ind_le_one (u k : Nat) (p : LatticeHalfEdge) : ind u k p ≤ 1 := gammaIndicator_le_one _ _

theorem ind_cross (u k : Nat) (p : LatticeHalfEdge) : ind u k (cross p) = ind u k p := by
  unfold ind gammaIndicator
  by_cases h : OnGamma (lapIter (u + k) Parity.blank) p
  · have h' : OnGamma (lapIter (u + k) Parity.blank) (cross p) := (onGamma_cross _ p).mpr h
    simp [h, h']
  · have h' : ¬ OnGamma (lapIter (u + k) Parity.blank) (cross p) := fun g => h ((onGamma_cross _ p).mp g)
    simp [h, h']

theorem weight_cross (u : Nat) (p : LatticeHalfEdge) : weight u (cross p) = weight u p := by
  unfold weight; simp only [ind_cross]

theorem weight_le_six (u : Nat) (p : LatticeHalfEdge) : weight u p ≤ 6 := by
  unfold weight
  have := ind_le_one u 0 p; have := ind_le_one u 1 p; have := ind_le_one u 2 p
  have := ind_le_one u 3 p; have := ind_le_one u 4 p; have := ind_le_one u 5 p
  omega

theorem ind_ns (u k : Nat) (x : Cell) : ind u k ⟨x, .north⟩ + ind u k ⟨x, .south⟩ = vis u k x :=
  gammaIndicator_north_add_south _ x

theorem ind_ew (u k : Nat) (x : Cell) : ind u k ⟨x, .east⟩ + ind u k ⟨x, .west⟩ = vis u k x :=
  gammaIndicator_east_add_west _ x

/-- R1, north plus south. -/
theorem weight_ns (u : Nat) (x : Cell) : weight u ⟨x, .north⟩ + weight u ⟨x, .south⟩ = visits u x := by
  unfold weight visits
  have := ind_ns u 0 x; have := ind_ns u 1 x; have := ind_ns u 2 x
  have := ind_ns u 3 x; have := ind_ns u 4 x; have := ind_ns u 5 x
  omega

/-- R1, east plus west. -/
theorem weight_ew (u : Nat) (x : Cell) : weight u ⟨x, .east⟩ + weight u ⟨x, .west⟩ = visits u x := by
  unfold weight visits
  have := ind_ew u 0 x; have := ind_ew u 1 x; have := ind_ew u 2 x
  have := ind_ew u 3 x; have := ind_ew u 4 x; have := ind_ew u 5 x
  omega

/-- The pair identity for any side and its opposite, lap by lap. -/
theorem ind_opp (u k : Nat) (x : Cell) (s : Side) : ind u k ⟨x, s⟩ + ind u k ⟨x, s.opposite⟩ = vis u k x := by
  cases s
  · exact ind_ns u k x
  · exact ind_ew u k x
  · have := ind_ns u k x; show ind u k ⟨x, .south⟩ + ind u k ⟨x, .north⟩ = _; omega
  · have := ind_ew u k x; show ind u k ⟨x, .west⟩ + ind u k ⟨x, .east⟩ = _; omega

theorem blankVisitTotal_succ (k : Nat) (c : Cell) :
    blankVisitTotal (k + 1) c = blankVisitTotal k c + visitCount (lapIter k Parity.blank) c := by
  unfold blankVisitTotal
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem blankVisitTotal_six (u : Nat) (c : Cell) : blankVisitTotal (u + 6) c = blankVisitTotal u c + visits u c := by
  have h1 := blankVisitTotal_succ u c
  have h2 := blankVisitTotal_succ (u + 1) c
  have h3 := blankVisitTotal_succ (u + 2) c
  have h4 := blankVisitTotal_succ (u + 3) c
  have h5 := blankVisitTotal_succ (u + 4) c
  have h6 := blankVisitTotal_succ (u + 5) c
  unfold visits vis
  simp only [Nat.add_zero] at *
  rw [show u + 6 = u + 5 + 1 from rfl, h6, h5, h4, h3, h2, h1]
  omega

/-- R2: off the return mask the six-lap visit total is divisible by four. -/
theorem visits_mod_four (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h6 : v = u + 6)
    (h : BlankReturnDataEq u v) (x : Cell) (hx : ¬ returnMask u v x) : visits u x % 4 = 0 := by
  have hf := congrFun (field_eq_toggle u v hu hv h) x
  rw [toggleOn_of_not _ hx] at hf
  have a := blank_symbol_val_eq_visitTotal_mod_four v x
  have b := blank_symbol_val_eq_visitTotal_mod_four u x
  rw [hf, b, h6, blankVisitTotal_six] at a
  omega

theorem countersIter_six (u : Nat) (p : LatticeHalfEdge) :
    countersIter (u + 6) Parity.blank zeroCounters p = countersIter u Parity.blank zeroCounters p + weight u p := by
  have e : ∀ k, countersIter (k + 1) Parity.blank zeroCounters p =
      countersIter k Parity.blank zeroCounters p + gammaIndicator (lapIter k Parity.blank) p := by
    intro k; rw [countersIter_succ']; rfl
  have h1 := e u; have h2 := e (u + 1); have h3 := e (u + 2)
  have h4 := e (u + 3); have h5 := e (u + 4); have h6 := e (u + 5)
  unfold weight ind
  simp only [Nat.add_zero] at *
  rw [show u + 6 = u + 5 + 1 from rfl, h6, h5, h4, h3, h2, h1]
  omega

/-- R3: the label difference is the weight modulo two. -/
theorem labelDifference_val (u v : Nat) (h6 : v = u + 6) (p : LatticeHalfEdge) :
    (labelDifference u v p).val = weight u p % 2 := by
  have a := W_returnTime_counters Parity.blank blank_blockAligned u
  have b := W_returnTime_counters Parity.blank blank_blockAligned v
  have c := countersIter_six u p
  unfold labelDifference historyParity
  simp only [Fin.val_add]
  rw [a, b, h6, c]
  omega

end TurmiteLean.Highways.PlateauSixLap
