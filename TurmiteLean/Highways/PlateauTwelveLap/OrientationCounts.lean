import TurmiteLean.Highways.PlateauTenLap.OmissionsAndLoops

/-!
# Corner implications and orientation counts at the origin and its two neighbours

Local statements about the laps of the actual blank LLRR history, at the cells O = (0, 0), (-1, 0) and (1, 0).

**Count conventions.** `lapTally u P n` is the number of t with u ≤ t < u + n and P t; over a window [u, v) it is taken
with n = v - u. Both `blockVisit x b t` and `blockDouble x b t` read the rotor of x **before** the lap at t: `left` is
the symbol block {0, 1} and `right` the block {2, 3}. `blockVisit` asks for at least one visit to x on that lap and
`blockDouble` for exactly two, so a lap with a double visit contributes one to each tally. `edgeWeight u v p` is the
number of laps of [u, v) whose curve contains the half-edge p.

**Notation.** The direction A is west with X = (-1, 0) and block `left`, or east with X = (1, 0) and block `right`; B is
the other direction. At a rotor in the block of A, O pairs south with A and X pairs south with its inward side; in the
other block O pairs south with B and X pairs south with its outward side A. Over [u, v) let w and e be the weights of O
toward A and B, r and s the outward and south weights of X, U and T the tallies of visits and of double visits to X in
the block of A, d the tally of double visits to O in the block of B, and L the tally of `WestLoopAt`, `EastLoopAt`.

* `west_outward_forces_south`, `east_outward_forces_south`: a lap using the outward side of X uses its south side.
* `origin_double_counts`: if the symbol of O at v is that at u, then 4 d + 2 (v - u) = 3 w + e, for both choices of A.
* `west_neighbour_counts`, `east_neighbour_counts`: if the symbol of X at v is that at u, then 2 (U + T) = w + r and
  s + T = U + r.
* `west_orientation_bounds`, `east_orientation_bounds`: T ≤ r, T ≤ d and U ≤ L + d, for every window.
* `west_paired_double_bound`, `east_paired_double_bound`: 2 T ≤ s, for odd u < v with equal return data.

**Scope.** Necessary relations only. Each count identity assumes the equality of one symbol, that of the cell it names,
and only the paired bounds assume equal return data. It is not shown here that such windows exist, that any tally is
nonzero, or that loops of either orientation occur; no bound on v - u follows from this file alone. The two orientations
are read separately from the rotor table, and no left-right symmetry of the history is used. No stage is evaluated.

**Route.** The corner potential of the origin curve plus `cornerColour` is constant along that curve; the outward side
of X and the south side of O end at the two corners of the south side of X, which have different colours. The potential
0, 1, 2, 1 of the symbols rises by the visit count in the block {0, 1} and falls by it in {2, 3}, since double visits
start at even symbols; so each count identity holds lap by lap up to a difference that telescopes. A visit to X in the
block of A uses its inward side. If O is in that block too, the loop is present, and it leaves the north side of X
unused; otherwise O is visited twice. For the paired bounds, the laps t and t + 1 with t even use the south side of X
together, and two double visits in one block are never consecutive. This leaves the laps u and v - 1. The lap at v uses
the same sides as the lap at u because the two tilings agree, and it is paired with v - 1.
-/

namespace TurmiteLean.Highways.PlateauTwelveLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap
open Classical

/-! ## Definitions -/

/-- The number of t with u ≤ t < u + n and P t. -/
noncomputable def lapTally (u : Nat) (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => lapTally u P n + (if P (u+n) then 1 else 0)

/-- The rotor of x before the lap at t is b, and that lap visits x. -/
def blockVisit (x : Cell) (b : Rotor) (t : Nat) : Prop :=
  rotorOf (lapIter t Parity.blank x) = b ∧ 0 < visitCount (lapIter t Parity.blank) x

/-- The rotor of x before the lap at t is b, and that lap visits x twice. -/
def blockDouble (x : Cell) (b : Rotor) (t : Nat) : Prop :=
  rotorOf (lapIter t Parity.blank x) = b ∧ visitCount (lapIter t Parity.blank) x = 2

/-! ## The corner implications -/

private theorem corner_table : ∀ a b c d m : Fin 2, a + c = m → b + d = m → c ≠ d → a ≠ b := by decide

/-- **West corner.** A lap that uses the west side of (-1, 0) uses its south side. -/
theorem west_outward_forces_south (t : Nat)
    (hout : OnGamma (lapIter t Parity.blank) ⟨(-1,0), Side.west⟩) :
    OnGamma (lapIter t Parity.blank) ⟨(-1,0), Side.south⟩ := by
  obtain ⟨k, hk⟩ := exists_component_corner_potential (tiling (lapIter t Parity.blank)) axisEdge
  have h1 := (component_corner_invariant _ axisEdge k hk _ hout).1
  have h2 := (component_corner_invariant _ axisEdge k hk _ (onGamma_axis _)).1
  exact (hk ⟨(-1,0), Side.south⟩).mp (corner_table _ _ _ _ _ h1 h2 (by decide))

/-- **East corner.** A lap that uses the east side of (1, 0) uses its south side. -/
theorem east_outward_forces_south (t : Nat)
    (hout : OnGamma (lapIter t Parity.blank) ⟨(1,0), Side.east⟩) :
    OnGamma (lapIter t Parity.blank) ⟨(1,0), Side.south⟩ := by
  obtain ⟨k, hk⟩ := exists_component_corner_potential (tiling (lapIter t Parity.blank)) axisEdge
  have h1 := (component_corner_invariant _ axisEdge k hk _ hout).1
  have h2 := (component_corner_invariant _ axisEdge k hk _ (onGamma_axis _)).2
  exact (hk ⟨(1,0), Side.south⟩).mp (corner_table _ _ _ _ _ h2 h1 (by decide))

/-! ## The potential of a symbol -/

/-- The potential 0, 1, 2, 1 at the symbols 0, 1, 2, 3. -/
private def pot (a : Symbol) : Nat := if a = 0 then 0 else if a = 2 then 2 else 1

private theorem pot_table : ∀ (a : Symbol) (m : Fin 3), (m.val = 2 → parity a = 0) →
    (rotorOf a = .left ∧ pot (a + increment m.val) = pot a + m.val) ∨
    (rotorOf a = .right ∧ pot (a + increment m.val) + m.val = pot a) := by decide

/-- One lap raises the potential of a cell by its visit count at the rotor `left` and lowers it at `right`. -/
private theorem pot_step (u k : Nat) (x : Cell) :
    (rotorOf (lapIter (u+k) Parity.blank x) = .left ∧
      pot (lapIter (u+(k+1)) Parity.blank x) = pot (lapIter (u+k) Parity.blank x) + vis u k x) ∨
    (rotorOf (lapIter (u+k) Parity.blank x) = .right ∧
      pot (lapIter (u+(k+1)) Parity.blank x) + vis u k x = pot (lapIter (u+k) Parity.blank x)) := by
  rw [symbol_step]
  exact pot_table _ ⟨vis u k x, Nat.lt_succ_of_le (visitCount_le_two _ x)⟩
    (stageH1 Parity.blank blank_blockAligned (u+k) x)

/-! ## The contribution of one lap to a tally -/

/-- The contribution of the lap at u + k to a tally. -/
private noncomputable def slot (u k : Nat) (P : Nat → Prop) : Nat := if P (u+k) then 1 else 0

private theorem tally_succ (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + slot u n P := rfl

private theorem indSum_succ (u : Nat) (p : LatticeHalfEdge) (n : Nat) :
    indSum u p (n+1) = indSum u p n + ind u n p := rfl

private theorem slot_one {u k : Nat} {P : Nat → Prop} (h : P (u+k)) : slot u k P = 1 := ite_eq_left h

private theorem slot_zero {u k : Nat} {P : Nat → Prop} (h : ¬ P (u+k)) : slot u k P = 0 := ite_eq_right h

private theorem slot_congr {u k u' k' : Nat} {P : Nat → Prop} (h : P (u+k) ↔ P (u'+k')) :
    slot u k P = slot u' k' P := by
  by_cases h' : P (u'+k')
  · rw [slot_one h', slot_one (h.mpr h')]
  · rw [slot_zero h', slot_zero fun g => h' (h.mp g)]

/-- At the rotor b, a lap contributes to the two tallies according to its visit count. -/
private theorem slots_in {u k : Nat} {x : Cell} {b : Rotor} (h : rotorOf (lapIter (u+k) Parity.blank x) = b) :
    (vis u k x = 0 ∧ slot u k (blockVisit x b) = 0 ∧ slot u k (blockDouble x b) = 0) ∨
    (vis u k x = 1 ∧ slot u k (blockVisit x b) = 1 ∧ slot u k (blockDouble x b) = 0) ∨
    (vis u k x = 2 ∧ slot u k (blockVisit x b) = 1 ∧ slot u k (blockDouble x b) = 1) := by
  have hle : vis u k x ≤ 2 := visitCount_le_two _ x
  have hV : 0 < vis u k x → slot u k (blockVisit x b) = 1 := fun g => slot_one ⟨h, g⟩
  have hV' : vis u k x = 0 → slot u k (blockVisit x b) = 0 := fun g =>
    slot_zero fun ⟨_, g'⟩ => Nat.ne_of_gt g' g
  have hD : vis u k x = 2 → slot u k (blockDouble x b) = 1 := fun g => slot_one ⟨h, g⟩
  have hD' : vis u k x ≠ 2 → slot u k (blockDouble x b) = 0 := fun g => slot_zero fun ⟨_, g'⟩ => g g'
  rcases (show vis u k x = 0 ∨ vis u k x = 1 ∨ vis u k x = 2 by omega) with e | e | e
  · exact Or.inl ⟨e, hV' e, hD' (by omega)⟩
  · exact Or.inr (Or.inl ⟨e, hV (by omega), hD' (by omega)⟩)
  · exact Or.inr (Or.inr ⟨e, hV (by omega), hD e⟩)

/-- At the other rotor it contributes nothing. -/
private theorem slots_out {u k : Nat} {x : Cell} {b : Rotor} (h : rotorOf (lapIter (u+k) Parity.blank x) ≠ b) :
    slot u k (blockVisit x b) = 0 ∧ slot u k (blockDouble x b) = 0 :=
  ⟨slot_zero fun g => h g.1, slot_zero fun g => h g.1⟩

private theorem ne_right {b : Rotor} (h : b = .left) : b ≠ .right := by subst h; decide

private theorem ne_left {b : Rotor} (h : b = .right) : b ≠ .left := by subst h; decide

/-! ## Tiles and indicators on one lap -/

/-- Paired sides are used on the same laps. -/
private theorem ind_paired (u k : Nat) (x : Cell) {s s' : Side}
    (h : (tiling (lapIter (u+k) Parity.blank) x).mate s = s') : ind u k ⟨x,s'⟩ = ind u k ⟨x,s⟩ := by
  subst h
  exact gammaIndicator_mate _ x s

private theorem origin_left {u k : Nat} (h : rotorOf (lapIter (u+k) Parity.blank (0,0)) = .left) :
    (tiling (lapIter (u+k) Parity.blank) (0,0)).mate Side.south = Side.west := by
  rw [tiling_apply, h]; decide

private theorem origin_right {u k : Nat} (h : rotorOf (lapIter (u+k) Parity.blank (0,0)) = .right) :
    (tiling (lapIter (u+k) Parity.blank) (0,0)).mate Side.south = Side.east := by
  rw [tiling_apply, h]; decide

private theorem west_left {u k : Nat} (h : rotorOf (lapIter (u+k) Parity.blank (-1,0)) = .left) :
    (tiling (lapIter (u+k) Parity.blank) (-1,0)).mate Side.east = Side.south := by
  rw [tiling_apply, h]; decide

private theorem west_right {u k : Nat} (h : rotorOf (lapIter (u+k) Parity.blank (-1,0)) = .right) :
    (tiling (lapIter (u+k) Parity.blank) (-1,0)).mate Side.west = Side.south := by
  rw [tiling_apply, h]; decide

private theorem east_right {u k : Nat} (h : rotorOf (lapIter (u+k) Parity.blank (1,0)) = .right) :
    (tiling (lapIter (u+k) Parity.blank) (1,0)).mate Side.west = Side.south := by
  rw [tiling_apply, h]; decide

private theorem east_left {u k : Nat} (h : rotorOf (lapIter (u+k) Parity.blank (1,0)) = .left) :
    (tiling (lapIter (u+k) Parity.blank) (1,0)).mate Side.east = Side.south := by
  rw [tiling_apply, h]; decide

private theorem west_corner (u k : Nat) : ind u k ⟨(-1,0),Side.west⟩ ≤ ind u k ⟨(-1,0),Side.south⟩ := by
  have h1 := ind_le_one u k ⟨(-1,0),Side.west⟩
  by_cases h : ind u k ⟨(-1,0),Side.west⟩ = 1
  · have := (ind_one_iff u k _).mpr (west_outward_forces_south _ ((ind_one_iff u k _).mp h))
    omega
  · omega

private theorem east_corner (u k : Nat) : ind u k ⟨(1,0),Side.east⟩ ≤ ind u k ⟨(1,0),Side.south⟩ := by
  have h1 := ind_le_one u k ⟨(1,0),Side.east⟩
  by_cases h : ind u k ⟨(1,0),Side.east⟩ = 1
  · have := (ind_one_iff u k _).mpr (east_outward_forces_south _ ((ind_one_iff u k _).mp h))
    omega
  · omega

/-- A lap with a reflected loop uses no north side of row zero. -/
private theorem loop_north_zero (u k : Nat) (h : WestLoopAt (u+k) ∨ EastLoopAt (u+k)) (i : Int) :
    ind u k ⟨(i,0),Side.north⟩ = 0 :=
  (ind_zero_iff u k _).mpr
    (reflected_loop_no_north _ (lapIter_reflect (u+k) _ blank_reflInvariant) h i)

/-! ## The identities at the origin -/

private theorem origin_lap (u k : Nat) :
    4 * slot u k (blockDouble (0,0) .right) + 2 + pot (lapIter (u+(k+1)) Parity.blank (0,0)) =
      3 * ind u k ⟨(0,0),Side.west⟩ + ind u k ⟨(0,0),Side.east⟩ + pot (lapIter (u+k) Parity.blank (0,0)) ∧
    4 * slot u k (blockDouble (0,0) .left) + 2 + pot (lapIter (u+k) Parity.blank (0,0)) =
      ind u k ⟨(0,0),Side.west⟩ + 3 * ind u k ⟨(0,0),Side.east⟩ + pot (lapIter (u+(k+1)) Parity.blank (0,0)) := by
  have oS := origin_south_one u k
  have ew := ind_ew u k (0,0)
  rcases pot_step u k (0,0) with ⟨hr, hp⟩ | ⟨hr, hp⟩
  · have hm := ind_paired u k (0,0) (origin_left hr)
    have h1 := slots_in hr
    have h2 := (slots_out (ne_right hr)).2
    omega
  · have hm := ind_paired u k (0,0) (origin_right hr)
    have h1 := slots_in hr
    have h2 := (slots_out (ne_left hr)).2
    omega

private theorem origin_sum (u : Nat) : ∀ n,
    4 * lapTally u (blockDouble (0,0) .right) n + 2 * n + pot (lapIter (u+n) Parity.blank (0,0)) =
      3 * indSum u ⟨(0,0),Side.west⟩ n + indSum u ⟨(0,0),Side.east⟩ n + pot (lapIter u Parity.blank (0,0)) ∧
    4 * lapTally u (blockDouble (0,0) .left) n + 2 * n + pot (lapIter u Parity.blank (0,0)) =
      indSum u ⟨(0,0),Side.west⟩ n + 3 * indSum u ⟨(0,0),Side.east⟩ n + pot (lapIter (u+n) Parity.blank (0,0)) := by
  intro n
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := origin_lap u n
    simp only [tally_succ, indSum_succ]
    omega

/-- **Double visits to the origin.** If the symbol of the origin at v is that at u, its two horizontal weights determine
the tally of its double visits in each block. -/
theorem origin_double_counts (u v : Nat) (huv : u ≤ v)
    (hO : lapIter v Parity.blank (0,0) = lapIter u Parity.blank (0,0)) :
    4 * lapTally u (blockDouble (0,0) .right) (v-u) + 2 * (v-u) =
      3 * edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ ∧
    4 * lapTally u (blockDouble (0,0) .left) (v-u) + 2 * (v-u) =
      edgeWeight u v ⟨(0,0),Side.west⟩ + 3 * edgeWeight u v ⟨(0,0),Side.east⟩ := by
  have h := origin_sum u (v-u)
  rw [Nat.add_sub_cancel' huv, hO] at h
  simp only [edgeWeight_eq u v huv]
  omega

/-! ## The identities at the two neighbours -/

private theorem west_lap (u k : Nat) :
    2 * (slot u k (blockVisit (-1,0) .left) + slot u k (blockDouble (-1,0) .left)) +
        pot (lapIter (u+k) Parity.blank (-1,0)) =
      ind u k ⟨(0,0),Side.west⟩ + ind u k ⟨(-1,0),Side.west⟩ + pot (lapIter (u+(k+1)) Parity.blank (-1,0)) ∧
    ind u k ⟨(-1,0),Side.south⟩ + slot u k (blockDouble (-1,0) .left) =
      slot u k (blockVisit (-1,0) .left) + ind u k ⟨(-1,0),Side.west⟩ := by
  have cX : ind u k ⟨(-1,0),Side.east⟩ = ind u k ⟨(0,0),Side.west⟩ := ind_cross u k ⟨(0,0),Side.west⟩
  have ew := ind_ew u k (-1,0)
  have hc := west_corner u k
  have l1 := ind_le_one u k ⟨(-1,0),Side.east⟩
  have l2 := ind_le_one u k ⟨(-1,0),Side.west⟩
  rcases pot_step u k (-1,0) with ⟨hr, hp⟩ | ⟨hr, hp⟩
  · have hm := ind_paired u k (-1,0) (west_left hr)
    have h1 := slots_in hr
    omega
  · have hm := ind_paired u k (-1,0) (west_right hr)
    have h1 := slots_out (ne_left hr)
    omega

private theorem west_sum (u : Nat) : ∀ n,
    2 * (lapTally u (blockVisit (-1,0) .left) n + lapTally u (blockDouble (-1,0) .left) n) +
        pot (lapIter u Parity.blank (-1,0)) =
      indSum u ⟨(0,0),Side.west⟩ n + indSum u ⟨(-1,0),Side.west⟩ n + pot (lapIter (u+n) Parity.blank (-1,0)) ∧
    indSum u ⟨(-1,0),Side.south⟩ n + lapTally u (blockDouble (-1,0) .left) n =
      lapTally u (blockVisit (-1,0) .left) n + indSum u ⟨(-1,0),Side.west⟩ n := by
  intro n
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := west_lap u n
    simp only [tally_succ, indSum_succ]
    omega

/-- **West neighbour.** Visits and double visits to (-1, 0) in the block {0, 1}, if its symbol at v is that at u. -/
theorem west_neighbour_counts (u v : Nat) (huv : u ≤ v)
    (hx : lapIter v Parity.blank (-1,0) = lapIter u Parity.blank (-1,0)) :
    2 * (lapTally u (blockVisit (-1,0) .left) (v-u) +
         lapTally u (blockDouble (-1,0) .left) (v-u)) =
      edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(-1,0),Side.west⟩ ∧
    edgeWeight u v ⟨(-1,0),Side.south⟩ + lapTally u (blockDouble (-1,0) .left) (v-u) =
      lapTally u (blockVisit (-1,0) .left) (v-u) + edgeWeight u v ⟨(-1,0),Side.west⟩ := by
  have h := west_sum u (v-u)
  rw [Nat.add_sub_cancel' huv, hx] at h
  simp only [edgeWeight_eq u v huv]
  omega

private theorem east_lap (u k : Nat) :
    2 * (slot u k (blockVisit (1,0) .right) + slot u k (blockDouble (1,0) .right)) +
        pot (lapIter (u+(k+1)) Parity.blank (1,0)) =
      ind u k ⟨(0,0),Side.east⟩ + ind u k ⟨(1,0),Side.east⟩ + pot (lapIter (u+k) Parity.blank (1,0)) ∧
    ind u k ⟨(1,0),Side.south⟩ + slot u k (blockDouble (1,0) .right) =
      slot u k (blockVisit (1,0) .right) + ind u k ⟨(1,0),Side.east⟩ := by
  have cX : ind u k ⟨(1,0),Side.west⟩ = ind u k ⟨(0,0),Side.east⟩ := ind_cross u k ⟨(0,0),Side.east⟩
  have ew := ind_ew u k (1,0)
  have hc := east_corner u k
  have l1 := ind_le_one u k ⟨(1,0),Side.east⟩
  have l2 := ind_le_one u k ⟨(1,0),Side.west⟩
  rcases pot_step u k (1,0) with ⟨hr, hp⟩ | ⟨hr, hp⟩
  · have hm := ind_paired u k (1,0) (east_left hr)
    have h1 := slots_out (ne_right hr)
    omega
  · have hm := ind_paired u k (1,0) (east_right hr)
    have h1 := slots_in hr
    omega

private theorem east_sum (u : Nat) : ∀ n,
    2 * (lapTally u (blockVisit (1,0) .right) n + lapTally u (blockDouble (1,0) .right) n) +
        pot (lapIter (u+n) Parity.blank (1,0)) =
      indSum u ⟨(0,0),Side.east⟩ n + indSum u ⟨(1,0),Side.east⟩ n + pot (lapIter u Parity.blank (1,0)) ∧
    indSum u ⟨(1,0),Side.south⟩ n + lapTally u (blockDouble (1,0) .right) n =
      lapTally u (blockVisit (1,0) .right) n + indSum u ⟨(1,0),Side.east⟩ n := by
  intro n
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := east_lap u n
    simp only [tally_succ, indSum_succ]
    omega

/-- **East neighbour.** Visits and double visits to (1, 0) in the block {2, 3}, if its symbol at v is that at u. -/
theorem east_neighbour_counts (u v : Nat) (huv : u ≤ v)
    (hx : lapIter v Parity.blank (1,0) = lapIter u Parity.blank (1,0)) :
    2 * (lapTally u (blockVisit (1,0) .right) (v-u) +
         lapTally u (blockDouble (1,0) .right) (v-u)) =
      edgeWeight u v ⟨(0,0),Side.east⟩ + edgeWeight u v ⟨(1,0),Side.east⟩ ∧
    edgeWeight u v ⟨(1,0),Side.south⟩ + lapTally u (blockDouble (1,0) .right) (v-u) =
      lapTally u (blockVisit (1,0) .right) (v-u) + edgeWeight u v ⟨(1,0),Side.east⟩ := by
  have h := east_sum u (v-u)
  rw [Nat.add_sub_cancel' huv, hx] at h
  simp only [edgeWeight_eq u v huv]
  omega

/-! ## The bounds on one lap and over a window -/

private theorem west_bounds_lap (u k : Nat) :
    slot u k (blockDouble (-1,0) .left) ≤ ind u k ⟨(-1,0),Side.west⟩ ∧
    slot u k (blockDouble (-1,0) .left) ≤ slot u k (blockDouble (0,0) .right) ∧
    slot u k (blockVisit (-1,0) .left) ≤ slot u k WestLoopAt + slot u k (blockDouble (0,0) .right) := by
  have cX : ind u k ⟨(-1,0),Side.east⟩ = ind u k ⟨(0,0),Side.west⟩ := ind_cross u k ⟨(0,0),Side.west⟩
  have ew := ind_ew u k (-1,0)
  have ns := ind_ns u k (-1,0)
  have hc := west_corner u k
  have l1 := ind_le_one u k ⟨(-1,0),Side.east⟩
  have l2 := ind_le_one u k ⟨(-1,0),Side.south⟩
  rcases pot_step u k (-1,0) with ⟨hr, _⟩ | ⟨hr, _⟩
  · have hm := ind_paired u k (-1,0) (west_left hr)
    have h1 := slots_in hr
    rcases pot_step u k (0,0) with ⟨ho, _⟩ | ⟨ho, _⟩
    · -- The reflected loop through (-1, 0).
      have hl : WestLoopAt (u+k) := ⟨origin_left ho, west_left hr⟩
      have hs : slot u k WestLoopAt = 1 := slot_one hl
      have hn := loop_north_zero u k (Or.inl hl) (-1)
      omega
    · have oS := origin_south_one u k
      have oew := ind_ew u k (0,0)
      have om := ind_paired u k (0,0) (origin_right ho)
      have h2 := slots_in ho
      omega
  · have h1 := slots_out (ne_left hr)
    omega

/-- **West bounds.** For every window: a double visit to (-1, 0) in the block {0, 1} uses its west side and is
accompanied by a double visit to the origin in the block {2, 3}; a visit there without the latter has the west loop. -/
theorem west_orientation_bounds (u v : Nat) (huv : u ≤ v) :
    lapTally u (blockDouble (-1,0) .left) (v-u) ≤ edgeWeight u v ⟨(-1,0),Side.west⟩ ∧
    lapTally u (blockDouble (-1,0) .left) (v-u) ≤
      lapTally u (blockDouble (0,0) .right) (v-u) ∧
    lapTally u (blockVisit (-1,0) .left) (v-u) ≤
      lapTally u WestLoopAt (v-u) + lapTally u (blockDouble (0,0) .right) (v-u) := by
  rw [edgeWeight_eq u v huv]
  generalize v - u = n
  induction n with
  | zero => simp only [lapTally, indSum]; omega
  | succ n ih =>
    have h := west_bounds_lap u n
    simp only [tally_succ, indSum_succ]
    omega

private theorem east_bounds_lap (u k : Nat) :
    slot u k (blockDouble (1,0) .right) ≤ ind u k ⟨(1,0),Side.east⟩ ∧
    slot u k (blockDouble (1,0) .right) ≤ slot u k (blockDouble (0,0) .left) ∧
    slot u k (blockVisit (1,0) .right) ≤ slot u k EastLoopAt + slot u k (blockDouble (0,0) .left) := by
  have cX : ind u k ⟨(1,0),Side.west⟩ = ind u k ⟨(0,0),Side.east⟩ := ind_cross u k ⟨(0,0),Side.east⟩
  have ew := ind_ew u k (1,0)
  have ns := ind_ns u k (1,0)
  have hc := east_corner u k
  have l1 := ind_le_one u k ⟨(1,0),Side.west⟩
  have l2 := ind_le_one u k ⟨(1,0),Side.south⟩
  rcases pot_step u k (1,0) with ⟨hr, _⟩ | ⟨hr, _⟩
  · have h1 := slots_out (ne_right hr)
    omega
  · have hm := ind_paired u k (1,0) (east_right hr)
    have h1 := slots_in hr
    rcases pot_step u k (0,0) with ⟨ho, _⟩ | ⟨ho, _⟩
    · have oS := origin_south_one u k
      have oew := ind_ew u k (0,0)
      have om := ind_paired u k (0,0) (origin_left ho)
      have h2 := slots_in ho
      omega
    · -- The reflected loop through (1, 0).
      have hl : EastLoopAt (u+k) := ⟨origin_right ho, east_right hr⟩
      have hs : slot u k EastLoopAt = 1 := slot_one hl
      have hn := loop_north_zero u k (Or.inr hl) 1
      omega

/-- **East bounds.** For every window: a double visit to (1, 0) in the block {2, 3} uses its east side and is
accompanied by a double visit to the origin in the block {0, 1}; a visit there without the latter has the east loop. -/
theorem east_orientation_bounds (u v : Nat) (huv : u ≤ v) :
    lapTally u (blockDouble (1,0) .right) (v-u) ≤ edgeWeight u v ⟨(1,0),Side.east⟩ ∧
    lapTally u (blockDouble (1,0) .right) (v-u) ≤
      lapTally u (blockDouble (0,0) .left) (v-u) ∧
    lapTally u (blockVisit (1,0) .right) (v-u) ≤
      lapTally u EastLoopAt (v-u) + lapTally u (blockDouble (0,0) .left) (v-u) := by
  rw [edgeWeight_eq u v huv]
  generalize v - u = n
  induction n with
  | zero => simp only [lapTally, indSum]; omega
  | succ n ih =>
    have h := east_bounds_lap u n
    simp only [tally_succ, indSum_succ]
    omega

/-! ## The paired bounds -/

private theorem switch_table : ∀ (a : Symbol) (b : Rotor), rotorOf a = b → rotorOf (a + increment 2) ≠ b := by
  intro a b h
  subst h
  revert a
  decide

/-- Double visits to a cell in one block do not occur on two consecutive laps. -/
private theorem double_not_consecutive (u k : Nat) (x : Cell) (b : Rotor) (h : blockDouble x b (u+k)) :
    ¬ blockDouble x b (u+(k+1)) := by
  intro h'
  have hv : vis u k x = 2 := h.2
  have hr := h'.1
  rw [symbol_step, hv] at hr
  exact switch_table _ b h.1 hr

/-- **One mirror pair.** Of two laps t, t + 1 with t even at most one has a double visit to (i, 0) in the block b, and
then both use its south side. -/
private theorem pair_bound (u k : Nat) (hk : (u+k) % 2 = 0) (i : Int) (b : Rotor) :
    2 * (slot u k (blockDouble (i,0) b) + slot u (k+1) (blockDouble (i,0) b)) ≤
      ind u k ⟨(i,0),Side.south⟩ + ind u (k+1) ⟨(i,0),Side.south⟩ := by
  have hm : OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.south⟩ ↔
      OnGamma (lapIter (u+(k+1)) Parity.blank) ⟨(i,0),Side.south⟩ := mirror_pairing (u+k) hk i
  by_cases h0 : blockDouble (i,0) b (u+k)
  · have g := (visitCount_two_iff _ _).mp h0.2 Side.south
    have s0 := slot_one h0
    have s1 := slot_zero (double_not_consecutive u k _ b h0)
    have i0 := (ind_one_iff u k _).mpr g
    have i1 := (ind_one_iff u (k+1) _).mpr (hm.mp g)
    omega
  · have s0 := slot_zero h0
    by_cases h1 : blockDouble (i,0) b (u+(k+1))
    · have g := (visitCount_two_iff _ _).mp h1.2 Side.south
      have s1 := slot_one h1
      have i0 := (ind_one_iff u k _).mpr (hm.mpr g)
      have i1 := (ind_one_iff u (k+1) _).mpr g
      omega
    · have s1 := slot_zero h1
      omega

/-- The mirror pairs in the interior of a window that starts at an odd lap; the lap u itself is left unpaired. -/
private theorem interior_pairs (u : Nat) (hu : u % 2 = 1) (i : Int) (b : Rotor) : ∀ m,
    2 * lapTally u (blockDouble (i,0) b) (2*m+1) + ind u 0 ⟨(i,0),Side.south⟩ ≤
      indSum u ⟨(i,0),Side.south⟩ (2*m+1) + 2 * slot u 0 (blockDouble (i,0) b) := by
  intro m
  induction m with
  | zero =>
    show 2 * (0 + slot u 0 (blockDouble (i,0) b)) + ind u 0 ⟨(i,0),Side.south⟩ ≤
      0 + ind u 0 ⟨(i,0),Side.south⟩ + 2 * slot u 0 (blockDouble (i,0) b)
    omega
  | succ m ih =>
    have h := pair_bound u (2*m+1) (by omega) i b
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega]
    simp only [tally_succ _ _ (2*m+1+1), tally_succ _ _ (2*m+1), indSum_succ _ _ (2*m+1+1), indSum_succ _ _ (2*m+1)]
    omega

/-- Equal return data give equal tilings. -/
private theorem tiling_eq (u v : Nat) (h : BlankReturnDataEq u v) :
    tiling (lapIter v Parity.blank) = tiling (lapIter u Parity.blank) := by
  funext x
  rw [tiling_apply, tiling_apply, h.2.1 x]

/-- The visit count of a cell depends only on the tiling. -/
private theorem visitCount_two_congr {σ τ : SymbolField} (h : tiling σ = tiling τ) (x : Cell) :
    visitCount σ x = 2 ↔ visitCount τ x = 2 := by
  rw [visitCount_two_iff, visitCount_two_iff]
  unfold OnGamma
  rw [h]

/-- The paired bound at any column of row zero and in either block. -/
private theorem paired_double_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (b : Rotor) :
    2 * lapTally u (blockDouble (i,0) b) (v-u) ≤ edgeWeight u v ⟨(i,0),Side.south⟩ := by
  obtain ⟨m, hm⟩ : ∃ m, v - u = 2*m+1+1 := ⟨(v-u)/2 - 1, by omega⟩
  have hv' : u + (2*m+1+1) = v := by omega
  have ht := tiling_eq u v h
  -- The lap at v has the south use and the double visit of the lap at u.
  have hd : slot u (2*m+1+1) (blockDouble (i,0) b) = slot u 0 (blockDouble (i,0) b) := by
    apply slot_congr
    rw [hv', Nat.add_zero]
    unfold blockDouble
    rw [h.2.1 (i,0), visitCount_two_congr ht]
  have hs : ind u (2*m+1+1) ⟨(i,0),Side.south⟩ = ind u 0 ⟨(i,0),Side.south⟩ := by
    unfold ind gammaIndicator OnGamma
    rw [hv', Nat.add_zero, ht]
  have h1 := interior_pairs u hu i b m
  have h2 := pair_bound u (2*m+1) (by omega) i b
  rw [edgeWeight_eq u v (Nat.le_of_lt huv), hm, tally_succ, indSum_succ]
  omega

/-- **West paired bound.** Between odd returns with equal data the double visits to (-1, 0) in the block {0, 1} number
at most half its south weight. -/
theorem west_paired_double_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    2 * lapTally u (blockDouble (-1,0) .left) (v-u) ≤
      edgeWeight u v ⟨(-1,0),Side.south⟩ :=
  paired_double_bound u v hu hv huv h (-1) .left

/-- **East paired bound.** Between odd returns with equal data the double visits to (1, 0) in the block {2, 3} number at
most half its south weight. -/
theorem east_paired_double_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    2 * lapTally u (blockDouble (1,0) .right) (v-u) ≤
      edgeWeight u v ⟨(1,0),Side.south⟩ :=
  paired_double_bound u v hu hv huv h 1 .right

end TurmiteLean.Highways.PlateauTwelveLap
