import TurmiteLean.Highways.PlateauTwelveLap.ReflectedLoops
import TurmiteLean.Highways.PlateauRowZero.GapEight

/-!
# Twelve-lap origin counts and nonzero even columns

Conditional results for two odd stages `u < v` of the blank history with equal return data and `v = u + 12`.

* All offsets `k` are measured from `u`, in the window `[u, v)`. The symbol and the tile of a cell at offset `k` are read
  from `lapIter (u+k) Parity.blank`, that is, before the lap at `u + k`.
* `edgeWeight u v p` is the number of laps of the window whose curve uses the half-edge `p`, and `visitTotal u v x` is the
  number of visits to the cell `x` in the window.
* The separation `v - u = 12` is not the gap `v - (u+ρ)` after a first single pass at offset `ρ`. No first contact, gap
  bound, initial symbol, slide outcome or mask status is assumed. In the last two theorems the only further hypothesis is
  that the column has seven visits; the case `ρ = 3` with gap nine is then a conclusion.

The file determines the weights at the origin, bounds the reflected loops and the north weights, classifies the weights of
every nonzero even column of row zero, and gives the lap-by-lap timetable of a column with seven visits. It does not
assert that such a pair of returns, or a column with seven visits, occurs, and it does not exclude a separation of twelve.
-/

namespace TurmiteLean.Highways.PlateauTwelveLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauSeparation PlateauFirstContact
open Classical

/-! ## Private helpers -/

/-- The south side of the origin is used on every lap. -/
private theorem origin_south_sum (u : Nat) : ∀ n, indSum u ⟨(0,0),Side.south⟩ n = n
  | 0 => rfl
  | n + 1 => by
    show indSum u ⟨(0,0),Side.south⟩ n + ind u n ⟨(0,0),Side.south⟩ = n + 1
    rw [origin_south_sum u n, origin_south_one]

/-- The south side of a nonzero even column is never used. -/
private theorem even_south_sum (u : Nat) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    ∀ n, indSum u ⟨(i,0),Side.south⟩ n = 0
  | 0 => rfl
  | n + 1 => by
    show indSum u ⟨(i,0),Side.south⟩ n + ind u n ⟨(i,0),Side.south⟩ = 0
    rw [even_south_sum u i hi hne n, even_south_zero u n i hi hne]

/-- The visit total of a nonzero even column is its north weight. -/
private theorem even_total_north (u v : Nat) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    edgeWeight u v ⟨(i,0),Side.north⟩ = visitTotal u v (i,0) := by
  unfold edgeWeight visitTotal
  rw [even_column_total_eq_north v i hi hne, even_column_total_eq_north u i hi hne]

/-- The symbol of a nonzero even column is its north counter modulo four. -/
private theorem even_symbol_north (t : Nat) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (lapIter t Parity.blank (i,0)).val = countAt t ⟨(i,0),Side.north⟩ % 4 := by
  rw [blank_symbol_val_eq_visitTotal_mod_four, even_column_total_eq_north t i hi hne]

/-- One lap at an offset from `u`, in terms of the indicator at that offset. -/
private theorem count_succ (u k : Nat) (p : LatticeHalfEdge) :
    countAt (u+(k+1)) p = countAt (u+k) p + ind u k p := countAt_step (u+k) p

/-- The label difference is the weight modulo two. -/
private theorem label_val {u v : Nat} (huv : u ≤ v) (q : LatticeHalfEdge) :
    (labelDifference u v q).val = edgeWeight u v q % 2 := by
  have h1 := delta_val u v q
  have h2 := countAt_add_edgeWeight huv q
  omega

/-! ## The origin and the loops -/

/-- **Origin counts.** Over twelve laps the west and east sides of the origin have weight eight, the south side twelve and
the north side four. The origin receives sixteen visits. Exactly two laps in each rotor block visit it twice. -/
theorem twelve_lap_origin_counts (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v) :
    edgeWeight u v ⟨(0,0),Side.west⟩ = 8 ∧
    edgeWeight u v ⟨(0,0),Side.east⟩ = 8 ∧
    edgeWeight u v ⟨(0,0),Side.south⟩ = 12 ∧
    edgeWeight u v ⟨(0,0),Side.north⟩ = 4 ∧
    visitTotal u v (0,0) = 16 ∧
    lapTally u (blockDouble (0,0) .left) (v-u) = 2 ∧
    lapTally u (blockDouble (0,0) .right) (v-u) = 2 := by
  have hle := Nat.le_of_lt huv
  have hm : ¬ returnMask u v (0,0) := fun hx => (mask_ne u v hu hv h 0 hx).1 rfl
  have hO : lapIter v Parity.blank (0,0) = lapIter u Parity.blank (0,0) := by
    rw [field_eq_toggle u v hu hv h, toggleOn_of_not _ hm]
  have hs := origin_weights_strict u v hu hv huv h
  have hd := off_mask_four_dvd u v hu hv huv h 0 hm
  have hc := origin_double_counts u v hle hO
  have hS : edgeWeight u v ⟨(0,0),Side.south⟩ = v - u := by
    rw [edgeWeight_eq u v hle, origin_south_sum]
  have hns := indSum_ns_ew u (0,0) (v-u)
  rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at hns
  have ht := visitTotal_eq_east_add_west hle (0,0)
  have hw : edgeWeight u v ⟨(0,0),Side.west⟩ = 4 ∨ edgeWeight u v ⟨(0,0),Side.west⟩ = 8 := by omega
  have he : edgeWeight u v ⟨(0,0),Side.east⟩ = 4 ∨ edgeWeight u v ⟨(0,0),Side.east⟩ = 8 := by omega
  rcases hw with hw | hw <;> rcases he with he | he <;> omega

/-- **Loop and north bounds.** Each reflected loop occurs on at least two of the twelve laps, and no north side of row zero
is used more than eight times. -/
theorem twelve_lap_loop_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v) :
    2 ≤ lapTally u WestLoopAt (v-u) ∧
    2 ≤ lapTally u EastLoopAt (v-u) ∧
    ∀ i : Int, edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 8 := by
  have ho := twelve_lap_origin_counts u v hu hv huv h12 h
  have hl := loop_count_lower_bounds u v hu hv huv h
  refine ⟨by omega, by omega, fun i => ?_⟩
  have hn := (north_weight_deficit u v hu hv huv h i).2 (by omega)
  omega

/-! ## Nonzero even columns -/

/-- **Even-column classification.** A nonzero even column of row zero has no south use, and its visit total is its north
weight. Off the mask it has zero visits, or eight with four per horizontal side. On the mask it has one visit if the symbol at
`u` is even (east from 0, west from 2) and seven if that symbol is odd (three east and four west from 1, four east and three
west from 3). -/
theorem twelve_lap_even_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    edgeWeight u v ⟨(i,0),Side.south⟩ = 0 ∧
    edgeWeight u v ⟨(i,0),Side.north⟩ = visitTotal u v (i,0) ∧
    ((¬ returnMask u v (i,0) ∧ visitTotal u v (i,0) = 0 ∧
      edgeWeight u v ⟨(i,0),Side.east⟩ = 0 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ = 0) ∨
     (¬ returnMask u v (i,0) ∧ visitTotal u v (i,0) = 8 ∧
      edgeWeight u v ⟨(i,0),Side.east⟩ = 4 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ = 4) ∨
     (returnMask u v (i,0) ∧ visitTotal u v (i,0) = 1 ∧
      (((lapIter u Parity.blank (i,0)).val = 0 ∧
        edgeWeight u v ⟨(i,0),Side.east⟩ = 1 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ = 0) ∨
       ((lapIter u Parity.blank (i,0)).val = 2 ∧
        edgeWeight u v ⟨(i,0),Side.east⟩ = 0 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ = 1))) ∨
     (returnMask u v (i,0) ∧ visitTotal u v (i,0) = 7 ∧
      (((lapIter u Parity.blank (i,0)).val = 1 ∧
        edgeWeight u v ⟨(i,0),Side.east⟩ = 3 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ = 4) ∨
       ((lapIter u Parity.blank (i,0)).val = 3 ∧
        edgeWeight u v ⟨(i,0),Side.east⟩ = 4 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ = 3)))) := by
  have hle := Nat.le_of_lt huv
  have hN := even_total_north u v i hi hne
  refine ⟨by rw [edgeWeight_eq u v hle, even_south_sum u i hi hne], hN, ?_⟩
  have hb := (twelve_lap_loop_bounds u v hu hv huv h12 h).2.2 i
  have hs := even_symbol_north u i hi hne
  have cu := even_col_data u i hi hne
  have cv := even_col_data v i hi hne
  have aN := countAt_add_edgeWeight hle ⟨(i,0),Side.north⟩
  have aE := countAt_add_edgeWeight hle ⟨(i,0),Side.east⟩
  have aW := countAt_add_edgeWeight hle ⟨(i,0),Side.west⟩
  by_cases hm : returnMask u v (i,0)
  · by_cases hp : (lapIter u Parity.blank (i,0)).val % 2 = 0
    · have h8 := mask_even_visit_mod_eight u v hu hv huv h i hi hne hm hp
      exact Or.inr (Or.inr (Or.inl ⟨hm, by omega, by omega⟩))
    · have h8 := mask_odd_visit_mod_eight u v hu hv huv h i hi hne hm (by omega)
      exact Or.inr (Or.inr (Or.inr ⟨hm, by omega, by omega⟩))
  · have h8 := off_mask_eight_dvd u v hu hv huv h i hi hne hm
    by_cases h0 : visitTotal u v (i,0) = 0
    · exact Or.inl ⟨hm, h0, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨hm, by omega, by omega, by omega⟩)

/-- **Even-column bounds.** Each horizontal weight of a nonzero even column is at most four, and the two are both at least
three or both at most one. -/
theorem twelve_lap_even_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    edgeWeight u v ⟨(i,0),Side.east⟩ ≤ 4 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ ≤ 4 ∧
    ((3 ≤ edgeWeight u v ⟨(i,0),Side.east⟩ ∧ 3 ≤ edgeWeight u v ⟨(i,0),Side.west⟩) ∨
     (edgeWeight u v ⟨(i,0),Side.east⟩ ≤ 1 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ ≤ 1)) := by
  obtain ⟨-, -, hc⟩ := twelve_lap_even_weights u v hu hv huv h12 h i hi hne
  rcases hc with ⟨-, -, hE, hW⟩ | ⟨-, -, hE, hW⟩ | ⟨-, -, ⟨-, hE, hW⟩ | ⟨-, hE, hW⟩⟩ | ⟨-, -, ⟨-, hE, hW⟩ | ⟨-, hE, hW⟩⟩ <;>
    omega

/-- **Outward weights.** The outward sides of the two neighbours of the origin have weight zero or four. They are shared
with the inward sides of columns `-2` and `2`. -/
theorem twelve_lap_outward_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v) :
    (edgeWeight u v ⟨(-1,0),Side.west⟩ = 0 ∨ edgeWeight u v ⟨(-1,0),Side.west⟩ = 4) ∧
    (edgeWeight u v ⟨(1,0),Side.east⟩ = 0 ∨ edgeWeight u v ⟨(1,0),Side.east⟩ = 4) := by
  have dW := (off_mask_four_dvd u v hu hv huv h (-1) fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl).2
  have dE := (off_mask_four_dvd u v hu hv huv h 1 fun hx => (mask_ne u v hu hv h 1 hx).2.1 rfl).1
  have bW := (twelve_lap_even_bounds u v hu hv huv h12 h (-2) (by decide) (by decide)).1
  have bE := (twelve_lap_even_bounds u v hu hv huv h12 h 2 (by decide) (by decide)).2.1
  have sW : edgeWeight u v ⟨(-2,0),Side.east⟩ = edgeWeight u v ⟨(-1,0),Side.west⟩ := edgeWeight_east_west u v (-2)
  have sE : edgeWeight u v ⟨(1,0),Side.east⟩ = edgeWeight u v ⟨(2,0),Side.west⟩ := edgeWeight_east_west u v 1
  exact ⟨by omega, by omega⟩

/-! ## Columns with seven visits -/

/-- A column with seven visits is on the mask with odd initial symbol. -/
private theorem seven_mask (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) (h7 : visitTotal u v (i,0) = 7) :
    returnMask u v (i,0) ∧ (lapIter u Parity.blank (i,0)).val % 2 = 1 := by
  obtain ⟨-, -, hc⟩ := twelve_lap_even_weights u v hu hv huv h12 h i hi hne
  rcases hc with ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨hm, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩
  · omega
  · omega
  · omega
  · exact ⟨hm, by omega⟩
  · exact ⟨hm, by omega⟩

/-- For a column with seven visits every first single pass is at offset three, and the north side is used exactly at the
offsets four to ten. The last offset is excluded by the parity of the counter, the first four by the first single pass. -/
private theorem seven_core (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) (h7 : visitTotal u v (i,0) = 7)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) :
    ρ = 3 ∧ ∀ k : Nat, k < 12 → ind u k ⟨(i,0),Side.north⟩ = if 4 ≤ k ∧ k ≤ 10 then 1 else 0 := by
  have hle := Nat.le_of_lt huv
  obtain ⟨hm, hodd⟩ := seven_mask u v hu hv huv h12 h i hi hne h7
  have h3 := firstSinglePass_three_le u v ρ hu hv h hρ
  have hz : ∀ k, k ≤ ρ → ind u k ⟨(i,0),Side.north⟩ = 0 := by
    intro k hk
    by_cases hkρ : k = ρ
    · rw [hkρ]; exact north_off_at_rho u v hu hv h ρ hρ i hm
    · have h0 : vis u k (i,0) = 0 := zero_below u v ρ hu hv h hρ k (by omega) (i,0) hm
      have h1 := ind_ns u k (i,0)
      omega
  have hN := even_total_north u v i hi hne
  have hsum : edgeWeight u v ⟨(i,0),Side.north⟩ = indSum u ⟨(i,0),Side.north⟩ 12 := by
    rw [edgeWeight_eq u v hle, show v - u = 12 by omega]
  have hexp : indSum u ⟨(i,0),Side.north⟩ 12 =
      0 + ind u 0 ⟨(i,0),Side.north⟩ + ind u 1 ⟨(i,0),Side.north⟩ + ind u 2 ⟨(i,0),Side.north⟩ +
      ind u 3 ⟨(i,0),Side.north⟩ + ind u 4 ⟨(i,0),Side.north⟩ + ind u 5 ⟨(i,0),Side.north⟩ +
      ind u 6 ⟨(i,0),Side.north⟩ + ind u 7 ⟨(i,0),Side.north⟩ + ind u 8 ⟨(i,0),Side.north⟩ +
      ind u 9 ⟨(i,0),Side.north⟩ + ind u 10 ⟨(i,0),Side.north⟩ + ind u 11 ⟨(i,0),Side.north⟩ := rfl
  have hs := even_symbol_north u i hi hne
  have h11 : ind u 11 ⟨(i,0),Side.north⟩ = 0 := by
    have hle1 := ind_le_one u 11 ⟨(i,0),Side.north⟩
    by_cases h1 : ind u 11 ⟨(i,0),Side.north⟩ = 1
    · have hp := countAt_mod_two_on_gamma (u+11) _ ((ind_one_iff u 11 _).mp h1)
      have a1 := countAt_offset u ⟨(i,0),Side.north⟩ 12
      have a2 := count_succ u 11 ⟨(i,0),Side.north⟩
      have a3 : countAt (u+(11+1)) ⟨(i,0),Side.north⟩ = countAt (u+12) ⟨(i,0),Side.north⟩ := rfl
      omega
    · omega
  have z0 := hz 0 (by omega)
  have z1 := hz 1 (by omega)
  have z2 := hz 2 (by omega)
  have z3 := hz 3 h3
  have l4 := ind_le_one u 4 ⟨(i,0),Side.north⟩
  have l5 := ind_le_one u 5 ⟨(i,0),Side.north⟩
  have l6 := ind_le_one u 6 ⟨(i,0),Side.north⟩
  have l7 := ind_le_one u 7 ⟨(i,0),Side.north⟩
  have l8 := ind_le_one u 8 ⟨(i,0),Side.north⟩
  have l9 := ind_le_one u 9 ⟨(i,0),Side.north⟩
  have l10 := ind_le_one u 10 ⟨(i,0),Side.north⟩
  refine ⟨?_, ?_⟩
  · by_cases h4 : 4 ≤ ρ
    · have z4 := hz 4 h4
      omega
    · omega
  · intro k hk
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
      omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- **North timetable for seven visits.** A nonzero even column with seven visits is on the return mask with odd symbol at
`u`. The first single pass is then at offset three, nine laps before `v`, and the column is visited, through its north side,
exactly at the offsets four to ten, once on each of these laps. -/
theorem twelve_lap_seven_north (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0)
    (h7 : visitTotal u v (i,0) = 7) :
    returnMask u v (i,0) ∧ (lapIter u Parity.blank (i,0)).val % 2 = 1 ∧
    FirstSinglePass u v 3 ∧ (∀ ρ, FirstSinglePass u v ρ → ρ = 3 ∧ v = u + ρ + 9) ∧
    ∀ k : Nat, k < 12 →
      (OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.north⟩ ↔ 4 ≤ k ∧ k ≤ 10) ∧
      visitCount (lapIter (u+k) Parity.blank) (i,0) = (if 4 ≤ k ∧ k ≤ 10 then 1 else 0) := by
  obtain ⟨hm, hodd⟩ := seven_mask u v hu hv huv h12 h i hi hne h7
  obtain ⟨ρ, hρ, -⟩ := firstSinglePass_exists u v hu hv huv h
  obtain ⟨h3, hind⟩ := seven_core u v hu hv huv h12 h i hi hne h7 ρ hρ
  refine ⟨hm, hodd, h3 ▸ hρ, fun σ hσ => ?_, fun k hk => ?_⟩
  · have := (seven_core u v hu hv huv h12 h i hi hne h7 σ hσ).1
    exact ⟨this, by omega⟩
  · have hk1 := hind k hk
    have hns : ind u k ⟨(i,0),Side.north⟩ + ind u k ⟨(i,0),Side.south⟩ =
        visitCount (lapIter (u+k) Parity.blank) (i,0) := ind_ns u k (i,0)
    rw [even_south_zero u k i hi hne, Nat.add_zero] at hns
    refine ⟨?_, by rw [← hns, hk1]⟩
    rw [← ind_one_iff, hk1]
    by_cases hc : 4 ≤ k ∧ k ≤ 10 <;> simp [hc]

/-- **Side timetable for seven visits.** Let `p` be east if the symbol of the column at `u` is 1 and west if it is 3. The
side `p` is used at the offsets 4, 7 and 8 and changes label over the window. The opposite side is used at the offsets
5, 6, 9 and 10 and does not change label. -/
theorem twelve_lap_seven_sides (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0)
    (h7 : visitTotal u v (i,0) = 7) :
    ∃ p : Side,
      ((p = Side.east ∧ (lapIter u Parity.blank (i,0)).val = 1) ∨
       (p = Side.west ∧ (lapIter u Parity.blank (i,0)).val = 3)) ∧
      edgeWeight u v ⟨(i,0),p⟩ = 3 ∧ edgeWeight u v ⟨(i,0),p.opposite⟩ = 4 ∧
      labelDifference u v ⟨(i,0),p⟩ = 1 ∧ labelDifference u v ⟨(i,0),p.opposite⟩ = 0 ∧
      ∀ k : Nat, k < 12 →
        (OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),p⟩ ↔ k = 4 ∨ k = 7 ∨ k = 8) ∧
        (OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),p.opposite⟩ ↔
          k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 10) := by
  have hle := Nat.le_of_lt huv
  obtain ⟨ρ, hρ, -⟩ := firstSinglePass_exists u v hu hv huv h
  have hind := (seven_core u v hu hv huv h12 h i hi hne h7 ρ hρ).2
  -- the north counter before each lap of the window
  have hpre : ∀ k, k ≤ 12 → countAt (u+k) ⟨(i,0),Side.north⟩ =
      countAt u ⟨(i,0),Side.north⟩ + min (k-4) 7 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := count_succ u k ⟨(i,0),Side.north⟩
      have h3 := hind k (by omega)
      by_cases hc : 4 ≤ k ∧ k ≤ 10
      · rw [ite_eq_left hc] at h3; omega
      · rw [ite_eq_right hc] at h3; omega
  have hs := even_symbol_north u i hi hne
  -- the horizontal sides lap by lap, from either starting symbol
  have hsides : ∀ k, k < 12 →
      ((lapIter u Parity.blank (i,0)).val = 1 →
        (ind u k ⟨(i,0),Side.east⟩ = 1 ↔ k = 4 ∨ k = 7 ∨ k = 8) ∧
        (ind u k ⟨(i,0),Side.west⟩ = 1 ↔ k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 10)) ∧
      ((lapIter u Parity.blank (i,0)).val = 3 →
        (ind u k ⟨(i,0),Side.west⟩ = 1 ↔ k = 4 ∨ k = 7 ∨ k = 8) ∧
        (ind u k ⟨(i,0),Side.east⟩ = 1 ↔ k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 10)) := by
    intro k hk
    have n0 := hpre k (by omega)
    have n1 := hpre (k+1) (by omega)
    have c0 := even_col_data (u+k) i hi hne
    have c1 := even_col_data (u+(k+1)) i hi hne
    have sE := count_succ u k ⟨(i,0),Side.east⟩
    have sW := count_succ u k ⟨(i,0),Side.west⟩
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
      omega
    generalize ind u k ⟨(i,0),Side.east⟩ = e at *
    generalize ind u k ⟨(i,0),Side.west⟩ = w at *
    generalize countAt (u+k) ⟨(i,0),Side.north⟩ = N at *
    generalize countAt (u+(k+1)) ⟨(i,0),Side.north⟩ = N' at *
    generalize countAt (u+k) ⟨(i,0),Side.east⟩ = E at *
    generalize countAt (u+(k+1)) ⟨(i,0),Side.east⟩ = E' at *
    generalize countAt (u+k) ⟨(i,0),Side.west⟩ = W at *
    generalize countAt (u+(k+1)) ⟨(i,0),Side.west⟩ = W' at *
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun hy => ⟨?_, ?_⟩, fun hy => ⟨?_, ?_⟩⟩ <;> omega
  have lE := label_val hle ⟨(i,0),Side.east⟩
  have lW := label_val hle ⟨(i,0),Side.west⟩
  obtain ⟨-, -, hc⟩ := twelve_lap_even_weights u v hu hv huv h12 h i hi hne
  rcases hc with ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, -, ⟨hy, hE, hW⟩ | ⟨hy, hE, hW⟩⟩
  · omega
  · omega
  · omega
  · refine ⟨Side.east, Or.inl ⟨rfl, hy⟩, hE, hW, Fin.ext ?_, Fin.ext ?_, fun k hk => ?_⟩
    · rw [lE, hE]; rfl
    · show (labelDifference u v ⟨(i,0),Side.west⟩).val = 0
      rw [lW, hW]
    · have hx := (hsides k hk).1 hy
      rw [ind_one_iff, ind_one_iff] at hx
      exact hx
  · refine ⟨Side.west, Or.inr ⟨rfl, hy⟩, hW, hE, Fin.ext ?_, Fin.ext ?_, fun k hk => ?_⟩
    · rw [lW, hW]; rfl
    · show (labelDifference u v ⟨(i,0),Side.east⟩).val = 0
      rw [lE, hE]
    · have hx := (hsides k hk).2 hy
      rw [ind_one_iff, ind_one_iff] at hx
      exact hx

end TurmiteLean.Highways.PlateauTwelveLap
