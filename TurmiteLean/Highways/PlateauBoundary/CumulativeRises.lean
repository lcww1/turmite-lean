import TurmiteLean.Highways.PlateauBoundary.LevelBounds

/-!
# Cumulative level rises on a ray

**Setting.** u < v are odd returns of the blank LLRR history with equal return data. The separation v - u is arbitrary.
Columns are signed physical `Int` coordinates on row zero, and levels are those of `columnLevel`.

**Conventions.** `west = true` is the negative ray and `west = false` the positive ray. Index n is the n-th nonzero even
column on the ray, counted outwards from index 0 at distance two. The first rise is from a fictitious zero to the level at
index 0, not from the level of the origin. Later rises are truncated differences, so a fall contributes nothing and a renewed
rise counts again.

**Definitions.**
* `riseColumn`, `riseLevel`: the column of index n and its level J n.
* `risePrefix`: the sum P n of the rises up to and including index n.
* `riseCrossings`: the number C n of laps that cross row zero at an odd column strictly between the columns of index 0 and n.
  The columns -1 and 1 are excluded.
* `rayRises`: the eventual value R of `risePrefix`, with no coefficient. The fallback 0 is never used under the hypotheses, by
  `ray_rises_stable`.

**Results.** F counts laps whose odd crossing is on the ray at distance at least three from the origin. This excludes ±1.
* `rise_prefix_bound`: 4 P n ≤ C n + 2 J n + 2 J 0.
* `ray_rises_stable`: from some index on, the level is zero and the prefix sum is R.
* `ray_rises_bound`, `two_ray_rises_bound`: 4 R ≤ F + 2 J 0 on each ray, and the sum of the two bounds.
* `ray_rises_tight`: if 4 R = F + 2 J 0, then between any two successive columns the south weight is 2|J n - J (n+1)|.

**Route.** By `adjacent_level_bound` the slack C n + 2 J n + 2 J 0 - 4 P n does not decrease with n, and it is zero at n = 0.
Far enough out J n = 0, P n = R and C n ≤ F. Equality in the ray bound therefore forces equality in every step.

**Scope.** Levels need not be monotone, large columns need not be contiguous, and either ray may carry none. These are
necessary conditions on a pair of returns with equal data. It is not shown that such a pair exists or that equality is
attained. No bound on v - u is drawn here and no stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-! ## Definitions -/

/-- The nonzero even column of index n on a ray, counted outwards from distance two. The ray is negative if `west` is true. -/
def riseColumn (west : Bool) (n : Nat) : Int :=
  if west then -(2 * ((n : Int) + 1)) else 2 * ((n : Int) + 1)

/-- The level of the column of index n on a ray. -/
noncomputable def riseLevel (u v : Nat) (west : Bool) (n : Nat) : Nat :=
  columnLevel u v (riseColumn west n)

/-- The sum of the level rises up to and including index n. The first rise is from zero to the level at index 0. -/
noncomputable def risePrefix (u v : Nat) (west : Bool) : Nat → Nat
  | 0 => riseLevel u v west 0
  | n+1 => risePrefix u v west n + (riseLevel u v west (n+1) - riseLevel u v west n)

/-- The number of laps of [u, v) that cross row zero strictly between the columns of index 0 and n on a ray. -/
noncomputable def riseCrossings (u v : Nat) (west : Bool) (n : Nat) : Nat :=
  if west then crossingsBetween u v (riseColumn west n) (-2)
  else crossingsBetween u v 2 (riseColumn west n)

/-- The total of the level rises on a ray: the eventual value of `risePrefix`, or 0 if there is none. -/
noncomputable def rayRises (u v : Nat) (west : Bool) : Nat := by
  classical
  exact if h : ∃ p : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → risePrefix u v west n = p
    then Classical.choose h else 0

/-! ## Columns and crossings -/

private theorem column_west (n : Nat) : riseColumn true n = -(2 * ((n : Int) + 1)) := rfl

private theorem column_east (n : Nat) : riseColumn false n = 2 * ((n : Int) + 1) := rfl

private theorem crossings_west (u v n : Nat) :
    riseCrossings u v true n = crossingsBetween u v (riseColumn true n) (-2) := rfl

private theorem crossings_east (u v n : Nat) :
    riseCrossings u v false n = crossingsBetween u v 2 (riseColumn false n) := rfl

/-- No lap crosses strictly between a column and itself. -/
private theorem crossings_zero (u v : Nat) (west : Bool) : riseCrossings u v west 0 = 0 := by
  cases west with
  | true =>
    have e := crossings_between_add u v (-2) (-2) (-2) (by decide) (by decide) (by decide)
    have r : riseCrossings u v true 0 = crossingsBetween u v (-2) (-2) := rfl
    omega
  | false =>
    have e := crossings_between_add u v 2 2 2 (by decide) (by decide) (by decide)
    have r : riseCrossings u v false 0 = crossingsBetween u v 2 2 := rfl
    omega

/-- The crossings counted in a prefix are active crossings on the ray. -/
private theorem crossings_le_ray (u v : Nat) (west : Bool) (n : Nat) :
    riseCrossings u v west n ≤ lapTally u (CrossesRay (riseColumn west 0)) (v-u) := by
  cases west with
  | true =>
    have e0 := column_west 0
    exact window_tally_mono u v _ _ fun t _ _ ⟨c, _, _, h2, g⟩ => ⟨c, ⟨by omega, g⟩, by omega⟩
  | false =>
    have e0 := column_east 0
    exact window_tally_mono u v _ _ fun t _ _ ⟨c, _, h1, _, g⟩ => ⟨c, ⟨by omega, g⟩, by omega⟩

/-! ## One step and the slack -/

section Window
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
include hu hv huv h

/-- From index n to n + 1 the crossing count grows by the south weight of the odd column between them. That weight is at least
twice the difference of the two levels. -/
private theorem rise_step (west : Bool) (n : Nat) :
    let S := edgeWeight u v (axisHalfEdge (if west then riseColumn west n - 1 else riseColumn west n + 1))
    riseCrossings u v west (n+1) = riseCrossings u v west n + S ∧
    2 * riseLevel u v west n ≤ 2 * riseLevel u v west (n+1) + S ∧
    2 * riseLevel u v west (n+1) ≤ 2 * riseLevel u v west n + S := by
  have hle := Nat.le_of_lt huv
  cases west with
  | true =>
    show riseCrossings u v true (n+1) = riseCrossings u v true n +
        edgeWeight u v (axisHalfEdge (riseColumn true n - 1)) ∧
      2 * columnLevel u v (riseColumn true n) ≤ 2 * columnLevel u v (riseColumn true (n+1)) +
        edgeWeight u v (axisHalfEdge (riseColumn true n - 1)) ∧
      2 * columnLevel u v (riseColumn true (n+1)) ≤ 2 * columnLevel u v (riseColumn true n) +
        edgeWeight u v (axisHalfEdge (riseColumn true n - 1))
    rw [crossings_west, crossings_west]
    have c0 := column_west n
    have c1 := column_west (n+1)
    generalize riseColumn true n = j at *
    generalize riseColumn true (n+1) = i at *
    have ej : j = i + 2 := by omega
    subst ej
    have hi : i % 2 = 0 := by omega
    have s := crossings_between_add u v i (i+2) (-2) (by omega) (by omega) (by omega)
    have w := crossings_between_adjacent u v hle i hi
    have a := adjacent_level_bound u v hu hv huv h i hi
    rw [show i + 2 - 1 = i + 1 by omega]
    omega
  | false =>
    show riseCrossings u v false (n+1) = riseCrossings u v false n +
        edgeWeight u v (axisHalfEdge (riseColumn false n + 1)) ∧
      2 * columnLevel u v (riseColumn false n) ≤ 2 * columnLevel u v (riseColumn false (n+1)) +
        edgeWeight u v (axisHalfEdge (riseColumn false n + 1)) ∧
      2 * columnLevel u v (riseColumn false (n+1)) ≤ 2 * columnLevel u v (riseColumn false n) +
        edgeWeight u v (axisHalfEdge (riseColumn false n + 1))
    rw [crossings_east, crossings_east]
    have c0 := column_east n
    have c1 := column_east (n+1)
    generalize riseColumn false n = i at *
    generalize riseColumn false (n+1) = j at *
    have ej : j = i + 2 := by omega
    subst ej
    have hi : i % 2 = 0 := by omega
    have s := crossings_between_add u v 2 i (i+2) (by omega) (by omega) hi
    have w := crossings_between_adjacent u v hle i hi
    have a := adjacent_level_bound u v hu hv huv h i hi
    omega

/-- The slack does not decrease between the indices n and n + k. -/
private theorem slack_mono (west : Bool) (n : Nat) : ∀ k : Nat,
    riseCrossings u v west n + 2 * riseLevel u v west n + 4 * risePrefix u v west (n+k) ≤
      riseCrossings u v west (n+k) + 2 * riseLevel u v west (n+k) + 4 * risePrefix u v west n
  | 0 => Nat.le_refl _
  | k+1 => by
    have ih := slack_mono west n k
    have s := rise_step u v hu hv huv h west (n+k)
    have p : risePrefix u v west (n+(k+1)) =
      risePrefix u v west (n+k) + (riseLevel u v west (n+k+1) - riseLevel u v west (n+k)) := rfl
    rw [p, show n + (k+1) = n + k + 1 from rfl]
    omega

omit hu hv h in
/-- Far enough out on a ray every level is zero. -/
private theorem levels_eventually_zero (west : Bool) : ∃ N : Nat, ∀ n : Nat, N ≤ n → riseLevel u v west n = 0 := by
  have key : ∃ N : Nat, ∀ n : Nat, N ≤ n → ¬ LargeColumn u v (riseColumn west n) := by
    by_cases hex : ∃ m : Nat, LargeColumn u v (riseColumn west m)
    · obtain ⟨m, hm⟩ := hex
      cases west with
      | true =>
        have cm := column_west m
        obtain ⟨e, z, ho, he⟩ := (outer_end_exists u v huv _ hm).1 (by omega)
        refine ⟨e.natAbs, fun n hn hl => ?_⟩
        have cn := column_west n
        rcases ho.2 with ⟨-, -, g⟩ | ⟨g, -⟩
        · have := g _ hl
          omega
        · omega
      | false =>
        have cm := column_east m
        obtain ⟨e, z, ho, he⟩ := (outer_end_exists u v huv _ hm).2 (by omega)
        refine ⟨e.natAbs, fun n hn hl => ?_⟩
        have cn := column_east n
        rcases ho.2 with ⟨g, -⟩ | ⟨-, -, g⟩
        · omega
        · have := g _ hl
          omega
    · exact ⟨0, fun n _ hl => hex ⟨n, hl⟩⟩
  obtain ⟨N, hN⟩ := key
  refine ⟨N, fun n hn => ?_⟩
  have hc : riseColumn west n ≠ 0 ∧ riseColumn west n % 2 = 0 := by
    cases west with
    | true => have := column_west n; omega
    | false => have := column_east n; omega
  have : ¬ 7 ≤ edgeWeight u v ⟨(riseColumn west n,0),Side.north⟩ := fun g => hN n hn ⟨hc.1, hc.2, g⟩
  unfold riseLevel columnLevel
  omega

end Window

/-- An eventual value of the prefix sums is `rayRises`. -/
private theorem ray_rises_eq (u v : Nat) (west : Bool) (p N : Nat)
    (hp : ∀ n : Nat, N ≤ n → risePrefix u v west n = p) : rayRises u v west = p := by
  have hex : ∃ p : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → risePrefix u v west n = p := ⟨p, N, hp⟩
  have e : rayRises u v west = Classical.choose hex := by
    unfold rayRises
    exact dite_eq_left hex
  obtain ⟨M, hM⟩ := Classical.choose_spec hex
  rw [e, ← hM (N + M) (by omega), hp (N + M) (by omega)]

/-! ## Results -/

/-- **Prefix bound.** Four times the sum of the rises up to index n is at most the number of crossings strictly between the
columns of index 0 and n, plus twice the levels at both ends. -/
theorem rise_prefix_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (west : Bool) (n : Nat) :
    4 * risePrefix u v west n ≤
      riseCrossings u v west n + 2 * riseLevel u v west n + 2 * riseLevel u v west 0 := by
  have s := slack_mono u v hu hv huv h west 0 n
  have z := crossings_zero u v west
  have p : risePrefix u v west 0 = riseLevel u v west 0 := rfl
  rw [Nat.zero_add] at s
  omega

/-- **Stabilisation.** From some index on, the level is zero and the prefix sum equals `rayRises`. -/
theorem ray_rises_stable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (west : Bool) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      riseLevel u v west n = 0 ∧ risePrefix u v west n = rayRises u v west := by
  have _ := And.intro hu (And.intro hv h)
  obtain ⟨N, hN⟩ := levels_eventually_zero u v huv west
  have const : ∀ k : Nat, risePrefix u v west (N+k) = risePrefix u v west N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have p : risePrefix u v west (N+(k+1)) =
        risePrefix u v west (N+k) + (riseLevel u v west (N+k+1) - riseLevel u v west (N+k)) := rfl
      have z := hN (N+k+1) (by omega)
      omega
  have hp : ∀ n : Nat, N ≤ n → risePrefix u v west n = risePrefix u v west N := by
    intro n hn
    have c := const (n - N)
    rw [show N + (n - N) = n by omega] at c
    exact c
  have e := ray_rises_eq u v west _ N hp
  exact ⟨N, fun n hn => ⟨hN n hn, (hp n hn).trans e.symm⟩⟩

/-- **Ray bound.** Four times the total of the rises on a ray is at most the number of laps with an active crossing on that ray
plus twice the level at distance two. -/
theorem ray_rises_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (west : Bool) :
    4 * rayRises u v west ≤
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 2 * riseLevel u v west 0 := by
  obtain ⟨N, hN⟩ := ray_rises_stable u v hu hv huv h west
  have s := hN N (Nat.le_refl N)
  have b := rise_prefix_bound u v hu hv huv h west N
  have c := crossings_le_ray u v west N
  omega

/-- **Equality.** If the ray bound is an equality, then for every n the south weight of the odd column between the columns of
index n and n + 1 is twice the difference of their levels. In particular it is zero if the two levels are equal. -/
theorem ray_rises_tight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (west : Bool)
    (heq : 4 * rayRises u v west =
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 2 * riseLevel u v west 0)
    (n : Nat) :
    edgeWeight u v (axisHalfEdge (if west then riseColumn west n - 1 else riseColumn west n + 1)) =
      2 * ((riseLevel u v west (n+1) - riseLevel u v west n) +
           (riseLevel u v west n - riseLevel u v west (n+1))) := by
  obtain ⟨N, hN⟩ := ray_rises_stable u v hu hv huv h west
  have e := hN (n+1+N) (by omega)
  have c := crossings_le_ray u v west (n+1+N)
  have tail := slack_mono u v hu hv huv h west (n+1) N
  have head := rise_prefix_bound u v hu hv huv h west n
  have s := rise_step u v hu hv huv h west n
  have p : risePrefix u v west (n+1) =
    risePrefix u v west n + (riseLevel u v west (n+1) - riseLevel u v west n) := rfl
  omega

/-- **Both rays.** The sum of the two ray bounds, with the columns at distance two written out. -/
theorem two_ray_rises_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    4 * (rayRises u v true + rayRises u v false) ≤
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
      2 * (columnLevel u v (-2) + columnLevel u v 2) := by
  have w : 4 * rayRises u v true ≤ lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) :=
    ray_rises_bound u v hu hv huv h true
  have e : 4 * rayRises u v false ≤ lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 :=
    ray_rises_bound u v hu hv huv h false
  omega

end TurmiteLean.Highways.PlateauBoundary
