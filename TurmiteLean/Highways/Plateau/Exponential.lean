import TurmiteLean.Highways.Plateau.Geometry
import TurmiteLean.Highways.EdgeClock

/-!
# Unconditional exponential bounds (new module)

New in the M2 plateau-reduction milestone of 2026-11-25; it is not one of the M5 sources, and it changes no existing
module, definition or theorem statement.

These theorems bound ACTUAL durations and discovery times of the blank four-colour (LLRR) walk and of its eight-colour
(LLLLRRRR) double. They are not the older bounded-representative theorem (`bounded_representative`), which bounds the
time of a representative return through a projection with visited bits and crossing counters.

**Proved here.**
* `zeroGap_lt`: for `m ≥ 1`, `zeroGap m < 2*m*4^m`. In the empty and singleton cases the gap is `0`; in the
  proper-interval case it is the duration between two distinct returns with one stored visited set, bounded by the
  library's `equal_visited_returns_duration_lt` with `footprint m` (duplicate-free, `m` entries) as the presenting list.
* `Z_zero`: `Z 0 = 0`; and `three_Z_lt`: for `n ≥ 1`, `3*Z n < 8*n*4^n`, the division-free form of
  `Z(n) < (8/3)·n·4^n`. At `n = 0` the strict form would read `0 < 0`, which is why `Z 0 = 0` is stated separately.
* `first_hits_le`: for every `n`, including `0`, `H4 (n+1) ≤ H8 (n+1) ≤ 4*n*4^n`.
* `time_lt_area_exp`: for every physical time `t`, `t < 4*A(t)*4^A(t)` with `A(t) = area llrr t`.

**The carrier before a first hit** (in `first_hits_le`). For `n ≥ 1` let `s = H8 (n+1) - 1`, the last time before the
first eight-colour hit of rank `n+1` (it exists: `H8 (n+1) ≥ H4 (n+1) > H4 n`). The carrier is the inclusive
eight-colour footprint `sites word s`. Every time `u ≤ s` lies in it by the definition of the inclusive footprint
(`mem_sites`), and it has exactly `n` cells: before the hit the area is below `n+1`, at the hit it is at least `n+1`,
and one step adds at most one cell. `confined_prefix` gives the strict prefix bound `s < 4*n*4^n`, and
`H8 (n+1) = s + 1` converts it into the non-strict first-hit bound `H8 (n+1) ≤ 4*n*4^n`. At `n = 0` there is no
earlier time: the area is positive at every time, so the first hit of rank one is the time `0`, `H8 1 = 0`, and the
bound reads `0 ≤ 0`; this initial case is handled separately. `H4 (n+1) ≤ H8 (n+1)` comes from
`H8 (n+1) = R (n+1) + H4 (n+1)` (`physical_offset`).

Read through logarithms, `time_lt_area_exp` says that the area grows at least logarithmically in time. That reading is
a mathematical consequence and is not formalised here; no real-analysis dependency is added.

**Inherited, not reproved.** The library's `equal_visited_returns_duration_lt`; the integrated `confined_prefix`,
`physical_offset`, `hit_spec`, `attainable`, `increment`, `mem_sites`, `distinct` and `rank_rises`; and the plateau
geometry of `TurmiteLean.Highways.Plateau.Geometry`.

**Still open.** Every polynomial bound; the bounds here are exponential. No proof in this module evaluates the
trajectory beyond its initial state.
-/

namespace TurmiteLean.Highways.Plateau
open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Footprint PrefixClock
open FourLeftFourRight (word)

/-- Helper (arithmetic): every power of four is positive. -/
theorem four_pow_pos (n : Nat) : 0 < 4 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih (by decide)

/-- For every rank `m ≥ 1`, the zero gap is shorter than `2*m*4^m`. It is `0` when the run of returns is empty or a
single return; otherwise it is the duration between the two end returns, which have one stored visited set presented
by `footprint m`, and the library's `equal_visited_returns_duration_lt` bounds it. -/
theorem zeroGap_lt (m : Nat) (pos : 0 < m) : zeroGap m < 2 * m * 4 ^ m := by
  rcases Nat.lt_or_ge (firstReturn m) (lastReturn m) with proper | flat
  · obtain ⟨_, _, a1, _, hV⟩ := proper_interval m pos proper
    have fpos : 0 < firstReturn m := by
      show 0 < tour (H4 m) + 1
      omega
    have pres := (area_eq_iff_presented m (firstReturn m) pos fpos).mp a1
    have bound := equal_visited_returns_duration_lt (firstReturn m) (lastReturn m) proper hV
      (footprint m) (footprint_nodup m) pres
    rw [footprint_length m pos] at bound
    rw [zeroGap_eq]
    exact bound
  · rw [(zeroGap_eq_zero_iff m).mpr flat]
    exact Nat.mul_pos (Nat.mul_pos (by decide) pos) (four_pow_pos m)

/-- The cumulative zero-gap work of no ranks is zero: `Z 0 = 0` (the base case of the definition of `zeroWork`). -/
theorem Z_zero : Z 0 = 0 := rfl

/-- Helper (arithmetic): `(n+1)*4^(n+1) = 4*(n*4^n) + 4*4^n`. -/
theorem succ_mul_four_pow (n : Nat) : (n+1) * 4 ^ (n+1) = 4 * (n * 4 ^ n) + 4 * 4 ^ n := by
  rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_comm (4 ^ n) 4, Nat.mul_left_comm n 4 (4 ^ n)]

/-- Helper (arithmetic): one step of the summation behind `three_Z_add`. -/
theorem three_Z_step (z g n y x : Nat) (ih : 3 * z + 3 * n ≤ 8 * y) (gap : g < 2 * (4 * y + 4 * x)) :
    3 * (z + g) + 3 * (n + 1) ≤ 8 * (4 * y + 4 * x) := by
  omega

/-- Helper: for every `n`, including `0`, `3*Z n + 3*n ≤ 8*(n*4^n)`, by induction on `n` from `zeroGap_lt` and the
recursion `Z (n+1) = Z n + zeroGap (n+1)`. -/
theorem three_Z_add (n : Nat) : 3 * Z n + 3 * n ≤ 8 * (n * 4 ^ n) := by
  induction n with
  | zero =>
    rw [Z_zero]
    omega
  | succ n ih =>
    have gap := zeroGap_lt (n+1) (Nat.succ_pos n)
    have step : Z (n+1) = Z n + zeroGap (n+1) := by
      show zeroWork 1 n + zeroGap (1 + n) = zeroWork 1 n + zeroGap (n+1)
      rw [Nat.add_comm 1 n]
    rw [Nat.mul_assoc, succ_mul_four_pow] at gap
    rw [step, succ_mul_four_pow]
    exact three_Z_step _ _ _ _ _ ih gap

/-- For every `n ≥ 1`, `3*Z n < 8*n*4^n`: the division-free form of `Z(n) < (8/3)·n·4^n`. The hypothesis `0 < n` is
needed (at `n = 0` both sides are `0`; see `Z_zero`). -/
theorem three_Z_lt (n : Nat) (pos : 0 < n) : 3 * Z n < 8 * n * 4 ^ n := by
  have h := three_Z_add n
  rw [Nat.mul_assoc]
  omega

/-- For every `n`, including `0`, the first hits of rank `n+1` satisfy `H4 (n+1) ≤ H8 (n+1) ≤ 4*n*4^n`. For `n ≥ 1`
the carrier is the inclusive eight-colour footprint at the last time `s = H8 (n+1) - 1` before the hit: every time
`u ≤ s` lies in it by definition, it has exactly `n` cells, `confined_prefix` gives `s < 4*n*4^n`, and
`H8 (n+1) = s + 1` turns this strict prefix bound into the non-strict first-hit bound. At `n = 0` the first hit of rank
one is the time `0` (the area is positive at every time), handled separately. -/
theorem first_hits_le (n : Nat) : H4 (n+1) ≤ H8 (n+1) ∧ H8 (n+1) ≤ 4 * n * 4 ^ n := by
  have offset := (physical_offset (n+1) (Nat.succ_pos n)).2
  have order : H4 (n+1) ≤ H8 (n+1) := by omega
  refine ⟨order, ?_⟩
  rcases Nat.eq_zero_or_pos n with zero | npos
  · subst zero
    have first : H8 (0+1) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      have early := (hit_spec word (0+1) (attainable (0+1)).2).2 0 hpos
      have positive := area_pos word 0
      omega
    rw [first, Nat.mul_zero, Nat.zero_mul]
    exact Nat.le_refl 0
  · have rise := rank_rises n npos
    obtain ⟨s, hs⟩ : ∃ s, s + 1 = H8 (n+1) := ⟨H8 (n+1) - 1, by omega⟩
    have below : area word s < n + 1 :=
      (hit_spec word (n+1) (attainable (n+1)).2).2 s (show s < H8 (n+1) by omega)
    have reached : n + 1 ≤ area word (H8 (n+1)) := (hit_spec word (n+1) (attainable (n+1)).2).1
    have step := increment word s
    rw [hs] at step
    have exactly : area word s = n := by omega
    have bound := confined_prefix s (sites word s) (distinct word s)
      (fun u hu => (mem_sites word s _).mpr ⟨u, hu, rfl⟩)
    change s < 4 * area word s * 4 ^ area word s at bound
    rw [exactly] at bound
    omega

/-- At every physical time `t`, `t < 4*A(t)*4^A(t)` with `A(t) = area llrr t`: the time `t` lies before the first hit
of rank `A(t)+1`, and `first_hits_le` bounds that hit. -/
theorem time_lt_area_exp (t : Nat) : t < 4 * area llrr t * 4 ^ area llrr t := by
  have before : t < H4 (area llrr t + 1) := lt_H4_of_area_lt (Nat.lt_succ_self _)
  have hits := first_hits_le (area llrr t)
  omega

#print axioms four_pow_pos
#print axioms zeroGap_lt
#print axioms Z_zero
#print axioms succ_mul_four_pow
#print axioms three_Z_step
#print axioms three_Z_add
#print axioms three_Z_lt
#print axioms first_hits_le
#print axioms time_lt_area_exp

end TurmiteLean.Highways.Plateau
