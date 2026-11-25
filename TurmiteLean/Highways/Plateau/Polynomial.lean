import TurmiteLean.Highways.Plateau.Geometry
import TurmiteLean.Highways.EdgeClock

/-!
# The polynomial reduction (new module)

New in the M2 plateau-reduction milestone of 2026-11-25; it is not one of the M5 sources, and it changes no existing
module, definition or theorem statement. It does not import `TurmiteLean.Highways.Plateau.Exponential`: the reduction
does not use the exponential bounds.

**The four predicates are OPEN properties.** `EqualVisitedBound q`, `GapBound q`, `ZeroWorkBound p` and
`TimeAreaBound p` are stated transparently, each as the existence of a positive natural constant with a bound at every
argument. None of them is proved or refuted here, and nothing in this module asserts that one of them holds. The module
proves reductions between them:

| theorem | from | to | constant | exponent |
|---|---|---|---|---|
| `gap_of_equalVisited` | equal-visited bound | gap bound | same `C` | same `q` |
| `equalVisited_of_gap` | gap bound | equal-visited bound | same `C` | same `q` |
| `zeroWork_of_gap` | gap bound | zero-work bound | same `C` | `q` becomes `q+1` |
| `gap_of_zeroWork` | zero-work bound | gap bound | same `B` | same `p` |
| `timeArea_of_zeroWork` | zero-work bound, `p ≥ 1` | time–area bound | `2*B+2` | same `p` |
| `zeroWork_of_timeArea` | time–area bound | zero-work bound | same `K` | same `p` |

The exponent changes in one place: a bound `C*m^q` on every plateau gives the cumulative bound `C*n^(q+1)` by
summation over the `n` ranks (`zeroWork_of_gap`), while a cumulative bound bounds each single gap with the same
exponent (`gap_of_zeroWork`). Absorbing the linear term `2n` of the crossing clock (`sharp_zero_area`) into `n^p` needs
`p ≥ 1` (`timeArea_of_zeroWork`); the converse direction needs no condition on `p`. Hence, as predicates:
`EqualVisitedBound q ↔ GapBound q`, `GapBound q → ZeroWorkBound (q+1)` and `ZeroWorkBound p → GapBound p` for every
exponent (the commission asks for exponents at least one; the proofs need no such hypothesis, so the stronger
statements are given), and `ZeroWorkBound p ↔ TimeAreaBound p` for `p ≥ 1`. The three existential properties
`∃ q ≥ 1, EqualVisitedBound q`, `∃ p ≥ 1, ZeroWorkBound p` and `∃ p ≥ 1, TimeAreaBound p` are therefore equivalent
(`polynomial_bounds_equivalent`). This is an existential equivalence over the exponents; it does not preserve the
exponent of the plateau-duration bound.

`TimeAreaBound p` is a positive-power lower bound on the visited area (`t ≤ K*A(t)^p` at every time `t`). It is not an
exact growth law, not a two-sided Θ statement, and not the conjectured 7/12 exponent.

**Inherited, not reproved.** The plateau geometry of `TurmiteLean.Highways.Plateau.Geometry`; the integrated
`sharp_zero_area`, `discoveries_plus_zero`, `hit_spec` and `attainable`; the recursion of `zeroWork`.

**Still open.** Each of the four predicates, at every exponent; determination on R is not addressed either. No proof in
this module evaluates the trajectory beyond its initial state.
-/

namespace TurmiteLean.Highways.Plateau
open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Footprint PrefixClock

/-- `EqualVisitedBound q`: there is a constant `C > 0` such that any two returns `i < j` with equal stored visited sets
are at most `C*D.length^q` steps apart, for every duplicate-free list `D` presenting their visited set. An OPEN
property: it is neither proved nor refuted here. -/
def EqualVisitedBound (q : Nat) : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ i j : Nat, i < j →
    visitedIter i Parity.blank emptyVisited = visitedIter j Parity.blank emptyVisited →
    ∀ D : List Cell, D.Nodup → (∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ D) →
      T j - T i ≤ C * D.length ^ q
/-- `GapBound q`: there is a constant `C > 0` with `zeroGap m ≤ C*m^q` for every rank `m ≥ 1`. An OPEN property. -/
def GapBound (q : Nat) : Prop := ∃ C : Nat, 0 < C ∧ ∀ m : Nat, 1 ≤ m → zeroGap m ≤ C * m ^ q
/-- `ZeroWorkBound p`: there is a constant `B > 0` with `Z n ≤ B*n^p` for every `n`. An OPEN property. -/
def ZeroWorkBound (p : Nat) : Prop := ∃ B : Nat, 0 < B ∧ ∀ n : Nat, Z n ≤ B * n ^ p
/-- `TimeAreaBound p`: there is a constant `K > 0` with `t ≤ K*A(t)^p` at every time `t`, `A(t) = area llrr t`. A
positive-power lower bound on the visited area, not an exact growth law, not a two-sided Θ statement and not the
conjectured 7/12 exponent. An OPEN property. -/
def TimeAreaBound (p : Nat) : Prop := ∃ K : Nat, 0 < K ∧ ∀ t : Nat, t ≤ K * area llrr t ^ p

/-! ## Helpers -/

/-- Helper: the recursion of the cumulative work, `Z (n+1) = Z n + zeroGap (n+1)` (the definition of `zeroWork`
unfolded at a variable index). -/
theorem Z_succ (n : Nat) : Z (n+1) = Z n + zeroGap (n+1) := by
  show zeroWork 1 n + zeroGap (1 + n) = zeroWork 1 n + zeroGap (n+1)
  rw [Nat.add_comm 1 n]

/-- Helper: the zero gap of a rank `m ≥ 1` is at most the cumulative work `Z m`, of which it is the last term. -/
theorem gap_le_Z (m : Nat) (pos : 1 ≤ m) : zeroGap m ≤ Z m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Z_succ]
  exact Nat.le_add_left _ _

/-- Helper (arithmetic): `(n+1)^(q+1) = (n+1)^q*n + (n+1)^q`. -/
theorem succ_pow_succ (n q : Nat) : (n+1) ^ (q+1) = (n+1) ^ q * n + (n+1) ^ q := by
  rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]

/-- Helper (arithmetic): one summation step of `zeroWork_of_gap`. -/
theorem zeroWork_sum_step (z g C a b n : Nat) (ih : z ≤ C * (b * n)) (gap : g ≤ C * a) (hb : b ≤ a) :
    z + g ≤ C * (a * n + a) := by
  have h1 : C * (b * n) ≤ C * (a * n) := Nat.mul_le_mul_left C (Nat.mul_le_mul_right n hb)
  rw [Nat.mul_add]
  omega

/-- Helper (arithmetic): absorbing the linear term, for `timeArea_of_zeroWork`. -/
theorem absorb_linear_term (t z n B P : Nat) (ht : t < 2 * z + 2 * n) (hz : z ≤ B * P) (hn : n ≤ P) :
    t ≤ (2 * B + 2) * P := by
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Helper: for `p ≥ 1` the area is at most its `p`-th power (the area is positive at every time). -/
theorem area_le_pow (t p : Nat) (hp : 1 ≤ p) : area llrr t ≤ area llrr t ^ p := by
  have one : area llrr t ^ 1 = area llrr t := Nat.pow_one _
  calc area llrr t = area llrr t ^ 1 := one.symm
    _ ≤ area llrr t ^ p := Nat.pow_le_pow_right (area_pos llrr t) hp

/-! ## Explicit-constant forms -/

/-- From an equal-visited bound with constant `C` and exponent `q` to a gap bound with the same `C` and `q`: in the
proper-interval case the two end returns of the run are an equal-visited pair presented by `footprint m` (`m`
entries); otherwise the gap is `0`. -/
theorem gap_of_equalVisited (q C : Nat)
    (h : ∀ i j : Nat, i < j →
      visitedIter i Parity.blank emptyVisited = visitedIter j Parity.blank emptyVisited →
      ∀ D : List Cell, D.Nodup → (∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ D) →
        T j - T i ≤ C * D.length ^ q) :
    ∀ m : Nat, 1 ≤ m → zeroGap m ≤ C * m ^ q := by
  intro m hm
  have pos : 0 < m := by omega
  rcases Nat.lt_or_ge (firstReturn m) (lastReturn m) with proper | flat
  · obtain ⟨_, _, a1, _, hV⟩ := proper_interval m pos proper
    have fpos : 0 < firstReturn m := by
      show 0 < tour (H4 m) + 1
      omega
    have pres := (area_eq_iff_presented m (firstReturn m) pos fpos).mp a1
    have bound := h (firstReturn m) (lastReturn m) proper hV (footprint m) (footprint_nodup m) pres
    rw [footprint_length m pos] at bound
    rw [zeroGap_eq]
    exact bound
  · rw [(zeroGap_eq_zero_iff m).mpr flat]
    exact Nat.zero_le _

/-- From a gap bound with constant `C` and exponent `q` to an equal-visited bound with the same `C` and `q`: an
equal-visited pair lies in the run of the rank `m = area llrr (T i)`, its duration is at most `zeroGap m`, and every
duplicate-free list presenting its visited set has length `m`. -/
theorem equalVisited_of_gap (q C : Nat) (h : ∀ m : Nat, 1 ≤ m → zeroGap m ≤ C * m ^ q) :
    ∀ i j : Nat, i < j →
      visitedIter i Parity.blank emptyVisited = visitedIter j Parity.blank emptyVisited →
      ∀ D : List Cell, D.Nodup → (∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ D) →
        T j - T i ≤ C * D.length ^ q := by
  intro i j hij hV D nd pres
  obtain ⟨m, hm, ipos, mpos, _, _, _, _, _, _, _, dur⟩ := equal_visited_same_plateau i j hij hV
  have len : D.length = m := (presenting_length i ipos D nd pres).trans hm.symm
  rw [len]
  exact Nat.le_trans dur (h m mpos)

/-- From a gap bound with constant `C` and exponent `q` to a zero-work bound with the same `C` and exponent `q+1`, by
summation of the gaps of the ranks `1, …, n`: the exponent rises by one. -/
theorem zeroWork_of_gap (q C : Nat) (h : ∀ m : Nat, 1 ≤ m → zeroGap m ≤ C * m ^ q) :
    ∀ n : Nat, Z n ≤ C * n ^ (q+1) := by
  intro n
  induction n with
  | zero =>
    have z0 : Z 0 = 0 := rfl
    rw [z0]
    exact Nat.zero_le _
  | succ n ih =>
    have gap := h (n+1) (by omega)
    rw [Nat.pow_succ] at ih
    rw [Z_succ, succ_pow_succ]
    exact zeroWork_sum_step _ _ _ _ _ _ ih gap (Nat.pow_le_pow_left (Nat.le_succ n) q)

/-- From a zero-work bound with constant `B` and exponent `p` to a gap bound with the same `B` and `p`: a single gap is
at most the cumulative work. -/
theorem gap_of_zeroWork (p B : Nat) (h : ∀ n : Nat, Z n ≤ B * n ^ p) :
    ∀ m : Nat, 1 ≤ m → zeroGap m ≤ B * m ^ p :=
  fun m hm => Nat.le_trans (gap_le_Z m hm) (h m)

/-- From a zero-work bound with constant `B` and exponent `p ≥ 1` to a time–area bound with constant `2*B+2` and the
same `p`: `t < 2*Z n + 2*n` with `n = A(t)` (`sharp_zero_area`), and `p ≥ 1` absorbs the linear term `2*n` into
`2*n^p`. -/
theorem timeArea_of_zeroWork (p B : Nat) (hp : 1 ≤ p) (h : ∀ n : Nat, Z n ≤ B * n ^ p) :
    ∀ t : Nat, t ≤ (2*B+2) * area llrr t ^ p := by
  intro t
  have ht : t < 2 * Z (area llrr t) + 2 * area llrr t := (EdgeClock.sharp_zero_area t).1
  exact absorb_linear_term t (Z (area llrr t)) (area llrr t) B (area llrr t ^ p) ht (h _) (area_le_pow t p hp)

/-- From a time–area bound with constant `K` and exponent `p` to a zero-work bound with the same `K` and `p`: the last
time `s` before the first hit of rank `n+1` has area at most `n`, and `Z n + n ≤ H4 (n+1) = s + 1`
(`discoveries_plus_zero`). No condition on `p` is needed. -/
theorem zeroWork_of_timeArea (p K : Nat) (h : ∀ t : Nat, t ≤ K * area llrr t ^ p) :
    ∀ n : Nat, Z n ≤ K * n ^ p := by
  intro n
  rcases Nat.eq_zero_or_pos n with zero | npos
  · subst zero
    have z0 : Z 0 = 0 := rfl
    rw [z0]
    exact Nat.zero_le _
  · have count := discoveries_plus_zero n
    obtain ⟨s, hs⟩ : ∃ s, s + 1 = H4 (n+1) := ⟨H4 (n+1) - 1, by omega⟩
    have below : area llrr s < n + 1 :=
      (hit_spec llrr (n+1) (attainable (n+1)).1).2 s (show s < H4 (n+1) by omega)
    have monoPow : K * area llrr s ^ p ≤ K * n ^ p :=
      Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.le_of_lt_succ below) p)
    have atS := h s
    omega

/-! ## The predicate forms -/

/-- For every exponent `q`: `EqualVisitedBound q ↔ GapBound q` (same constant both ways). -/
theorem equalVisitedBound_iff_gapBound (q : Nat) : EqualVisitedBound q ↔ GapBound q := by
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, gap_of_equalVisited q C h⟩
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, equalVisited_of_gap q C h⟩

/-- For every exponent `q`: `GapBound q → ZeroWorkBound (q+1)` (same constant; the exponent rises by one). -/
theorem gapBound_imp_zeroWorkBound (q : Nat) : GapBound q → ZeroWorkBound (q+1) := by
  rintro ⟨C, hC, h⟩
  exact ⟨C, hC, zeroWork_of_gap q C h⟩

/-- For every exponent `p`: `ZeroWorkBound p → GapBound p` (same constant, same exponent). -/
theorem zeroWorkBound_imp_gapBound (p : Nat) : ZeroWorkBound p → GapBound p := by
  rintro ⟨B, hB, h⟩
  exact ⟨B, hB, gap_of_zeroWork p B h⟩

/-- For every exponent `p ≥ 1`: `ZeroWorkBound p ↔ TimeAreaBound p` (constant `2*B+2` one way, the same constant the
other way; the same exponent). -/
theorem zeroWorkBound_iff_timeAreaBound (p : Nat) (hp : 1 ≤ p) : ZeroWorkBound p ↔ TimeAreaBound p := by
  constructor
  · rintro ⟨B, _, h⟩
    exact ⟨2*B+2, by omega, timeArea_of_zeroWork p B hp h⟩
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK, zeroWork_of_timeArea p K h⟩

/-- Over exponents at least one, the three existential properties `∃ q ≥ 1, EqualVisitedBound q`,
`∃ p ≥ 1, ZeroWorkBound p` and `∃ p ≥ 1, TimeAreaBound p` are equivalent. The equivalence is existential: an
equal-visited exponent `q` gives the zero-work exponent `q+1`. None of the three properties is asserted. -/
theorem polynomial_bounds_equivalent :
    ((∃ q : Nat, 1 ≤ q ∧ EqualVisitedBound q) ↔ (∃ p : Nat, 1 ≤ p ∧ ZeroWorkBound p)) ∧
    ((∃ p : Nat, 1 ≤ p ∧ ZeroWorkBound p) ↔ (∃ p : Nat, 1 ≤ p ∧ TimeAreaBound p)) ∧
    ((∃ q : Nat, 1 ≤ q ∧ EqualVisitedBound q) ↔ (∃ p : Nat, 1 ≤ p ∧ TimeAreaBound p)) := by
  have evZw : (∃ q : Nat, 1 ≤ q ∧ EqualVisitedBound q) ↔ (∃ p : Nat, 1 ≤ p ∧ ZeroWorkBound p) := by
    constructor
    · rintro ⟨q, hq, h⟩
      exact ⟨q+1, by omega, gapBound_imp_zeroWorkBound q ((equalVisitedBound_iff_gapBound q).mp h)⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, (equalVisitedBound_iff_gapBound p).mpr (zeroWorkBound_imp_gapBound p h)⟩
  have zwTa : (∃ p : Nat, 1 ≤ p ∧ ZeroWorkBound p) ↔ (∃ p : Nat, 1 ≤ p ∧ TimeAreaBound p) := by
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, (zeroWorkBound_iff_timeAreaBound p hp).mp h⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, (zeroWorkBound_iff_timeAreaBound p hp).mpr h⟩
  exact ⟨evZw, zwTa, evZw.trans zwTa⟩

#print axioms Z_succ
#print axioms gap_le_Z
#print axioms succ_pow_succ
#print axioms zeroWork_sum_step
#print axioms absorb_linear_term
#print axioms area_le_pow
#print axioms gap_of_equalVisited
#print axioms equalVisited_of_gap
#print axioms zeroWork_of_gap
#print axioms gap_of_zeroWork
#print axioms timeArea_of_zeroWork
#print axioms zeroWork_of_timeArea
#print axioms equalVisitedBound_iff_gapBound
#print axioms gapBound_imp_zeroWorkBound
#print axioms zeroWorkBound_imp_gapBound
#print axioms zeroWorkBound_iff_timeAreaBound
#print axioms polynomial_bounds_equivalent

end TurmiteLean.Highways.Plateau
