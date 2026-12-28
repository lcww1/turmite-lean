import Payments

/-!
Extend the LLRRL allocation criterion. A source may be h rings inward
and up to M units can remain uncovered. This combines the direction
constraint with Tim McNamara's enlargement of a cut. Angular distance is
unrestricted. Only the inner-half cuts are tested.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror
open Ant hiding norm box shell step run face
open Window hiding walk

def demand (s : State) (r d : ℕ) : ℤ :=
  ∑ x ∈ exterior d r, max (amount s x) 0

def credit (s : State) (r d : ℕ) : ℤ :=
  ∑ x ∈ exterior d r, max (-amount s x) 0

/-- The transfer inequality is enough. It does not require an actual matching. -/
def Allowance (s : State) (r h M : ℕ) :=
  ∀ d : ℕ, 2*(d+h) < r → demand s r (d+h) ≤ credit s r d + M

/-- An explicit partial matching is one way to certify the inequality.
u is the unused demand. f x y is the amount transferred from y to x. -/
structure PartialPayment (s : State) (r h M : ℕ) (f : P → P → ℕ) (u : P → ℕ) : Prop where
  covers : ∀ x ∈ domain r, max (amount s x) 0 ≤ (∑ y ∈ domain r, (f x y : ℤ)) + u x
  funds : ∀ y ∈ domain r, (∑ x ∈ domain r, (f x y : ℤ)) ≤ max (-amount s y) 0
  direction : ∀ x ∈ domain r, ∀ y ∈ domain r, f x y ≠ 0 →
    min (shell x) ((r+1)/2) ≤ shell y + h
  bound : (∑ x ∈ domain r, u x) ≤ M

theorem sufficient {s : State} {r h M : ℕ} {f : P → P → ℕ} {u : P → ℕ}
    (a : PartialPayment s r h M f u) : Allowance s r h M := by
  intro d hd
  let E := exterior (d+h) r
  let F := exterior d r
  have sub : E ⊆ domain r := Finset.filter_subset _ _
  have sub' : F ⊆ domain r := Finset.filter_subset _ _
  have out (x : P) (hx : x ∈ E) :
      (∑ y ∈ F, (f x y:ℤ)) = ∑ y ∈ domain r, (f x y:ℤ) := by
    refine Finset.sum_subset sub' ?_
    intro y hy no
    have p := Finset.mem_filter.mp hx
    have z : f x y = 0 := by
      by_contra b
      have := a.direction x p.1 y hy b
      apply no
      exact Finset.mem_filter.mpr ⟨hy,by omega⟩
    simp [z]
  have base : demand s r (d+h) ≤ ∑ x ∈ E, ((∑ y ∈ F, (f x y:ℤ)) + u x) := by
    refine Finset.sum_le_sum fun x hx => ?_
    rw [out x hx]
    exact a.covers x (sub hx)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at base
  refine base.trans (add_le_add ?_ ?_)
  · refine Finset.sum_le_sum fun y hy => ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => Int.natCast_nonneg _)).trans
      (a.funds y (sub' hy))
  · exact_mod_cast (Finset.sum_le_sum_of_subset sub).trans a.bound

abbrev stateAt (T : ℕ) := walk LLRRL blank T
def rest (T : ℕ) (x : P) : ℤ :=
  2 * (readsOf world T x : ℤ) - max (-amount (stateAt T) x) 0

theorem rest_pos (T : ℕ) (x : P) : 0 ≤ rest T x := by
  unfold rest amount stateAt
  rw [value_eq]
  omega

theorem ex_sum (d T : ℕ) (g : P → ℕ)
    (zero : ∀ x, x ∉ sitesRead world T → g x = 0) :
    (∑ x ∈ exterior d (R T), (g x:ℤ)) = total g d T := by
  have sub : band d T ⊆ exterior d (R T) := Finset.filter_subset_filter _ (support T)
  unfold total
  rw [Nat.cast_sum]
  symm
  refine Finset.sum_subset sub ?_
  intro x hx no
  have n : x ∉ sitesRead world T := fun h =>
    no (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp hx).2⟩)
  simp [zero x n]

theorem split_reads (d T : ℕ) :
    2 * (I d T:ℤ) = credit (stateAt T) (R T) d + ∑ x ∈ exterior d (R T), rest T x := by
  have u := ex_sum d T (readsOf world T) (fun x n => (not_seen T x n).1)
  unfold I credit rest
  rw [← u, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by omega

theorem split_crosses (d T : ℕ) :
    5 * (C d T:ℤ) = demand (stateAt T) (R T) d + ∑ x ∈ exterior d (R T), rest T x := by
  have u := ex_sum d T (turnsOf world T) (fun x n => (not_seen T x n).2)
  unfold C demand rest
  rw [← u, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold amount stateAt
  rw [value_eq]
  omega

theorem expanded {T h M : ℕ} (a : Allowance (stateAt T) (R T) h M)
    (d : ℕ) (hd : 2*(d+h) < R T) : 5*C (d+h) T ≤ 2*H d T + M := by
  have sub : exterior (d+h) (R T) ⊆ exterior d (R T) :=
    Finset.monotone_filter_right _ fun x _ u => Nat.lt_of_le_of_lt (by omega : d ≤ d+h) u
  have b := Finset.sum_le_sum_of_subset_of_nonneg (f := rest T) sub (fun x _ _ => rest_pos T x)
  have c := a d hd
  have i := I_le d T
  have v := split_crosses (d+h) T
  have w := split_reads d T
  omega

end TurmiteLean.Highways.PhaseOne
