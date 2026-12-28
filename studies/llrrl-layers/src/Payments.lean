import Board

/-!
A single allocation can certify all the cuts of a board simultaneously.
Following McNamara's local matching approach, we constrain the direction
of each payment. The bound only tests a cut in the inner half of the board.
This file does not assume or need any particular length for the transfers.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror Asymptotics
open Ant hiding norm step run face shell box

def domain (r : ℕ) := box (r+1)
def amount (s : State) (x : P) := value (s.symbols (mirror x))

/-- f x y units at y are used to pay demand at x. Each row must cover
its demand. Each column must spend no more than its capacity. -/
structure Allocation (s : State) (r : ℕ) (f : P → P → ℕ) : Prop where
  covers : ∀ x ∈ domain r, max (amount s x) 0 ≤ ∑ y ∈ domain r, (f x y : ℤ)
  funds : ∀ y ∈ domain r, (∑ x ∈ domain r, (f x y : ℤ)) ≤ max (-amount s y) 0
  direction : ∀ x ∈ domain r, ∀ y ∈ domain r, f x y ≠ 0 →
    min (shell x) ((r+1)/2) ≤ shell y

theorem no_import {s : State} {r : ℕ} {f : P → P → ℕ}
    (a : Allocation s r f) (d : ℕ) (h : 2*d < r) (x : P) (hx : x ∈ exterior d r) :
    (∑ y ∈ exterior d r, (f x y : ℤ)) = ∑ y ∈ domain r, (f x y : ℤ) := by
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro y hy ne
  have p := Finset.mem_filter.mp hx
  have z : f x y = 0 := by
    by_contra b
    have := a.direction x p.1 y hy b
    apply ne
    exact Finset.mem_filter.mpr ⟨hy,by omega⟩
  simp [z]

theorem paid_cut {s : State} {r : ℕ} {f : P → P → ℕ}
    (a : Allocation s r f) (d : ℕ) (h : 2*d < r) :
    score s d r ≤ 0 := by
  let E := exterior d r
  have sub : E ⊆ domain r := Finset.filter_subset _ _
  have out : (∑ x ∈ E, max (amount s x) 0) ≤
      ∑ x ∈ E, ∑ y ∈ E, (f x y : ℤ) := by
    refine Finset.sum_le_sum fun x hx => ?_
    exact (a.covers x (sub hx)).trans_eq (no_import a d h x hx).symm
  rw [Finset.sum_comm] at out
  have funds : (∑ x ∈ E, max (amount s x) 0) ≤ ∑ y ∈ E, max (-amount s y) 0 := by
    refine out.trans (Finset.sum_le_sum fun y hy => ?_)
    exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => Int.natCast_nonneg _)).trans
      (a.funds y (sub hy))
  have eq : score s d r = (∑ x ∈ E, max (amount s x) 0) - ∑ y ∈ E, max (-amount s y) 0 := by
    rw [← Finset.sum_sub_distrib]
    change (∑ x ∈ E, amount s x) = _
    exact Finset.sum_congr rfl (fun x _ => by omega)
  exact eq.trans_le (sub_nonpos.mpr funds)

def PaidRecords : Prop :=
  ∀ t, First t → ∃ f, Allocation (walk LLRRL blank t) (R t) f

theorem paid_board (h : PaidRecords) : BoardCriterion := by
  refine ⟨0, fun t ht d hd => ?_⟩
  obtain ⟨f,hf⟩ := h t ht
  have a := paid_cut hf d hd
  unfold snapshot
  omega

theorem paid_conclusion (h : PaidRecords) :
    ((fun T : ℕ => (R T : ℝ)) =Θ[Filter.atTop] fun T : ℕ => Real.log T) ∧
    ¬ Memory.Highway Short.LLRRL blank ∧ Excursions.DeepRead Short.LLRRL blank :=
  board_conclusion (paid_board h)

end TurmiteLean.Highways.PhaseOne
