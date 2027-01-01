import Bias.Trap
import Bias.Separate
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {p q : ℝ} {E T A B S U : Patch} {s : Rotor} {x y z u w c e : Cell}
variable {m n : ℕ} {i j : ℤ} {a b d : Cell}

theorem copySeed (hp : p ∈ Icc (0:ℝ) 1) (s : Rotor) (S : Patch)
    {ε : ℝ} (e : 0 < ε) :
    ∃ W T : Patch, ∀ U, failure s p W U ≤ failure s p S T ^ 2 + 2*ε := by
  let F := failure s p S
  have b : BddAbove (Set.range F) := ⟨1,by rintro _ ⟨U,rfl⟩;exact (failureRange hp s S U).2⟩
  obtain ⟨_,⟨T,rfl⟩,j⟩ := exists_lt_of_lt_csSup (Set.range_nonempty F)
    (sub_lt_self (sSup (Set.range F)) e)
  have z (U) : failure s p S U ≤ failure s p S T + ε := by
    have := le_csSup b (Set.mem_range_self U)
    change F U ≤ F T + ε
    linarith
  obtain ⟨r,d⟩ := separateCopies s (incident s T)
  refine ⟨S ∪ S.image r.pt,T,fun U => ?_⟩
  let V := U ∪ (T ∪ T.image r.pt)
  have u : T ⊆ V := Finset.subset_union_left.trans Finset.subset_union_right
  have v : T.image r.pt ⊆ V := Finset.subset_union_right.trans Finset.subset_union_right
  have t : Disjoint (incident s T) (incident s (T.image r.pt)) := by
    rw [(warpNear r T).1];exact d
  refine (failureGrow hp (show U ⊆ V from Finset.subset_union_left)).trans
    ((trapPair hp u v t).trans ?_)
  rw [warpFail,shiftFail]
  linarith [z V,z (V.image r.pt.symm)]

theorem amplifyFailure (hp : p ∈ Icc (0:ℝ) 1) {d : ℝ} (a : 0 < d) (b : d < 1)
    (s : Rotor) (base : ∃ S, ∀ U, failure s p S U ≤ d) {ε : ℝ} (e : 0 < ε) :
    ∃ S, ∀ U, failure s p S U < ε := by
  let r := (1+d)/2
  have j : d < r := by unfold r;linarith
  have z := a.trans j
  have k : r < 1 := by unfold r;linarith
  have key (n : ℕ) : ∃ S, ∀ U, failure s p S U ≤ d*r^n := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      obtain ⟨S,h⟩ := ih
      have pos : 0 < (d*r^n)*(r-d)/2 := by have := sub_pos.mpr j;positivity
      obtain ⟨W,T,g⟩ := copySeed hp s S pos
      refine ⟨W,fun U => (g U).trans ?_⟩
      have w := mul_le_of_le_one_right a.le (pow_le_one₀ z.le k.le (n:=n))
      have v := mul_le_mul (h T) ((h T).trans w) (failureRange hp s S T).1
        (show 0 ≤ d*r^n by positivity)
      rw [pow_succ r]
      linarith
  obtain ⟨n,t⟩ := exists_pow_lt_of_lt_one e k
  obtain ⟨S,u⟩ := key n
  exact ⟨S,fun U => lt_of_le_of_lt ((u U).trans (mul_le_of_le_one_left
    (pow_nonneg z.le n) b.le)) t⟩

theorem fitSquare (S : Patch) : ∃ n, S ⊆ squareV n := by
  obtain ⟨n,h⟩ := boxBound S 0
  refine ⟨n,fun x a => sqV.mpr ?_⟩
  have := h x a
  simp [taxicab] at this
  omega

theorem highArm (hp : 0 ≤ p) (hq : q ≤ 1) (pq : p < q)
    (bad : ¬ Discount p) (s : Rotor) {ε : ℝ} (e : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ t ∈ Icc q (1:ℝ), ∀ U, failure s t (squareV n) U < ε := by
  let x : Cell := if s = .right then (0,0) else (1,0)
  have r : rising s x := by cases s <;> simp [x,rising]
  have base (U) : failure s q {x} U ≤ 1-(q-p)/2 := by
    have a := sharpArm hp hq pq (s:=s) (U:=U) (x:=x) (Finset.Subset.refl _)
      (fun S m => le_of_not_gt fun j => bad ⟨s,x,S,r,m,j⟩)
    unfold failure
    have t : trapped s {x} U = fun A => bit (¬ farNet s U x A) := by funext A;simp [trapped]
    rw [t,avNot]
    exact sub_le_sub_left a 1
  obtain ⟨S,h⟩ := amplifyFailure ⟨hp.trans pq.le,hq⟩ (d:=1-(q-p)/2)
    (by linarith) (by linarith) s ⟨_,base⟩ e
  obtain ⟨m,w⟩ := fitSquare S
  refine ⟨m,?_⟩
  intro n i t g U
  have u := w.trans (sqGrow i)
  have a : Monotone (fun A : Patch => 1 - trapped s S U A) :=
    fun _ _ l => sub_le_sub_left (trapAnti _ _ _ l) _
  have j := avRises (hp.trans pq.le) g.2 g.1 a (incident s U)
  rw [avSub,avSub,avConst,avConst] at j
  have c := (sub_le_sub_iff_left _).mp j
  exact lt_of_le_of_lt ((avMono ⟨hp.trans (pq.le.trans g.1),g.2⟩ fun A _ =>
    bitLe fun f y l => f y (u l)).trans c) (h U)

end
end TurmiteLean.Redraw.Probability.Bias
