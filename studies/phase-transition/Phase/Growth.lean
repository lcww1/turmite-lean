import Phase.Field
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


variable {X : Mask}

theorem contains (h : Stored s 0 X A) (g : Tiles) (p : board X g ∈ fits X) :
    ∀ b ∈ addArc s A (board X g), ∃ a ∈ A, Joined s g a b := by
  let r := board X g
  intro b hb
  rcases Finset.mem_union.mp hb with k|k
  · exact ⟨_,k,.here⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp k
  refine Bias.reached (j:=j) (f:=r) (A:=(A : Set Cell)) (seedHome h) ?_
  intro n _ _ q t
  apply afterCorner (s:=s) (A:=A) r (proper_follow r n)
  let c := (path r n).1
  change r c = s at q
  change g c ≠ s at t
  by_cases l : pinned c X
  · apply h.2
    rw [← q]
    exact pinFits p l
  have a : r c = g c := by
    unfold pinned at l
    simp [r,Bias.board,force,weave,l]
  exact (t (a.symm.trans q)).elim

def over (s : Rotor) (d : ℕ) (X : Mask) (A : Patch) (g : Tiles) :=
  (addArc s A (board X g)).card - d*A.card

theorem overM (s d X A) : Measurable (over s d X A) :=
  (measurable_of_countable fun B : Patch => B.card - d*A.card).comp (updateM s A X)

theorem excess (V : Both v) (a : chance v s < 1/2) :
    ∃ (d : ℕ) (t : ℝ), 1 ≤ d ∧ 1 < t ∧ ∀ X A, AnyKey v X → Stored s 0 X A →
      (∫⁻ g, ENNReal.ofReal (t ^ over s d X A g) ∂plane v) ≤ 2 := by
  obtain ⟨r,t,l,j,b⟩ := volume (mass v) s a
  obtain ⟨m,u⟩ := pow_unbounded_of_one_lt r j
  let d := m+1
  have y : r ≤ t^d := u.le.trans (pow_le_pow_right₀ j.le (Nat.le_succ m))
  refine ⟨d,t,Nat.succ_pos _,j,?_⟩
  intro X A k h
  have z : 0 < t := by linarith
  let D := t^(d*A.card)
  have e : 0 < D := by unfold D; positivity
  have ub : r^A.card ≤ D := by
    unfold D;rw [pow_mul];exact pow_le_pow_left₀ (by linarith) y _
  have good (g : Tiles) (p : board X g ∈ fits X) :
      ENNReal.ofReal (t ^ over s d X A g) ≤
      1 + ENNReal.ofReal D⁻¹ * sizeBound s A t g := by
    let B := addArc s A (board X g)
    by_cases c : B.card ≤ d*A.card
    · rw [over,Nat.sub_eq_zero_of_le c,pow_zero,ENNReal.ofReal_one];exact le_self_add
    have u : t ^ over s d X A g = D⁻¹ * t^B.card := by
      rw [← div_eq_inv_mul]
      apply (eq_div_iff e.ne').mpr
      unfold D over; rw [← pow_add,Nat.sub_add_cancel (le_of_not_ge c)]
    rw [u,ENNReal.ofReal_mul (inv_nonneg.mpr e.le)]
    exact le_add_left (mul_le_mul_right (covered j (contains h g p)) _)
  calc
    _ ≤ ∫⁻ g, 1 + ENNReal.ofReal D⁻¹ * sizeBound s A t g ∂plane v :=
      lintegral_mono_ae ((actualLap V k).2.mono fun g i => good g i.1.1)
    _ = 1 + ENNReal.ofReal D⁻¹ * (∫⁻ g, sizeBound s A t g ∂plane v) := by
      rw [lintegral_add_left measurable_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp
    _ ≤ 1 + ENNReal.ofReal D⁻¹ * ENNReal.ofReal D :=
      add_le_add le_rfl (mul_le_mul_right ((b A).trans (ENNReal.ofReal_le_ofReal ub)) _)
    _ = 2 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr e.le),inv_mul_cancel₀ e.ne',ENNReal.ofReal_one]
      norm_num

end
end TurmiteLean.Redraw.Probability.Phase
