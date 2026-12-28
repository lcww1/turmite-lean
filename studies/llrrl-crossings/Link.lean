import Witness
import Equivalent

/-! Relate the earlier origin tests, the M5 layer criterion and the
landing-square counts. A historical prefix can be centred on a later site. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror Filter Asymptotics

theorem face_reads (d T : ℕ) : H (d+1) T ≤ I d T := by
  classical
  have eq : I d T = ((Finset.range T).filter fun t =>
      d < shell (Window.walk world t).p).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (Window.walk world t).p)
      (t := band d T)]
    · unfold I total
      apply Finset.sum_congr rfl
      intro p hp
      have v := (Finset.mem_filter.mp hp).2
      unfold Window.readsOf
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro t _
      grind
    · intro t ht
      have ht := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht.1, ht.2⟩
  rw [eq]
  unfold H Window.windowTime
  apply Finset.card_le_card
  apply Finset.monotone_filter_right
  intro t _ h
  change d+1 ≤ shell (Window.walk world t).p
  apply (touches (d+1) _).mp
  rcases Window.face_ends (Window.pose_walk pose t) with a | a
  · exact .inl (a ▸ h)
  · exact .inr (a ▸ h)

theorem layer_rich {T d : ℕ} (h : 98 * area T + 7 ≤ H (d+1) T) : rich d T := by
  have := local_time d T
  unfold rich; omega

theorem earlier_crossings {p : Ant.P} {m d t T : ℕ} (le : t ≤ T)
    (far : d+m < Ant.norm p) : A p m t ≤ C d T := by
  refine (shell_le_cut far).trans ?_
  have incl : band d t ⊆ band d T :=
    Finset.filter_subset_filter _ (Finset.image_subset_image (Finset.range_mono le))
  unfold C total
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (f := Window.turnsOf world T) incl)
  apply Finset.sum_le_sum
  intro z _
  unfold Window.turnsOf
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono le))

theorem count_lower {T j n : ℕ} (le : j ≤ n) (g : ∀ i < j, Good i T) : j ≤ count T n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases x : j ≤ n
    · have := ih x
      omega
    have eq : j = n+1 := by omega
    rw [ite_eq_left (g n (by omega))]
    have a : n ≤ count T n := by
      have f : ∀ i ≤ n, i = count T i := by
        intro i hi
        induction i with
        | zero => rfl
        | succ i u =>
          rw [count,ite_eq_left (g i (by omega)), ← u (by omega)]
      exact (f n le_rfl).le
    omega

theorem dense_of_broad (h : Broad) : Density := by
  obtain ⟨k,b,kp,h⟩ := h
  refine ⟨k,b+k,fun t ht => ?_⟩
  by_cases big : b < R t
  · have cnt := count_lower (Nat.div_le_self (R t) k)
      (fun i hi => paid_interior (h t ht big) i hi.le)
    have := Nat.mul_le_mul_left k cnt
    have := Nat.mod_add_div (R t) k
    have := Nat.mod_lt (R t) kp
    omega
  omega

theorem crossing_iff_density : Broad ↔ Density :=
  ⟨dense_of_broad,fun h => broad_of_upper (upper h)⟩

theorem crossing_iff_layers : Broad ↔ Uniform.Frequent 1 :=
  ⟨fun h => Uniform.frequent_of_solid 1
    (Uniform.solid_of_upper 1 (crossing_iff_upper.mp h)),
   fun h => broad_of_upper (Uniform.upper 1 h)⟩

theorem conclusions (h : Often) :
    ((fun T : ℕ => (R T : ℝ)) =Θ[atTop] fun T : ℕ => Real.log T) ∧
    ¬ Highway LLRRL blank ∧ Excursions.DeepRead LLRRL blank := by
  have den := dense_of_broad (broad_of_upper (upper_often h))
  exact ⟨order den, no_highway den, returns den⟩

end TurmiteLean.Highways.PhaseOne
