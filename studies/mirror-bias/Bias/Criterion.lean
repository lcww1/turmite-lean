import Bias.MoveNet
import Bias.CylNet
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

theorem avUnit (hp : p ∈ Icc (0:ℝ) 1) {F : Patch → ℝ} (b : ∀ A, F A ≤ 1) :
    av p E F ≤ 1 := by
  rw [← avConst p E 1]
  exact avMono hp fun A _ => b A

theorem stepDecay (hp : p ∈ Icc (0:ℝ) 1) {n : ℕ} {a : ℝ} (z : 0 ≤ a)
    (h : ∀ s x, rising s x → ∃ S : Patch, x ∈ S ∧ toll s p S x = a ∧
      (∀ y ∈ S, taxicab (y-x) < n) ∧
      (∀ c ∈ incident s S, taxicab (otherBank s S c-x) ≤ n))
    (k : ℕ) (s : Rotor) (x y : Cell) (d : k*n ≤ taxicab (y-x)) (E : Patch) :
    av p E (connect s x y) ≤ a^k := by
  induction k generalizing E x with
  | zero => rw [pow_zero];exact avUnit hp fun _ => (bitRange _).2
  | succ k ih =>
    have j : 0 < n := by
      obtain ⟨_,m,_,b,_⟩ := h .right (0,0) (by simp [rising])
      exact lt_of_le_of_lt (Nat.zero_le _) (b _ m)
    have r : x ≠ y := by
      rintro rfl
      simp [taxicab,j.ne'] at d
    by_cases u : rising s x
    · obtain ⟨S,m,t,b,c⟩ := h s x u
      rw [Nat.succ_mul] at d
      have w : y ∉ S := fun i => by have := b y i;omega
      let T := E ∪ incident s S
      refine (avWider hp (connectMono s x y) (show E ⊆ T from Finset.subset_union_left)).trans ?_
      rw [pow_succ',← t]
      refine contraction hp Finset.subset_union_right m w ?_
      intro e o
      rw [t]
      apply ih
      have := c e o
      simp only [taxicab,Prod.fst_sub,Prod.snd_sub] at *
      omega
    · refine le_trans (b:=av p E (fun _ => 0)) (avMono hp ?_) ?_
      · intro A _
        have v : ¬Net s A x y := fun t => u (netValid r t)
        simp [connect,bit,v]
      · rw [avConst];positivity

theorem decayOfDiscount {μ : Measure Rotor} [IsProbabilityMeasure μ]
    (d : Discount (μ.real {s})) :
    ∃ C D : ℝ, 0 < C ∧ 1 < D ∧ ∀ x y : Cell,
      (bondLaw μ).real {g | Joined s g x y} ≤ C / D ^ taxicab (y-x) := by
  have hp : μ.real {s} ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  obtain ⟨n,a,z,u,h⟩ := uniformToll hp.1 hp.2 d
  have j : 0 < n := by
    obtain ⟨_,m,_,b,_⟩ := h .right (0,0) (by simp [rising])
    exact lt_of_le_of_lt (Nat.zero_le _) (b _ m)
  have co : Continuous (fun D : ℝ => a * D^n) := by fun_prop
  have near : ∀ᶠ D in 𝓝[>] (1:ℝ), a*D^n < 1 :=
    (co.tendsto 1 |>.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using u))
  obtain ⟨D,l,g⟩ := ((show ∀ᶠ D : ℝ in 𝓝[>] (1:ℝ), 1 < D from self_mem_nhdsWithin).and near).exists
  have dp : 0 < D := by linarith
  refine ⟨D^n,D,by positivity,l,?_⟩
  intro x y
  let t := taxicab (y-x)
  let k := t/n
  have r : t ≤ n+n*k := by
    have b := Nat.mod_lt t j
    have := Nat.mod_add_div t n
    unfold k;omega
  have q := liftBound (μ:=μ) (s:=s) (pow_nonneg z k)
    (stepDecay hp z h k s x y (Nat.div_mul_le_self t n))
  refine q.trans ((le_div_iff₀ (by positivity)).mpr ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l.le r) (pow_nonneg z k)).trans ?_
  rw [pow_add,pow_mul,mul_left_comm,← mul_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) g.le)

end
end TurmiteLean.Redraw.Probability.Bias
