import Paired.Mean
/-! Statements about the physical pose trace. In particular, each duration
is the integer length between consecutive returns, almost surely. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Paired
open TurmiteLean.EvenDilation TurmiteLean.Highways Ports
noncomputable section
open Classical

variable {p : Trace} {t n : ℕ} {v : Word} {a : ℕ}

/-- Exact integer duration, expressed in the measurable tail events. -/
def Exact (p : Trace) (k n : ℕ) := ∀ b, p ∈ Gap k b ↔ b < n

theorem Exact.value {k : ℕ} (h : Exact p k n) : duration k p = (n : ℝ≥0∞) := by
  unfold duration
  rw [tsum_eq_sum (s := Finset.range n) (fun b hb =>
    Set.indicator_of_notMem (fun e => hb (Finset.mem_range.mpr ((h b).mp e))) _)]
  calc
    _ = ∑ _b ∈ Finset.range n, (1:ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro b hb
      exact Set.indicator_of_mem ((h b).mpr (Finset.mem_range.mp hb)) _
    _ = _ := by simp

theorem Lap.exact (A : Lap p t n) : Exact (drop t p) 0 n := by
  intro b
  rw [Gap]
  refine ⟨fun h => ?_,fun h i hi le => A.first i hi (by omega)⟩
  by_contra! le
  exact h n A.pos le A.back

theorem Lap.skip (A : Lap p t n) (k b : ℕ) :
    drop t p ∈ Gap (k+1) b ↔ drop (t+n) p ∈ Gap k b := by
  rw [Gap, mem_iUnion]
  have shift (i : ℕ) : drop (i+1) (drop t p) = drop (t+(i+1)) p := by
    funext j; simp only [drop,Nat.add_assoc]
  constructor
  · rintro ⟨i,⟨h,e⟩,z⟩
    have L : Lap p t (i+1) := ⟨A.start,by omega,e,fun j hj lt => h j hj (by omega)⟩
    rw [A.unique L,← shift]
    exact z
  · intro z
    cases n with
    | zero => exact (Nat.lt_irrefl _ A.pos).elim
    | succ i =>
      refine ⟨i,⟨fun j hj le => A.first j hj (by omega),A.back⟩,?_⟩
      change drop (i+1) (drop t p) ∈ Gap k b
      rwa [shift]

theorem exact_of_return (R : Recurrent p) (h : p t = home) (k : ℕ) :
    ∃ n, 0 < n ∧ Exact (drop t p) k n := by
  induction k generalizing t with
  | zero =>
    obtain ⟨n,A⟩ := next_lap R h
    exact ⟨n,A.pos,A.exact⟩
  | succ k ih =>
    obtain ⟨n,A⟩ := next_lap R h
    obtain ⟨m,hm,E⟩ := ih A.back
    exact ⟨m,hm,fun b => (A.skip k b).trans (E b)⟩

theorem start_ae (V : Both v) (ha : a < size v) :
    ∀ᵐ p ∂physicalLaw V a, p 0 = home := by
  rw [physical_eq V ha,law,ae_map_iff (p := fun p => p 0 = home) (poses_measurable V a).aemeasurable
    ((measurable_pi_apply (X := fun _ : ℕ => Position) 0) (measurableSet_singleton home))]
  exact Eventually.of_forall fun _ => rfl

theorem drop_zero (p : Trace) : drop 0 p = p := by funext i; simp [drop]

theorem finite_all (V : Both v) (ha : a < size v) :
    ∀ᵐ p ∂physicalLaw V a, ∀ k, ∃ n : ℕ, 0 < n ∧ duration k p = (n : ℝ≥0∞) := by
  filter_upwards [start_ae V ha,recurrence V a ha] with p h R
  intro k
  obtain ⟨n,hn,E⟩ := exact_of_return R h k
  rw [drop_zero] at E
  exact ⟨n,hn,E.value⟩

/-- Every finite initial block of pairs consists of successive laps sharing
the stated exits. The first return in each Lap is unique. -/
def Pairs (p : Trace) (t : ℕ) : ℕ → Prop
  | 0 => True
  | k+1 => ∃ n m, Lap p t n ∧ Lap p (t+n) m ∧ SamePort p t n m ∧ Pairs p (t+n+m) k

theorem paired_prefix (V : Both v) (x : Tape) (ha : a < size v)
    (R : Recurrent (poses V a x)) (h : poses V a x t = home) {l : Book}
    (Z : Clear l) (K : IsCertificate v (frame V a x t).opening l) (k : ℕ) :
    Pairs (poses V a x) t k := by
  induction k generalizing t l with
  | zero => trivial
  | succ k ih =>
    obtain ⟨n,A⟩ := next_lap R h
    obtain ⟨m,B⟩ := next_lap R A.back
    obtain ⟨r,C,_,L⟩ := lift_lap V x ha A K
    obtain ⟨s,D,H,M⟩ := lift_lap V x ha B L
    obtain ⟨port,clear⟩ := pair_flips Z C D H
    exact ⟨n,m,A,B,port,ih B.back clear M⟩

theorem eq_meas (t : ℕ) (q : Position) : MeasurableSet {p : Trace | p t = q} :=
  (measurable_pi_apply (X := fun _ : ℕ => Position) t) (measurableSet_singleton q)

theorem lap_meas (t n : ℕ) : MeasurableSet {p : Trace | Lap p t n} := by
  by_cases pos : 0 < n
  · have eq : {p : Trace | Lap p t n} =
        {p | p t = home} ∩ {p | p (t+n) = home} ∩ (drop t ⁻¹' Avoid (n-1)) := by
      ext p
      exact ⟨fun h => ⟨⟨h.start,h.back⟩,fun i hi le => h.first i hi (by omega)⟩,
        fun h => ⟨h.1.1,pos,h.1.2,fun i hi lt => h.2 i hi (by omega)⟩⟩
    rw [eq]
    have md : Measurable (drop t) := Measurable.of_eval fun i => measurable_pi_apply _
    exact ((eq_meas _ _).inter (eq_meas _ _)).inter (md (avoid_meas _))
  · rw [show {p : Trace | Lap p t n} = ∅ from Set.eq_empty_of_forall_notMem fun _ h => pos h.pos]
    exact MeasurableSet.empty

theorem port_meas (t n m : ℕ) : MeasurableSet {p : Trace | SamePort p t n m} := by
  simp only [SamePort,Set.ofPred_exists,Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro j
  refine (eq_meas _ _).inter ((eq_meas _ _).inter ?_)
  by_cases h : 2*(j.natAbs+1) ≤ n <;> by_cases z : 2*(j.natAbs+1) ≤ m <;> simp [h,z]

theorem pairs_meas (t k : ℕ) : MeasurableSet {p : Trace | Pairs p t k} := by
  induction k generalizing t with
  | zero => simp [Pairs]
  | succ k ih =>
    simp only [Pairs,Set.ofPred_exists,Set.ofPred_and]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m =>
      (lap_meas _ _).inter ((lap_meas _ _).inter ((port_meas _ _ _).inter (ih _)))

theorem paired_exits (V : Both v) (ha : a < size v) (free : tag v a = none) :
    ∀ᵐ p ∂physicalLaw V a, ∀ k, Pairs p 0 k := by
  apply ae_all_iff.mpr
  intro k
  rw [physical_eq V ha,law,ae_map_iff (poses_measurable V a).aemeasurable (pairs_meas _ _)]
  have R := recurrence V a ha
  rw [physical_eq V ha,law,ae_map_iff (poses_measurable V a).aemeasurable rec_meas] at R
  exact R.mono fun x hx => paired_prefix V x ha hx rfl
    (l := fun _ => 0) ⟨rfl,fun _ => rfl⟩ (zero_key V x free) k

/-- Simultaneous finiteness and matching of the exits, and an infinite
extended expectation for each fixed index. -/
theorem every_lap (V : Both v) (ha : a < size v) (free : tag v a = none) (bal : Balanced v) :
    (∀ᵐ p ∂physicalLaw V a, (∀ k, ∃ n : ℕ, 0 < n ∧ duration k p = (n : ℝ≥0∞)) ∧
      (∀ k, Pairs p 0 k)) ∧
    (∀ k, ∫⁻ p, duration k p ∂physicalLaw V a = ∞) :=
  ⟨(finite_all V ha).and (paired_exits V ha free),all_infinite V ha free bal⟩

end
end TurmiteLean.Redraw.Probability.Paired
