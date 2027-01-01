import Locks.Limit
import Locks.Energy
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open scoped Topology
variable {v : Word}

theorem separate (s : Finset Mask) {D : Mask}
    (sub : ∀ i ∈ s, i ⊆ D) (u : Mask) {x y : Mask} (a : x ∈ s) (b : y ∈ s)
    (m : u ∈ near x D) (n : u ∈ near y D) : x = y := by
  ext d
  exact ⟨fun h => (n d (sub x a h)).mp ((m d (sub x a h)).mpr h),
    fun h => (m d (sub y b h)).mp ((n d (sub y b h)).mpr h)⟩

theorem lower (_V : Both v) {T : Stat} (h : Fair v T) (s : Finset Mask)
    (g : Mask → ℝ) (b : UnitF g) (a : Mask → ℝ) (pos : ∀ x, 0 ≤ a x)
    (locality : ∀ x, 0 < point T x → ∃ d, ∀ u ∈ near x d, AnyKey v u → a x ≤ g u) :
    ∑ x ∈ s, a x * point T x ≤ T g := by
  let t := s.filter fun x => 0 < point T x
  have eq : ∑ x ∈ s, a x * point T x = ∑ x ∈ t, a x * point T x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi no
    have j : ¬0 < point T i := fun j => no (Finset.mem_filter.mpr ⟨hi,j⟩)
    rw [le_antisymm (le_of_not_gt j) (pb h i ∅).1,mul_zero]
  have ex (x : Mask) : ∃ d, x ∈ t → ∀ u ∈ near x d, AnyKey v u → a x ≤ g u := by
    by_cases i : x ∈ t
    · obtain ⟨d,m⟩ := locality x (Finset.mem_filter.mp i).2
      exact ⟨d,fun _ => m⟩
    · exact ⟨∅, fun j => (i j).elim⟩
  choose d m using ex
  let D := t.biUnion fun x => x ∪ d x
  have sub (x) (i : x ∈ t) : x ∪ d x ⊆ D := fun _ j => Finset.mem_biUnion.mpr ⟨x,i,j⟩
  rw [eq]
  refine (Finset.sum_le_sum (s := t) (fun x _ => mul_le_mul_of_nonneg_left
    (pb h x D).2 (pos x))).trans ?_
  have j := h.2 Mask t (fun x => cp x D) a g g 0 1 (fun i => cp01 i D) b b
  simp only [zero_mul,add_zero,one_mul] at j
  apply j
  intro u k
  by_cases l : ∃ x ∈ t, u ∈ near x D
  · obtain ⟨x,i,r⟩ := l
    rw [Finset.sum_eq_single_of_mem x i]
    · simpa [cp,r] using m x i u (shrink (Finset.subset_union_right.trans (sub x i)) r) k
    · intro y iy ne
      have e : u ∉ near y D := fun z => ne
        (separate t (fun i l => Finset.subset_union_left.trans (sub i l)) u iy i z r)
      simp [cp,e]
  · rw [Finset.sum_eq_zero (fun i hi => by
      have e : u ∉ near i D := fun z => l ⟨i,hi,z⟩
      simp [cp,e])]
    exact (b u).1

theorem invariantAtoms (V : Both v) {T : Stat} (h : Fair v T) (I : flat V T) :
    Stable v (fun x => ENNReal.ofReal (point T x)) := by
  constructor
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    have b : UnitF (fun _ => 1) := by intro; simp
    have j := lower V h s _ b (fun _ => 1) (by simp) (fun _ _ => ⟨∅,by simp⟩)
    simp only [one_mul] at j
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (pb h i ∅).1)]
    exact ENNReal.ofReal_le_one.mpr (j.trans (h.1 _ b).2)
  intro y
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have fin (x : Mask) : kernel v x y ≠ ∞ := by rw [← atom V];exact measure_ne_top _ _
  let r := fun x => (kernel v x y).toReal
  let A := ∑ x ∈ s, r x * point T x
  have j (t : ℝ) (p : 0 ≤ t) (lt : t < 1) : t*A ≤ point T y := by
    apply le_ciInf
    intro d
    unfold A
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc]
    refine le_trans ?_ (I y d)
    apply lower V h s _ (upP V (cp01 y d)) (fun x => t*r x)
      (fun _ => mul_nonneg p ENNReal.toReal_nonneg)
    intro x px
    by_cases e : kernel v x y = 0
    · exact ⟨∅,fun u _ _ => by simpa [r,e] using (upP V (cp01 y d) u).1⟩
    have m : ENNReal.ofReal (t*r x) < kernel v x y :=
      (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg p ENNReal.toReal_nonneg) (fin x)).mpr (mul_lt_of_lt_one_left
        (ENNReal.toReal_pos e (fin x)) lt)
    obtain ⟨B,M⟩ := local_prob V (supported h px).2 y _ m
    refine ⟨B ∪ d,fun u hu ku => ?_⟩
    let z := u ∆ (x ∆ y)
    have hz : z ∈ near y d := by
      intro i hi
      have := hu i (Finset.mem_union_right _ hi)
      simp only [z,Finset.mem_symmDiff]
      tauto
    have le := M u (shrink Finset.subset_union_left hu) ku
    have b : kernel v u z ≠ ∞ := by rw [← atom V];exact measure_ne_top _ _
    have c := ENNReal.toReal_mono b le
    rw [ENNReal.toReal_ofReal (mul_nonneg p ENNReal.toReal_nonneg)] at c
    exact c.trans (by simpa [cp,hz] using atPoint V (cp01 y d) u z)
  have le : A ≤ point T y := by
    by_contra! bad
    have pos := (pb h y ∅).1
    have pa := pos.trans_lt bad
    have t := j ((point T y + A)/(2*A)) (by positivity)
      ((div_lt_one (by positivity)).mpr (by linarith))
    field_simp at t
    linarith
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal le)
  unfold A
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ENNReal.toReal_nonneg (pb h i ∅).1)]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_comm (r i),ENNReal.ofReal_mul (pb h i ∅).1,show ENNReal.ofReal (r i) = kernel v i y from
      ENNReal.ofReal_toReal (fin i)]

theorem vanish (V : Both v) {T : Stat} (h : Fair v T) (I : flat V T) (x : Mask) :
    point T x = 0 := by
  by_contra e
  have p := lt_of_le_of_ne (pb h x ∅).1 (Ne.symm e)
  obtain ⟨k,a⟩ := supported h p
  exact (ENNReal.ofReal_pos.mpr p).ne' (extinct V (invariantAtoms V h I) k.2 a)

end
end TurmiteLean.Redraw.Probability.Locks
