import Locks.Quick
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

def short (x y : Mask) : ℝ := if ∃ z, y = dest x z then 1 else 0
theorem sh01 (x : Mask) : UnitF (short x) := by
  intro y
  unfold short
  split <;> simp

def q (v : Word) := (low v).toReal
theorem qpos (V : Both v) : 0 < q v :=
  ENNReal.toReal_pos (low_pos V).ne' ((low_le v).trans_lt ENNReal.one_lt_top).ne

theorem oneTurn (v : Word) (z : Rotor) : low v ≤ mass v {z} := by
  cases z <;> simp [low]

theorem choices (v : Word) : mass v {Rotor.left} + mass v {Rotor.right} = 1 := by
  rw [← measure_union (by simp) (measurableSet_singleton _),
    show ({Rotor.left} : Set Rotor) ∪ {Rotor.right} = univ by ext z;cases z <;> simp,measure_univ]

theorem balQ {v : Word} (B : Balanced v) : q v = 1/2 := by
  have e : mass v {Rotor.left} = mass v {Rotor.right} := by rw [mass_single,mass_single,B]
  have t := choices v
  rw [e] at t
  have p := congrArg ENNReal.toReal t
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_one] at p
  unfold q low
  rw [e,min_self]
  linarith

theorem can_one {x : Mask} {f : Tiles} (a : f ∈ fits x) : can x (f (0,0)) :=
  fun _ h => (a _ h).symm

theorem remains (V : Both v) {x} (k : Good v x) {z} (ok : can x z) :
    low v ^ 2 ≤ kernel v x (dest x z) * kernel v (dest x z) x := by
  obtain ⟨f,h⟩ := nonempty_of_measure_ne_zero k.1
  have g := chooseExit k ok h
  have t := quickEdge V h g
  have u : (fun _ => z : Tiles) ∈ fits (pairMask z) := by
    intro d hd
    simp [pairMask] at hd
    rcases hd with rfl|rfl <;> rfl
  have sub : ∀ d ∈ dest x z, d.1 = (0,0) ∨ d.1 = nbr z → d.2 = z := by
    intro d m e
    rcases Finset.mem_union.mp (Finset.symmDiff_subset_union m) with i|i
    · exact g _ i e
    · exact (u _ i).symm
  have smallD (m : Mask) : (fun _ => z : Tiles) ∈ fits (pairMask z \ m) :=
    fun _ i => u _ (Finset.mem_sdiff.mp i).1
  have p : kernel v x (dest x z) ≠ 0 := ((weight_pos V (smallD x)).trans_le t).ne'
  obtain ⟨f',h'⟩ := nonempty_of_measure_ne_zero (odd_change k.1 p).1
  have a := quickEdge V h' sub
  rw [show dest (dest x z) z = x by ext i;simp only [dest,Finset.mem_symmDiff];tauto] at a
  let A := pairMask z \ x
  let B := pairMask z \ dest x z
  have le : A.card + B.card = 2 := by
    rw [← Finset.card_union_of_disjoint (show Disjoint A B from Finset.disjoint_left.mpr
      (by intro d; simp [A,B,dest];tauto))]
    rw [show A ∪ B = pairMask z by ext i;simp [A,B,dest];tauto]
    cases z <;> simp [pairMask,neighborX]
  calc
    _ = low v ^ A.card * low v ^ B.card := by rw [← pow_add,le]
    _ ≤ _ := mul_le_mul' ((weigh (smallD x) le_rfl).trans t) ((weigh (smallD (dest x z)) le_rfl).trans a)

theorem price (V : Both v) {x} (k : Good v x) : q v ≤ P V (short x) x := by
  obtain ⟨f,h⟩ := nonempty_of_measure_ne_zero k.1
  let z := f (0,0)
  let U := {y | ∃ a, y = dest x a}
  have m : MeasurableSet U := Set.Countable.measurableSet U.to_countable
  have e : P V (short x) x = ((trans V x) U).toReal := by
    simpa [P,short,U,Set.indicator,measureReal_def] using
      (integral_indicator_one (μ := trans V x) m)
  rw [e]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  by_cases b : ((0,0),z) ∈ x
  · have sub : pairMask z \ x ⊆ {(nbr z,z)} := by
      intro d hd
      obtain ⟨a,c⟩ := Finset.mem_sdiff.mp hd
      rcases Finset.mem_insert.mp a with rfl|t
      · exact (c b).elim
      · exact t
    have u : (fun _ => z : Tiles) ∈ fits (pairMask z \ x) := by
      intro d hd
      rw [Finset.mem_singleton.mp (sub hd)]
    have p := (weigh u ((Finset.card_le_card sub).trans (by simp : ({(nbr z,z)} : Mask).card ≤ 1))).trans (quickEdge V h (chooseExit k (can_one h) h))
    rw [pow_one,← atom V] at p
    exact p.trans (measure_mono (singleton_subset_iff.mpr ⟨_,rfl⟩))
  · have lm (a : Rotor) : mass v {a} ^ 2 ≤ (trans V x) {dest x a} := by
      have c : can x a := fun s i => (b (by rw [show z = s from (can_one h s i).symm];exact i)).elim
      rw [atom,← pair_weight]
      exact (measure_mono (show fits (pairMask a) ⊆ fits (pairMask a \ x) from
        fun _ t _ h => t _ (Finset.mem_sdiff.mp h).1)).trans (quickEdge V h (chooseExit k c h))
    have ne : dest x .left ≠ dest x .right := by
      intro eq
      have r := congrArg (fun t => x ∆ t) eq
      simp only [dest,change] at r
      have a : ((0,0),Rotor.left) ∈ pairMask .right := r ▸ (by simp [pairMask] : ((0,0),Rotor.left) ∈ pairMask .left)
      simp [pairMask] at a
    have d : Disjoint ({dest x .left} : Set Mask) {dest x .right} := by simp [ne]
    calc
      _ = low v * (mass v {Rotor.left} + mass v {Rotor.right}) := by rw [choices,mul_one]
      _ ≤ (trans V x) {dest x .left} + (trans V x) {dest x .right} := by
        rw [mul_add]
        apply add_le_add
        · exact (mul_le_mul_left (oneTurn v _) _).trans (by rw [← pow_two];exact lm _)
        · exact (mul_le_mul_left (oneTurn v _) _).trans (by rw [← pow_two];exact lm _)
      _ ≤ _ := by
        rw [← measure_union d (measurableSet_singleton _)]
        exact measure_mono (Set.union_subset (singleton_subset_iff.mpr ⟨_,rfl⟩) (singleton_subset_iff.mpr ⟨_,rfl⟩))

end
end TurmiteLean.Redraw.Probability.Locks
