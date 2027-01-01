import Bias.ProductLaws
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

variable {F : Patch → ℝ}

def openGain (F : Patch → ℝ) (T A : Patch) := F (A ∪ T) - F (A \ T)
def totalSwing (F : Patch → ℝ) (T A : Patch) := ∑ c ∈ T, swing F c A

theorem gainPos (m : Monotone F) (T A : Patch) : 0 ≤ openGain F T A :=
  sub_nonneg.mpr (m (Finset.sdiff_subset.trans Finset.subset_union_left))

theorem swingsPos (m : Monotone F) (T A : Patch) : 0 ≤ totalSwing F T A :=
  Finset.sum_nonneg fun _ _ => swingPos m _ _

theorem payAll (m : Monotone F) (d : Disjoint A T) (b : B ⊆ T) :
    F (A ∪ B) - F A ≤ ∑ c ∈ B, ∑ D ∈ T.powerset, swing F c (A ∪ D) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert e B n ih =>
    obtain ⟨a,h⟩ := Finset.insert_subset_iff.mp b
    have g : e ∉ A := Finset.disjoint_right.mp d a
    have l : swing F e (A ∪ B) ≤ ∑ D ∈ T.powerset, swing F e (A ∪ D) :=
      Finset.single_le_sum (f:=fun D => swing F e (A ∪ D))
        (fun D _ => swingPos m _ _) (Finset.mem_powerset.mpr h)
    have r : e ∉ A ∪ B := by simp [n,g]
    rw [swing,Finset.erase_eq_of_notMem r] at l
    rw [Finset.union_insert,Finset.sum_insert n]
    linarith [ih h]

theorem payBlock (m : Monotone F) (d : Disjoint A T)
    (hq : 0 ≤ q) (a : q ≤ p) (b : q ≤ 1-p) :
    q^T.card * (F (A ∪ T) - F A) ≤ av p T (fun B => totalSwing F T (A ∪ B)) := by
  have j := payAll m d (Finset.Subset.refl T)
  rw [Finset.sum_comm] at j
  refine (mul_le_mul_of_nonneg_left j (pow_nonneg hq T.card)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_right ?_ (swingsPos m T (A ∪ B))
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hq) fun _ _ => by split <;> assumption

theorem blockSlope (m : Monotone F) (h : T ⊆ E)
    (hq : 0 ≤ q) (a : q ≤ p) (b : q ≤ 1-p) :
    q^T.card * av p E (openGain F T) ≤ ∑ c ∈ T, av p E (swing F c) := by
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨hq.trans a,by linarith⟩
  rw [← avSum p E T (swing F),← Finset.sdiff_union_of_subset h,
    avSplit p Finset.sdiff_disjoint,avSplit p Finset.sdiff_disjoint,← avMul]
  refine avMono hp fun A r => ?_
  have d : Disjoint A T := Finset.disjoint_left.mpr fun _ c => (Finset.mem_sdiff.mp (r c)).2
  have z : av p T (fun B => openGain F T (A ∪ B)) = F (A ∪ T) - F A := by
    refine (avEq p (G:=fun _ => F (A ∪ T) - F A) ?_).trans (avConst p T _)
    intro B g
    have u : (A ∪ B) \ T = A := by
      ext c
      have v : c ∈ A → c ∉ T := fun l => Finset.disjoint_left.mp d l
      have n : c ∈ B → c ∈ T := fun t => g t
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
    rw [openGain,u,Finset.union_assoc,Finset.union_eq_right.mpr g]
  rw [z]
  exact payBlock m d hq a b

end
end TurmiteLean.Redraw.Probability.Bias
