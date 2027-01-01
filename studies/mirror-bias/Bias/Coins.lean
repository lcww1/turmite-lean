import Bias.StrongBias
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

abbrev Patch := Finset Cell
variable {p q : ℝ} {E T : Patch} {F G : Patch → ℝ} {e : Cell}

def atomWt (p : ℝ) (E A : Patch) : ℝ :=
  ∏ c ∈ E, if c ∈ A then p else 1-p

def av (p : ℝ) (E : Patch) (F : Patch → ℝ) :=
  ∑ A ∈ E.powerset, atomWt p E A * F A

theorem avInsert (p : ℝ) (h : e ∉ E) (F : Patch → ℝ) :
    av p (insert e E) F = (1-p)*av p E F + p*av p E (fun A => F (insert e A)) := by
  unfold av
  rw [Finset.sum_powerset_insert h,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A a => ?_
    have n : e ∉ A := fun m => h (Finset.mem_powerset.mp a m)
    simp only [atomWt,Finset.prod_insert h,ite_eq_right n,mul_assoc]
  · refine Finset.sum_congr rfl fun A a => ?_
    have u : atomWt p E (insert e A) = atomWt p E A := by
      refine Finset.prod_congr rfl fun c m => ?_
      simp [show c ≠ e by rintro rfl;contradiction]
    rw [atomWt,Finset.prod_insert h,ite_eq_left (Finset.mem_insert_self _ _)]
    change p * atomWt p E (insert e A) * _ = _
    rw [u,mul_assoc]

theorem avConst (p : ℝ) (E : Patch) (t : ℝ) : av p E (fun _ => t) = t := by
  induction E using Finset.induction_on with
  | empty => simp [av,atomWt]
  | @insert e E h ih => rw [avInsert p h,ih];ring

theorem avMono (hp : p ∈ Icc (0:ℝ) 1) (h : ∀ A ⊆ E, F A ≤ G A) :
    av p E F ≤ av p E G := by
  refine Finset.sum_le_sum fun A a =>
    mul_le_mul_of_nonneg_left (h A (Finset.mem_powerset.mp a)) ?_
  exact Finset.prod_nonneg fun c _ => by split;exact hp.1;exact sub_nonneg.mpr hp.2

theorem avEq (p : ℝ) (h : ∀ A ⊆ E, F A = G A) : av p E F = av p E G :=
  Finset.sum_congr rfl fun _ a => congrArg (_ * ·) (h _ (Finset.mem_powerset.mp a))

theorem avSum {α : Type} (p : ℝ) (E : Patch) (S : Finset α) (F : α → Patch → ℝ) :
    av p E (fun A => ∑ i ∈ S, F i A) = ∑ i ∈ S, av p E (F i) := by
  simp only [av,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avMul (p : ℝ) (E : Patch) (b : ℝ) (F : Patch → ℝ) :
    av p E (fun A => b*F A) = b*av p E F := by
  simp only [av,Finset.mul_sum,mul_left_comm b]

theorem avSub (p : ℝ) (E : Patch) (F G : Patch → ℝ) :
    av p E (fun A => F A - G A) = av p E F - av p E G := by
  simp only [av,mul_sub,Finset.sum_sub_distrib]

theorem avSplit (p : ℝ) (h : Disjoint E T) (F : Patch → ℝ) :
    av p (E ∪ T) F = av p E (fun A => av p T (fun B => F (A ∪ B))) := by
  induction E using Finset.induction_on generalizing F with
  | empty => simp [av,atomWt]
  | @insert e E n ih =>
    rw [Finset.disjoint_insert_left] at h
    rw [Finset.insert_union,avInsert p (show e ∉ E ∪ T by simp [n,h.1]),avInsert p n,
      ih h.2,ih h.2]
    simp only [Finset.insert_union]

theorem avProject (p : ℝ) (h : T ⊆ E) (F : Patch → ℝ) :
    av p E (fun A => F (A ∩ T)) = av p T F := by
  conv_lhs => rw [← Finset.sdiff_union_of_subset h, avSplit p Finset.sdiff_disjoint]
  refine (avEq p (G:=fun _ => av p T F) ?_).trans (avConst _ _ _)
  intro A a
  refine avEq p fun B b => congrArg F ?_
  ext c
  have u : c ∈ A → c ∉ T := fun m => (Finset.mem_sdiff.mp (a m)).2
  have z : c ∈ B → c ∈ T := fun m => b m
  simp only [Finset.mem_inter,Finset.mem_union]
  tauto

theorem avIndep (p : ℝ) (h : T ⊆ E) (F G : Patch → ℝ) :
    av p E (fun A => F (A \ T) * G (A ∩ T)) =
    av p E (fun A => F (A \ T)) * av p T G := by
  have aux (H : Patch → ℝ) : av p E H =
      av p (E \ T) (fun A => av p T (fun B => H (A ∪ B))) :=
    by rw [← avSplit p Finset.sdiff_disjoint,Finset.sdiff_union_of_subset h]
  rw [aux,aux (fun A => F (A \ T)),mul_comm _ (av _ T _),← avMul]
  refine avEq p fun A a => ?_
  have r (B : Patch) (b : B ⊆ T) : (A ∪ B) \ T = A ∧ (A ∪ B) ∩ T = B := by
    constructor <;> ext c <;> have u : c ∈ A → c ∉ T := fun m => (Finset.mem_sdiff.mp (a m)).2
    all_goals
      have z : c ∈ B → c ∈ T := fun m => b m
      simp only [Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union]
      tauto
  rw [avEq p (F:=fun B => F ((A ∪ B) \ T)) (G:=fun _ => F A) (fun B b => by rw [(r B b).1]),
    avConst,mul_comm,← avMul]
  exact avEq p fun B b => by rw [(r B b).1,(r B b).2]

end
end TurmiteLean.Redraw.Probability.Bias
