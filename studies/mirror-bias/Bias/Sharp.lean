import Bias.BoundaryCost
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

def arm (s : Rotor) (U : Patch) (x : Cell) (A : Patch) := bit (farNet s U x A)

theorem armMono (s : Rotor) (U : Patch) (x : Cell) : Monotone (arm s U x) :=
  fun _ _ a => bitLe (farGrow a)

theorem swingPos {F : Patch → ℝ} (m : Monotone F) (e : Cell) (A : Patch) :
    0 ≤ swing F e A :=
  sub_nonneg.mpr (m ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _)))

theorem pivotOutlet (g : shelter s U A = S) (m : x ∈ S)
    (o : outlet s S x c (A ∩ internal s S)) : swing (arm s U x) c A = 1 := by
  subst S
  obtain ⟨u,_,w,b,l,t⟩ := o
  have a : ¬ farNet s U x (A.erase c) :=
    fun k => safeIff.mp m (farGrow (Finset.erase_subset _ _) k)
  have d : farNet s U x (insert c A) :=
    farAlong (.step (liftNet (Finset.inter_subset_left.trans (Finset.subset_insert _ _)) t)
      (Finset.mem_insert_self _ _) l)
      (farGrow (Finset.subset_insert _ _) (not_not.mp (mt safeIff.mpr b)))
  simp [swing,arm,bit,a,d]

theorem pivotTotal (g : shelter s U A = S) (m : x ∈ S) (h : incident s U ⊆ E) :
    outlets s S x (A ∩ internal s S) ≤ ∑ c ∈ E, swing (arm s U x) c A := by
  have a : S ⊆ U := g ▸ shelterSmall _ _ _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ((nearGrow a).trans h)
    (fun c _ _ => swingPos (armMono _ _ _) c _))
  refine Finset.sum_le_sum fun c _ => ?_
  unfold bit
  split
  · exact (pivotOutlet g m ‹_›).ge
  · exact swingPos (armMono _ _ _) _ _

theorem avPos {F : Patch → ℝ} (hp : p ∈ Icc (0:ℝ) 1) (h : ∀ A, 0 ≤ F A) :
    0 ≤ av p E F := by
  rw [← avConst p E 0]
  exact avMono hp fun A _ => h A

theorem sharpSlope (hp : p ∈ Icc (0:ℝ) 1) (h : incident s U ⊆ E)
    (big : ∀ S : Patch, x ∈ S → 1 ≤ toll s p S x) :
    1 - av p E (arm s U x) ≤ slopeSum p E (arm s U x) := by
  rw [← avConst p E 1,← avSub,slopeSum,← avSum p E E (swing (arm s U x)),
    ← avGroup p E U _ (shelterSmall s U),← avGroup p E U _ (shelterSmall s U)
      (fun A => ∑ c ∈ E, swing (arm s U x) c A)]
  refine Finset.sum_le_sum fun S m => ?_
  by_cases a : x ∈ S
  · have e : internal s S ⊆ E :=
      nearOfIn.trans ((nearGrow (Finset.mem_powerset.mp m)).trans h)
    let L := fun A => bit (shelter s U A = S)
    calc
      _ ≤ av p E L := by
        refine avMono hp fun A _ => mul_le_of_le_one_right (bitRange _).1 ?_
        exact sub_le_self _ (bitRange _).1
      _ ≤ av p E L * toll s p S x := le_mul_of_one_le_right
        (avPos hp fun _ => (bitRange _).1) (big S a)
      _ = _ := (safeFactor (U:=U) p e (outlets s S x)).symm
      _ ≤ _ := by
        refine avMono hp fun A _ => ?_
        by_cases g : shelter s U A = S
        · exact mul_le_mul_of_nonneg_left (pivotTotal g a h) (bitRange _).1
        · simp [bit,g]
  · refine avMono hp fun A _ => ?_
    by_cases g : shelter s U A = S
    · have y : farNet s U x A := by by_contra r;exact a (g ▸ safeIff.mpr r)
      have n := Finset.sum_nonneg (s:=E) fun c _ => swingPos (armMono s U x) c A
      simpa [bit,arm,g,y] using n
    · simp [bit,g]

theorem sharpArm (hp : 0 ≤ p) (hq : q ≤ 1) (pq : p < q)
    (h : incident s U ⊆ E) (big : ∀ S : Patch, x ∈ S → 1 ≤ toll s p S x) :
    (q-p)/2 ≤ av q E (arm s U x) := by
  obtain ⟨r,a,t⟩ := avMvt E (arm s U x) pq
  have j := sharpSlope (x:=x) ⟨hp.trans a.1.le,a.2.le.trans hq⟩ h
    (fun S m => (big S m).trans (tollMono hp (a.2.le.trans hq) a.1.le))
  have u := avRises (hp.trans a.1.le) hq a.2.le (armMono s U x) E
  have z := avPos (E:=E) (F:=arm s U x) ⟨hp,pq.le.trans hq⟩ fun _ => (bitRange _).1
  by_contra! low
  have w : (1:ℝ)/2 ≤ slopeSum r E (arm s U x) := by linarith
  linarith [mul_le_mul_of_nonneg_right w (sub_nonneg.mpr pq.le)]

end
end TurmiteLean.Redraw.Probability.Bias
