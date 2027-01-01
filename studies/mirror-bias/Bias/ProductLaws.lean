import Bias.Criterion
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

variable {F G : Patch → ℝ}

theorem avAdd (p : ℝ) (E : Patch) (F G : Patch → ℝ) :
    av p E (fun A => F A + G A) = av p E F + av p E G := by
  simp only [av,mul_add,Finset.sum_add_distrib]

theorem avOrder (hp : p ∈ Icc (0:ℝ) 1) (h : Antitone F) (k : Antitone G) (E : Patch) :
    av p E F * av p E G ≤ av p E (fun A => F A * G A) := by
  induction E using Finset.induction_on generalizing F G with
  | empty => simp [av,atomWt]
  | @insert e E n ih =>
    let F₁ := fun A => F (insert e A)
    let G₁ := fun A => G (insert e A)
    have a : av p E F₁ ≤ av p E F :=
      avMono hp fun _ _ => h (Finset.subset_insert _ _)
    have b : av p E G₁ ≤ av p E G :=
      avMono hp fun _ _ => k (Finset.subset_insert _ _)
    have z : Monotone (fun A : Patch => insert e A) := fun _ _ t => Finset.insert_subset_insert e t
    have d := ih (F:=F₁) (G:=G₁) (h.comp_monotone z) (k.comp_monotone z)
    have c := mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
      (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b))
    rw [avInsert p n,avInsert p n,avInsert p n]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ih h k) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left d hp.1))
    dsimp only [F₁,G₁] at *
    linarith

theorem avIgnore (p : ℝ) (a : T ⊆ E) (F : Patch → ℝ) (h : ∀ A, F (A ∩ T) = F A) :
    av p E F = av p T F :=
  (avEq p fun A _ => (h A).symm).trans (avProject p a F)

theorem avTwo (p : ℝ) (_a : U ⊆ E) (b : T ⊆ E) (d : Disjoint U T)
    (F G : Patch → ℝ) (h : ∀ A, F (A ∩ U) = F A) (k : ∀ A, G (A ∩ T) = G A) :
    av p E (fun A => F A * G A) = av p E F * av p E G := by
  have r (A : Patch) : F (A \ T) = F A := by
    rw [← h (A \ T),← h A]
    refine congrArg F ?_
    ext c
    have q : c ∈ U → c ∉ T := fun n => Finset.disjoint_left.mp d n
    simp only [Finset.mem_sdiff,Finset.mem_inter];tauto
  rw [avIgnore p b G k]
  convert avIndep p b F G using 1
  · exact avEq p fun A _ => by rw [r,k]
  · rw [avEq p (F:=fun A => F (A \ T)) (G:=F) (fun A _ => r A)]

theorem avNot (p : ℝ) (E : Patch) (P : Patch → Prop) :
    av p E (fun A => bit (¬P A)) = 1 - av p E (fun A => bit (P A)) := by
  rw [← avConst p E 1,← avSub]
  exact avEq p fun A _ => by by_cases a : P A <;> simp [bit,a]

theorem localFar (a : incident s U ⊆ E) :
    farNet s U x (A ∩ E) ↔ farNet s U x A := by
  refine ⟨farGrow Finset.inter_subset_left,?_⟩
  rintro ⟨y,n,t⟩
  suffices Net s (A ∩ E) x y ∨ farNet s U x (A ∩ E) from
    this.elim (fun j => ⟨_,n,j⟩) id
  clear n
  induction t with
  | self => exact .inl .self
  | @step u y c _ o l ih =>
    rcases ih with z|z
    · by_cases b : u ∈ U
      · exact .inl (.step z (Finset.mem_inter.mpr ⟨o,a ((nearLink l).mpr (.inl b))⟩) l)
      · exact .inr ⟨_,b,z⟩
    · exact .inr z

theorem farShrink (a : T ⊆ U) (q : farNet s U x A) : farNet s T x A := by
  obtain ⟨y,n,g⟩ := q
  exact ⟨y,fun m => n (a m),g⟩

theorem warpFar (r : Warp s s) :
    farNet s (U.image r.pt) (r.pt x) (A.image r.tileMap) ↔ farNet s U x A := by
  constructor
  · rintro ⟨w,n,t⟩
    obtain ⟨z,rfl⟩ := r.pt.surjective w
    exact ⟨z,by simpa using n,by simpa [unwarp,Finset.image_image,Function.comp_def] using warpNet (unwarp r) t⟩
  · rintro ⟨w,n,t⟩
    exact ⟨r.pt w,by simpa using n,warpNet r t⟩

end
end TurmiteLean.Redraw.Probability.Bias
