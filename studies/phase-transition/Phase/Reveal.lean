import Phase.Switching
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


variable {P : EventP} {G : Patch → ℝ} {H : Cell → EventP}

theorem covariance (hp : p ∈ Icc (0:ℝ) 1) (l : inc P) (m : Monotone G)
    (a : ∀ c, inc (H c)) (d : Tests E P H) :
    joint p E P G ≤ prob p E P * av p E G +
      p*(1-p)*∑ c ∈ E, prob p E (H c)*av p E (swing G c) := by
  induction E using Finset.strongInductionOn generalizing P G H with
  | _ E ih =>
    have z := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    have pos : 0 ≤ ∑ c ∈ E, prob p E (H c)*av p E (swing G c) :=
      Finset.sum_nonneg fun c _ => mul_nonneg (avPos hp fun _ => (bitRange _).1)
        (avPos hp fun A => sub_nonneg.mpr (m ((Finset.erase_subset _ _).trans
          (Finset.subset_insert _ _))))
    by_cases o : P ∅
    · have one : (fun A => Bias.bit (P A)) = fun _ => 1 :=
        funext fun A => ite_eq_left (l (Finset.empty_subset _) o)
      have u : joint p E P G = av p E G :=
        avEq p fun A _ => by simp [Bias.bit,l (Finset.empty_subset A) o]
      rw [u,prob,one,avConst,one_mul]
      exact le_add_of_nonneg_right (mul_nonneg z pos)
    by_cases r : P E
    · obtain ⟨e,b,_,q⟩ := d _ (Finset.empty_subset _) _ (Finset.Subset.refl _) (Finset.empty_subset _) o r
      have j : E.erase e ⊂ E := Finset.erase_ssubset b
      let U := E.erase e
      have ne : e ∉ U := Finset.notMem_erase _ _
      have h : insert e U = E := Finset.insert_erase b
      rw [← h] at d ⊢
      have i := ih _ j l (blendMono hp m e) a (testsLeft d)
      have w := ih _ j (liftInc l e) (blendMono hp m e) (fun c => liftInc (a c) e) (testsRight d)
      have hh : prob p (insert e U) (H e) = 1 := by
        rw [prob,← avConst p (insert e U) 1]
        exact avEq p fun A _ => ite_eq_left (a e (Finset.empty_subset A) q)
      refine (switchBound hp ne P m).trans ?_
      rw [Finset.sum_insert ne,hh,one_mul,probStep ne,← blendMean p e U G ne,← testCost p ne H G]
      change joint p U P (blend p e G) ≤ _ at i
      dsimp only [U] at *
      linarith only [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr hp.2),
        mul_le_mul_of_nonneg_left w hp.1]
    · have f {A : Patch} (j : A ⊆ E) : ¬P A := fun h => r (l j h)
      have e : prob p E P = 0 := (avEq p (G:=fun _ => 0) fun A j => ite_eq_right (f j)).trans
        (avConst _ _ _)
      have u : joint p E P G = 0 :=
        (avEq p (G:=fun _ => 0) fun A j => by simp [Bias.bit,f j]).trans (avConst _ _ _)
      rw [e,u,zero_mul,zero_add]
      exact mul_nonneg z pos

theorem reveal (hp : p ∈ Icc (0:ℝ) 1) (l : inc P) (a : ∀ c, inc (H c)) (d : Tests E P H) :
    prob p E P * (1-prob p E P) ≤
      p*(1-p)*∑ c ∈ E, prob p E (H c)*av p E (swing (fun A => Bias.bit (P A)) c) := by
  let F := fun A => Bias.bit (P A)
  have j : joint p E P F = prob p E P := by
    apply avEq
    intro A _
    by_cases e : P A <;> simp [F,Bias.bit,e]
  have g := covariance hp l (show Monotone F from fun _ _ h => bitLe (l h)) a d
  rw [j] at g
  dsimp only [prob,F] at *
  linarith

def bridge (s : Rotor) (L R : Patch) : EventP := fun A =>
  ∃ x ∈ L, ∃ y ∈ R, Net s A x y

def asked (s : Rotor) (S : Patch) (c : Cell) : EventP := fun A =>
  ∃ x ∈ S, ∃ u w, link s c u w ∧ Net s A x u

theorem bridgeInc (s L R) : inc (bridge s L R) := by
  rintro _ _ h ⟨x,a,y,b,t⟩
  exact ⟨x,a,y,b,liftNet h t⟩

theorem askedInc (s S c) : inc (asked s S c) := by
  rintro _ _ h ⟨x,a,u,w,b,t⟩
  exact ⟨x,a,u,w,b,liftNet h t⟩

theorem firstMissing (h : Net s B x y) (a : x ∈ S)
    (d : ¬ ∃ e ∈ B, e ∉ A ∧ asked s S e A) : Net s A x y := by
  induction h with
  | self => exact .self
  | step _ b t ih =>
    exact .step ih (by by_contra l;exact d ⟨_,b,l,x,a,_,_,t,ih⟩) t

theorem shellTests {L R : Patch}
    (h : ∀ B ⊆ E, bridge s L R B →
      ∃ z ∈ S, (∃ x ∈ L, Net s B z x) ∧ (∃ y ∈ R, Net s B z y)) :
    Tests E (bridge s L R) (asked s S) := by
  intro A _ B b _ g j
  obtain ⟨z,a,⟨x,c,t⟩,y,e,u⟩ := h B b j
  by_contra d
  exact g ⟨x,c,y,e,appendNet (reverseNet (firstMissing t a d)) (firstMissing u a d)⟩

end
end TurmiteLean.Redraw.Probability.Phase
