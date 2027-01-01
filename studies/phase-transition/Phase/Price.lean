import Phase.Queue
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


def price (s : Rotor) (S T : Patch) := ((incident s S).filter (gateways s S T)).card

theorem costMean (hp : p ∈ Icc (0:ℝ) 1) (m : x ∈ S) (E : Patch) (s : Rotor) :
    av p E (fun A => (price s S (component s S x A) : ℝ)) ≤ toll s p S x := by
  let F := fun A => outlets s S x (A ∩ internal s S)
  have u : Monotone F := by
    intro A B h
    exact Finset.sum_le_sum fun c _ => bitLe (by
      rintro ⟨y,b,z,r,l,t⟩
      exact ⟨y,b,z,r,l,liftNet (Finset.inter_subset_inter h (Finset.Subset.refl _)) t⟩)
  refine le_trans (b:=av p E F) (le_of_eq (avEq p ?_))
    ((avWider hp u (Finset.subset_union_left (s₂:=internal s S))).trans_eq
    (avProject p Finset.subset_union_right _))
  intro A _
  dsimp only [F]
  rw [countDoors m]
  unfold price
  rw [Finset.card_filter,Nat.cast_sum]
  exact Finset.sum_congr rfl fun c _ => by simp [Bias.bit]

theorem priceLe (sub : T ⊆ S) (s : Rotor) (E : Patch) :
    (doors s E S T).card ≤ price s S T := by
  apply Finset.card_le_card
  intro c h
  obtain ⟨_,g⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨nearGrow sub (Finset.mem_inter.mp (doorsSub h)).2,g⟩

theorem templates (hp : 0 ≤ p) (h : p < 1/2) :
    ∃ (n : ℕ) (q : ℝ), 0 ≤ q ∧ q < 1 ∧ ∀ s x, ∃ S : Patch, x ∈ S ∧
      S.card ≤ n ∧ (incident s S).card ≤ n ∧ toll s p S x ≤ q := by
  obtain ⟨s,x,S,m,d,b⟩ := finiteDiscount hp h
  have z : 0 ≤ toll s p S x :=
    avPos (F:=outlets s S x) ⟨hp,by linarith⟩ fun A => Finset.sum_nonneg fun _ _ => (bitRange _).1
  refine ⟨S.card + (incident s S).card + 1,toll s p S x,z,b,?_⟩
  intro t y
  by_cases j : rising t y
  · let f := slideNet m j
    have l : f.pt x = y := by change x+(y-x) = y;abel
    refine ⟨S.image f.pt,l ▸ Finset.mem_image_of_mem f.pt d,?_,?_,?_⟩
    · have := Finset.card_image_le (s:=S) (f:=f.pt);omega
    · rw [(warpNear f S).1]
      have := Finset.card_image_le (s:=incident s S) (f:=f.tileMap);omega
    · exact le_of_eq (by simpa only [l] using warpToll f S x p)
  · have eq : incident t {y} = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c k
      have l : link t c (lo t c) (hi t c) := Or.inl ⟨rfl,rfl⟩
      rcases nearEnd.mp k with a|a
      · exact j ((Finset.mem_singleton.mp a) ▸ endValid l)
      · exact j ((Finset.mem_singleton.mp a) ▸ endValid (revBond l))
    refine ⟨{y},by simp,by simp,by simp [eq],?_⟩
    have f : outlets t {y} y = fun _ => 0 := by funext A; simp [outlets,eq]
    rw [toll,f,avConst]; exact z

theorem geometricBound (a : 1 ≤ r) (d : k ≤ n) :
    r^k ≤ 1 + (r-1)*r^n*(k:ℝ) := by
  induction k with
  | zero => simp
  | succ i ih =>
    have b := ih (by omega)
    have z := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a (show i ≤ n by omega)) (sub_nonneg.mpr a)
    rw [pow_succ,Nat.cast_succ];nlinarith

theorem pickBases (n : ℕ) (_z : 0 ≤ q) (h : q < 1) :
    ∃ r t : ℝ, 1 < r ∧ 1 < t ∧ t^n*(1+(r-1)*r^n*q) ≤ r := by
  have choose {F : ℝ → ℝ} (c : Continuous F) {b : ℝ} (l : F 1 < b) :
      ∃ t : ℝ, 1 < t ∧ F t < b :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from self_mem_nhdsWithin).and
      (((c.tendsto 1).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds l))).exists
  obtain ⟨r,a,b⟩ := choose (F:=fun r => r^n*q) (by fun_prop) (b:=1) (by simpa using h)
  obtain ⟨t,l,e⟩ := choose (F:=fun t => t^n*(1+(r-1)*r^n*q)) (by fun_prop) (b:=r) (by
    rw [one_pow,one_mul,mul_assoc]; nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)])
  exact ⟨r,t,a,l,e.le⟩

end
end TurmiteLean.Redraw.Probability.Phase
