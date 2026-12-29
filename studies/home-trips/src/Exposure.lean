import Saturation
/-! A first failure must coincide with a new owner in this band. Furthermore
that move must occur before the permanent stopping threshold. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset Filter Asymptotics
open scoped Classical
variable {p q d t : ℕ} {bonus : ℕ → ℕ}

def Risk (p q d t : ℕ) (bonus : ℕ → ℕ) : Prop :=
  (trips 3 d t).card + bonus d < Limit p q d ∧
  ∃ z ∈ activations 3 (d+p) t, whenRead z 3 = t

theorem reduce_risk (h : ∀ s ≤ t, Risk p q d s bonus → PaidBand p q 3 d s bonus) :
    PaidBand p q 3 d t bonus := by
  induction t with
  | zero =>
    have e : activations 3 (d+p) 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z a
      have k := (mem_filter.mp (mem_filter.mp (in_band.mp a).1).1).2
      obtain ⟨i,l,_,_⟩ := read_site (by decide) k
      have := (read_spec k).1
      omega
    simp [PaidBand,e]
  | succ t ih =>
    by_cases v : Limit p q d ≤ (trips 3 d (t+1)).card + bonus d
    · exact forever le_rfl v
    by_cases b : ∃ z ∈ activations 3 (d+p) (t+1), whenRead z 3 = t+1
    · exact h _ le_rfl ⟨lt_of_not_ge v,b⟩
    have sub : activations 3 (d+p) (t+1) ⊆ activations 3 (d+p) t := by
      intro z m
      have x : whenRead z 3 ≠ t+1 := fun k => b ⟨z,m,k⟩
      obtain ⟨c,u⟩ := in_band.mp m
      obtain ⟨j,f⟩ := mem_filter.mp c
      have k := (mem_filter.mp j).2
      have r := (mem_filter.mp (mem_filter.mp j).1).2
      have w := read_spec k
      have g := w.2.1.trans_le (mono z (show whenRead z 3 ≤ t by omega))
      obtain ⟨i,l,y,_⟩ := read_site (by decide) g
      have := (read_spec g).1
      exact in_band.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),y⟩,r⟩,g⟩,fun a n =>
          f a (thirds_mono _ (Nat.le_succ t) n)⟩,u⟩
    have k := ih (fun i g => h i (g.trans (Nat.le_succ t)))
    unfold PaidBand at *
    exact (Nat.mul_le_mul_left q (card_le_card sub)).trans
      (k.trans (Nat.add_le_add_right (card_le_card (trips_mono _ _ (Nat.le_succ t))) _))

theorem sparse_exact (h : ∀ d t, Risk 0 1 d t grant → PaidBand 0 1 3 d t grant) :
    ∀ d t, Allow 2 d t :=
  fun d _ => exact_bands (fun i => reduce_risk fun s _ => h i s) d

theorem sparse_shift (h : ∀ d t, Risk 1 2 d t (fun _ => 0) →
    PaidBand 1 2 3 d t (fun _ => 0)) : ∀ d t, Enough d t :=
  fun d _ => shifted_bands (fun i => reduce_risk fun s _ => h i s) d

theorem growth_exact (h : ∀ d t, Risk 0 1 d t grant → PaidBand 0 1 3 d t grant) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  growth_by_allowance 2 fun d t _ => sparse_exact h d t

theorem growth_shift (h : ∀ d t, Risk 1 2 d t (fun _ => 0) →
    PaidBand 1 2 3 d t (fun _ => 0)) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  growth_by_heights fun d t _ => sparse_shift h d t

end TurmiteLean.Highways.PhaseOne.Returns.Home
