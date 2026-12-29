import Outer
/-! An adaptive telescoping argument. Width can be chosen independently at
each starting height and time. All widths refer to the same home trips. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset Filter Asymptotics
open scoped Classical
variable {p q d t : ℕ} {bonus : ℕ → ℕ}

def Fits (p q d t : ℕ) (bonus : ℕ → ℕ) : Prop :=
  ∃ w : ℕ, 0 < w ∧ w ≤ 3 ∧ PaidBand p q w d t bonus

theorem sparse_fits (h : ∀ s ≤ t, Risk p q d s bonus → Fits p q d s bonus) :
    Fits p q d t bonus := by
  induction t with
  | zero =>
    exact ⟨3,by decide,le_rfl,reduce_risk fun s a b => by
      obtain ⟨z,m,_⟩ := b.2
      obtain ⟨i,y,_⟩ := mem_image.mp
        (mem_filter.mp (mem_filter.mp (mem_filter.mp (in_band.mp m).1).1).1).1
      have := mem_range.mp y
      omega⟩
  | succ t ih =>
    by_cases v : Limit p q d ≤ (trips 3 d (t+1)).card + bonus d
    · exact ⟨3,by decide,le_rfl,forever le_rfl v⟩
    by_cases b : ∃ z ∈ activations 3 (d+p) (t+1), whenRead z 3 = t+1
    · exact h _ le_rfl ⟨lt_of_not_ge v,b⟩
    obtain ⟨w,hw,u,k⟩ := ih (fun i g => h i (g.trans (Nat.le_succ t)))
    have sub : activations w (d+p) (t+1) ⊆ activations w (d+p) t := by
      intro z m
      have x : whenRead z 3 ≠ t+1 := by
        intro k
        obtain ⟨l,r,h⟩ := in_band.mp m
        exact b ⟨z,in_band.mpr ⟨l,r,by omega⟩,k⟩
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
    refine ⟨w,hw,u,?_⟩
    unfold PaidBand at k ⊢
    exact (Nat.mul_le_mul_left q (card_le_card sub)).trans
      (k.trans (Nat.add_le_add_right (card_le_card (trips_mono _ _ (Nat.le_succ t))) _))

theorem telescope_fits {reserve : ℕ → ℕ}
    (escrow : ∀ d w, 0 < w → bonus d + reserve (d+w) ≤ reserve d)
    (h : ∀ d, Fits p q d t bonus) (d : ℕ) :
    q * (leaders (d+p) t).card ≤ (reached d t).card + reserve d := by
  let top := ∑ z ∈ leaders 0 t, shell z
  suffices ∀ n d, top ≤ d+n →
      q * (leaders (d+p) t).card ≤ (reached d t).card + reserve d from
    this top d (by omega)
  intro n
  induction n with
  | zero =>
    intro d b
    have eq : leaders (d+p) t = ∅ := by
      refine eq_empty_of_forall_notMem fun z m => ?_
      obtain ⟨v,g⟩ := (lead_cut _).mp m
      have e : shell z ≤ top := single_le_sum (f:=shell) (fun _ _ => Nat.zero_le _) v
      omega
    simp [eq]
  | succ n ih =>
    intro d b
    obtain ⟨w,hpos,_,c⟩ := h d
    have a := ih (d+w) (by omega)
    unfold PaidBand at c
    have v := congrArg (q * ·) (split_faces w (d+p) t)
    rw [Nat.mul_add, show d+p+w=d+w+p by omega] at v
    have := split_supply w d t
    have := escrow d w hpos
    omega



def Flexible (p q : ℕ) : Prop :=
  ∀ d ≥ 3, ∀ t, Risk p q d t (fun _ => 0) → Fits p q d t (fun _ => 0)

theorem flexible_exact (h : Flexible 0 1) (d t : ℕ) : Allow 2 d t := by
  have a (i : ℕ) : Fits 0 1 i t grant := by
    by_cases m : i < 3
    · exact ⟨3,by decide,le_rfl,settledA m t⟩
    have e : grant i = 0 := by unfold grant;split <;> omega
    apply sparse_fits
    intro u _ b
    unfold Risk at b
    rw [e] at b
    obtain ⟨w,v,r,f⟩ := h i (by omega) u b
    refine ⟨w,v,r,?_⟩
    unfold PaidBand
    rw [e]
    exact f
  have k := telescope_fits (reserve:=fun i => if i≤1 then 2 else 0)
    (by intro i w hw;unfold grant;split_ifs <;> omega) a d
  unfold Allow
  simp only [Nat.add_zero,Nat.one_mul] at k
  split_ifs at k <;> omega

theorem flexible_shift (h : Flexible 1 2) (d t : ℕ) : Enough d t := by
  have a (i : ℕ) : Fits 1 2 i t (fun _ => 0) := by
    by_cases m : i < 3
    · exact ⟨3,by decide,le_rfl,settledB m t⟩
    exact sparse_fits fun s _ => h i (by omega) s
  exact telescope_fits (reserve:=fun _ => 0) (by simp) a d

theorem flexible_global (h : Flexible 0 1 ∨ Flexible 1 2) :
    Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  rcases h with a|b
  · exact ⟨((check_exact 0).mp (flexible_exact a 0)).1,
      growth_by_allowance 2 fun d t _ => flexible_exact a d t⟩
  · exact ⟨((check_shift 0).mp (flexible_shift b 0)).1,
      growth_by_heights fun d t _ => flexible_shift b d t⟩

end TurmiteLean.Highways.PhaseOne.Returns.Home
