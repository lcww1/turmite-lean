import DepthBudget
/-! A condition involving only a count of home excursions. There are no window
matching decisions. Ignore the current home trip, even if it has just returned. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset Filter Asymptotics
open scoped Classical
variable {s t d : ℕ}

noncomputable def reached (d t : ℕ) : Finset ℕ :=
  ((range (t+1)).filter fun i => d < row i ∧ entries 0 i < entries 0 t).image (entries 0)

theorem reaches_mono (d : ℕ) (le : s ≤ t) : reached d s ⊆ reached d t := by
  intro h a
  obtain ⟨i,m,rfl⟩ := mem_image.mp a
  obtain ⟨u,w,b⟩ := mem_filter.mp m
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp u).trans_le
    (Nat.succ_le_succ le)),w,b.trans_le (rising 0 le)⟩,rfl⟩

theorem twice (d t : ℕ) : 2 * (reached d t).card ≤ crossesRing d t := by
  let U := ↥(reached d t)
  have ex (z : U) : ∃ i, d < row i ∧ entries 0 i < entries 0 t ∧ entries 0 i = z.val := by
    obtain ⟨i,m,e⟩ := mem_image.mp z.property
    exact ⟨i,(mem_filter.mp m).2.1,(mem_filter.mp m).2.2,e⟩
  choose w hi lo eq using ex
  let g := fun z : U => entries d (w z)
  have inj : Function.Injective g := by
    intro a b k
    change entries d (w a) = entries d (w b) at k
    rcases lt_trichotomy (entries 0 (w a)) (entries 0 (w b)) with z|z|z
    · exact False.elim (k.not_lt (nested (hi a) (hi b) z))
    · exact Subtype.ext ((eq a).symm.trans (z.trans (eq b)))
    · exact False.elim (k.symm.not_lt (nested (hi b) (hi a) z))
  have sub : univ.image g ⊆ Icc 1 (crossesRing d t / 2) := by
    intro h m
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    exact mem_Icc.mpr ⟨(cut_high (hi z)).1,back (hi z) (lo z)⟩
  have e := card_le_card sub
  simp [U,card_image_of_injective _ inj,Nat.card_Icc] at e
  omega

/-- Charge two previous high excursions for each representative one cut farther out. -/
def Enough (d t : ℕ) : Prop := 2 * (leaders (d+1) t).card ≤ (reached d t).card

def Activates (d t : ℕ) : Prop := ∃ z ∈ leaders (d+1) t, whenRead z 3 = t

theorem at_changes (k t : ℕ) (P : ℕ → ℕ → Prop)
    (base : P 0 0) (monoP : ∀ {i j a b}, i ≤ j → a ≤ b → P j a → P i b)
    (u : ∀ s ≤ t, (∃ z ∈ leaders k s, whenRead z 3 = s) →
      P (leaders k s).card (reached d s).card) :
    P (leaders k t).card (reached d t).card := by
  induction t with
  | zero =>
    have e : leaders k 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z a
      have k := (mem_filter.mp (mem_filter.mp a).1).2
      obtain ⟨i,l,_,_⟩ := read_site (by decide) k
      have := (read_spec k).1
      omega
    rw [e,card_empty]
    exact monoP le_rfl (Nat.zero_le _) base
  | succ t ih =>
    by_cases a : ∃ z ∈ leaders k (t+1), whenRead z 3 = t+1
    · exact u _ le_rfl a
    have sub : leaders k (t+1) ⊆ leaders k t := by
      intro z m
      have x : whenRead z 3 ≠ t+1 := fun k => a ⟨z,m,k⟩
      obtain ⟨j,p⟩ := mem_filter.mp m
      have b := (mem_filter.mp j).2
      have h := (mem_filter.mp (mem_filter.mp j).1).2
      have w := read_spec b
      have k := w.2.1.trans_le (mono z (show whenRead z 3 ≤ t by omega))
      obtain ⟨i,l,f,_⟩ := read_site (by decide) k
      have v := (read_spec k).1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),f⟩,h⟩,k⟩,?_⟩
      exact fun y n => p y (thirds_mono _ (Nat.le_succ t) n)
    have earlier := ih (fun i g => u i (g.trans (Nat.le_succ t)))
    exact monoP (card_le_card sub) (card_le_card (reaches_mono d (Nat.le_succ t))) earlier

theorem from_dates (d t : ℕ) (u : ∀ s ≤ t, Activates d s → Enough d s) :
    Enough d t :=
  at_changes (d:=d) (d+1) t (fun a b => 2*a ≤ b) (by simp)
    (by intros; omega) u

theorem stronger (h : Enough d t) : snapshot (d+1+1) t ≤ (crossesRing d t : ℤ) := by
  have u := thirds_upper (d+1) t
  have a := two_sites (d+1) t
  have b := twice d t
  unfold Enough at h
  omega

theorem contraction (h : Enough d t) :
    60 * C (d+1+1) t ≤ 59 * C d t + 140 := by
  have a := stronger h
  rw [snapshot_eq] at a
  have u := local_time d t
  have v := I_le (d+1+1) t
  have w := H_anti (show d+1 ≤ d+1+1 by omega) t
  have := split_C d t
  have mono := split_C (d+1) t
  omega

theorem growth_by_heights (h : ∀ d t, Activates d t → Enough d t) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  apply Budget.budget_iff.mp
  apply many 1 1
  intro t _ d
  have e := stronger (from_dates d t fun i _ => h d i)
  omega

end TurmiteLean.Highways.PhaseOne.Returns.Home
