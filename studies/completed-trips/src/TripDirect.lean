import TripTests
/-!
The first-four dates never move. One final allocation therefore certifies
all earlier prefixes. A stricter alternative permits a trip only when one
of the first four reads actually happened on it.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window Windows Filter Asymptotics
open scoped Classical
variable {d q s t : ℕ}

def Contacts (d : ℕ) (z : P) (k : ℕ) : Prop :=
    ∃ n, 1 ≤ n ∧ n ≤ 4 ∧ entries d (whenRead z n) = k

def Direct (q d t : ℕ) : Prop :=
  ∃ f : ↥(fourth d t) → ℕ × ℕ, Function.Injective f ∧
    ∀ z, Contacts d z.val (f z).1 ∧ (f z).2 < q

theorem contact_between (z : ↥(fourth d t)) {k : ℕ} (u : Contacts d z.val k) :
    release d t z ≤ k ∧ k ≤ deadline d t z := by
  obtain ⟨n,l,r,rfl⟩ := u
  have b : 4 < pixel t z.val := (Finset.mem_filter.mp z.property).2
  exact ⟨rising d (ordered l (lt_of_le_of_lt r b)),rising d (ordered r b)⟩

theorem of_direct (p : Direct q d t) : Allocated q d t := by
  obtain ⟨f,i,g⟩ := p
  exact ⟨f,i,fun z => Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (contact_between z (g z).1),Finset.mem_range.mpr (g z).2⟩⟩

theorem support_mono (d : ℕ) (st : s ≤ t) : fourth d s ⊆ fourth d t := by
  intro z h
  obtain ⟨m,u⟩ := Finset.mem_filter.mp h
  obtain ⟨v,g⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.image_mono (fun i => (w i).p) (Finset.range_mono st) v,g⟩,lt_of_lt_of_le u (mono z st)⟩

def liftSite (d : ℕ) (st : s ≤ t) (z : ↥(fourth d s)) : ↥(fourth d t) :=
  ⟨z.val,support_mono d st z.property⟩

theorem lift_inj (d : ℕ) (st : s ≤ t) : Function.Injective (liftSite d st) := by
  intro a b h
  have k := congrArg (fun z : ↥(fourth d t) => z.val) h
  exact Subtype.ext k

theorem restrict (st : s ≤ t) (h : Allocated q d t) : Allocated q d s := by
  obtain ⟨f,i,g⟩ := h
  exact ⟨f ∘ liftSite d st,i.comp (lift_inj d st),fun z => g (liftSite d st z)⟩

theorem restrict_direct (st : s ≤ t) (h : Direct q d t) : Direct q d s := by
  obtain ⟨f,i,g⟩ := h
  exact ⟨f ∘ liftSite d st,i.comp (lift_inj d st),fun z => g (liftSite d st z)⟩

theorem prefix_budget (st : s ≤ t) (h : Allocated q d t) : Budget.Paid q q d s :=
  budget ((block_test _ _ _).mp (restrict st h))

def BurstTest (q d t : ℕ) : Prop :=
  ∀ a b, Test (release d t) (deadline d t) q a b →
    (jobs (release d t) (deadline d t) a b).card ≤ (b+1-a)*q

theorem burst_iff (q d t : ℕ) : Allocated q d t ↔ BurstTest q d t :=
  critical_iff _ _ _ (fun z => (valid z).2.1)

theorem bound_of_bursts (q : ℕ) (h : ∀ t, First t → ∀ d < R t, BurstTest q d t) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  apply sufficient
  refine ⟨q,1,0,fun t ht => ?_⟩
  have g : ∀ j ≤ R t, count q t j = j := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro k
      have s := (block_test _ _ _).mp ((burst_iff _ _ _).mpr (h t ht j k))
      rw [count,ite_eq_left s,ih (by omega)]
  rw [g _ le_rfl];omega

end TurmiteLean.Highways.PhaseOne.Returns
