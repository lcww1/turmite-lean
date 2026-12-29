import Allowance
/-! Decompose the home-trip conjectures into disjoint bands. Supply is a set
difference, so a home trip visiting all three levels is counted only once.
It becomes immutable after the next home departure. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset Filter Asymptotics
open scoped Classical
variable {s t d e w p q : ℕ} {z : P}

theorem deeper (h : d ≤ e) : reached e t ⊆ reached d t := by
  intro a m
  obtain ⟨i,n,rfl⟩ := mem_image.mp m
  obtain ⟨u,v,k⟩ := mem_filter.mp n
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨u,h.trans_lt v,k⟩,rfl⟩

theorem lead_cut (e : ℕ) :
    z ∈ leaders e t ↔ z ∈ leaders 0 t ∧ e+1 < shell z := by
  constructor
  · intro a
    exact ⟨from_outer a,(mem_filter.mp (mem_filter.mp (mem_filter.mp a).1).1).2⟩
  rintro ⟨m,b⟩
  obtain ⟨a,p⟩ := mem_filter.mp m
  obtain ⟨v,w⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp v).1,b⟩,w⟩,?_⟩
  intro i hi
  obtain ⟨c,r⟩ := mem_filter.mp hi
  obtain ⟨u,h⟩ := mem_filter.mp c
  exact p i (mem_filter.mpr ⟨mem_filter.mpr ⟨u,by omega⟩,r⟩)

theorem inside (h : d ≤ e) : leaders e t ⊆ leaders d t := by
  intro z a
  rw [lead_cut] at a ⊢
  exact ⟨a.1,by have := a.2;omega⟩

noncomputable def trips (w d t : ℕ) := reached d t \ reached (d+w) t
noncomputable def activations (w d t : ℕ) := leaders d t \ leaders (d+w) t

theorem in_band : z ∈ activations w d t ↔
    z ∈ leaders 0 t ∧ d+1 < shell z ∧ shell z ≤ d+w+1 := by
  constructor
  · intro m
    obtain ⟨l,u⟩ := mem_sdiff.mp m
    obtain ⟨a,b⟩ := (lead_cut d).mp l
    exact ⟨a,b,le_of_not_gt fun c => u ((lead_cut _).mpr ⟨a,c⟩)⟩
  rintro ⟨a,b,c⟩
  exact mem_sdiff.mpr ⟨(lead_cut _).mpr ⟨a,b⟩,fun h =>
    c.not_gt ((lead_cut _).mp h).2⟩

theorem trips_mono (w d : ℕ) (st : s ≤ t) : trips w d s ⊆ trips w d t := by
  intro h a
  obtain ⟨l,u⟩ := mem_sdiff.mp a
  refine mem_sdiff.mpr ⟨reaches_mono d st l,fun m => u ?_⟩
  obtain ⟨i,n,rfl⟩ := mem_image.mp m
  obtain ⟨j,z,e⟩ := mem_image.mp l
  have less : entries 0 i < entries 0 s := e ▸ (mem_filter.mp z).2.2
  have prior : i < s := lt_of_not_ge (fun h => less.not_ge (rising 0 h))
  exact mem_image.mpr ⟨i,mem_filter.mpr
    ⟨mem_range.mpr (by omega),(mem_filter.mp n).2.1,less⟩,rfl⟩

theorem activations_mono (w d : ℕ) (st : s ≤ t) :
    activations w d s ⊆ activations w d t := by
  intro z h
  exact in_band.mpr ⟨leaders_mono 0 st (in_band.mp h).1,(in_band.mp h).2⟩

theorem split_supply (w d t : ℕ) :
    (trips w d t).card + (reached (d+w) t).card = (reached d t).card :=
  card_sdiff_add_card_eq_card (deeper (by omega))

theorem split_faces (w d t : ℕ) :
    (activations w d t).card + (leaders (d+w) t).card = (leaders d t).card :=
  card_sdiff_add_card_eq_card (inside (by omega))

def PaidBand (p q w d t : ℕ) (bonus : ℕ → ℕ) : Prop :=
  q * (activations w (d+p) t).card ≤ (trips w d t).card + bonus d

/-- Telescope. Any allowance must itself be paid from a nonincreasing reserve. -/
theorem telescope {bonus reserve : ℕ → ℕ} (pos : 0 < w)
    (escrow : ∀ d, bonus d + reserve (d+w) ≤ reserve d)
    (h : ∀ d, PaidBand p q w d t bonus) (d : ℕ) :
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
    have a := ih (d+w) (by omega)
    have c := h d
    unfold PaidBand at c
    have v := congrArg (q * ·) (split_faces w (d+p) t)
    rw [Nat.mul_add, show d+p+w=d+w+p by omega] at v
    have := split_supply w d t
    have := escrow d
    omega

def grant (d : ℕ) := if d=1 then 2 else 0

theorem exact_bands (h : ∀ i, PaidBand 0 1 3 i t grant) (d : ℕ) : Allow 2 d t := by
  have e := telescope (reserve:=fun i => if i≤1 then 2 else 0) (by decide)
    (by intro i; unfold grant;split_ifs <;> omega) h d
  unfold Allow
  simp only [Nat.add_zero,Nat.one_mul] at e
  split_ifs at e <;> omega

theorem shifted_bands (h : ∀ i, PaidBand 1 2 3 i t (fun _ => 0)) (d : ℕ) :
    Enough d t :=
  telescope (reserve:=fun _ => 0) (by decide) (by simp) h d
end TurmiteLean.Highways.PhaseOne.Returns.Home
