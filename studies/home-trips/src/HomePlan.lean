import TripSmall
/-! Assign one home excursion per owner, at capacity q and with p rings of
depth tolerance. Every deeper ring visited on such a trip has a distinct
excursion of its own. The assignments for different cuts need not be solved
separately. All times below are counts of completed physical moves. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset
open scoped Classical
variable {s t i j d u p q : ℕ} {z : P}

/-- A change of home number puts a visit to radius zero between the two dates. -/
theorem separator (h : entries 0 i < entries 0 j) :
    ∃ b, i ≤ b ∧ b < j ∧ row b = 0 := by
  induction j with
  | zero =>
    have := rising 0 (Nat.zero_le i);omega
  | succ j ih =>
    by_cases a : entries 0 i < entries 0 j
    · obtain ⟨b,x,y,f⟩ := ih a
      exact ⟨b,x,by omega,f⟩
    have b : i ≤ j := by
      by_contra! f
      exact (not_le_of_gt h) (rising 0 f)
    rw [outward_step] at h
    split at h
    · next k => exact ⟨j,b,by omega,k.1⟩
    · omega

theorem cut_high (h : d < row i) :
    0 < entries d i ∧ crossesRing d i + 1 = 2 * entries d i := by
  have e := parity d i
  rw [ite_eq_left h] at e
  unfold entries
  omega

theorem cut_low (h : row i ≤ d) :
    crossesRing d i = 2 * entries d i := by
  have e := parity d i
  rw [ite_eq_right (not_lt_of_ge h)] at e
  unfold entries
  omega

theorem nested (_a : d < row i) (b : d < row j)
    (h : entries 0 i < entries 0 j) : entries d i < entries d j := by
  obtain ⟨m,x,y,r⟩ := separator h
  have e := cut_low (d:=d) (i:=m) (by omega)
  have := (cut_high b).2
  have := rising d x
  have := clock_mono d y.le
  omega

theorem back (_a : d < row i) (h : entries 0 i < entries 0 t) :
    entries d i ≤ crossesRing d t / 2 := by
  obtain ⟨m,x,y,r⟩ := separator h
  have e := cut_low (d:=d) (i:=m) (by omega)
  have := rising d x
  have := clock_mono d y.le
  omega

def Eligible (p : ℕ) (z : P) (i : ℕ) : Prop :=
    0 < row i ∧ shell z ≤ row i + p + 1 ∧
      entries 0 (whenRead z 1) < entries 0 i ∧ entries 0 i < entries 0 (whenRead z 3)

def Plan (p q t : ℕ) : Prop :=
    ∃ f : ↥(leaders 0 t) → ℕ × ℕ,
      Function.Injective (fun z => (entries 0 (f z).1,(f z).2)) ∧
      ∀ z, Eligible p z.val (f z).1 ∧ (f z).2 < q

theorem earlier (h : Plan p q t) (le : s ≤ t) : Plan p q s := by
  obtain ⟨f,u,b⟩ := h
  let up : ↥(leaders 0 s) → ↥(leaders 0 t) := fun z => ⟨z.val,leaders_mono 0 le z.property⟩
  have a : Function.Injective up :=
    fun _ _ e => Subtype.ext (congrArg (fun v : ↥(leaders 0 t) => v.val) e)
  exact ⟨f ∘ up,u.comp a,fun z => b (up z)⟩

theorem from_outer (h : z ∈ leaders d t) : z ∈ leaders 0 t := by
  obtain ⟨m,k⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_filter.mp m
  obtain ⟨v,w⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨v,by omega⟩,b⟩,?_⟩
  intro j u e
  have same : shell j = shell z := by rw [← owner_eq j,← owner_eq z,e]
  obtain ⟨r,s⟩ := mem_filter.mp u
  exact k j (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp r).1,by omega⟩,s⟩) e

theorem at_cut (d : ℕ) (h : Plan p q t) :
    (leaders (d+p) t).card ≤ (crossesRing d t / 2) * q := by
  obtain ⟨f,u,b⟩ := h
  let Z := ↥(leaders (d+p) t)
  let up : Z → ↥(leaders 0 t) := fun z => ⟨z.val,from_outer z.property⟩
  let g := fun z : Z => (entries d (f (up z)).1,(f (up z)).2)
  have high (z : Z) : d < row (f (up z)).1 := by
    have a := (mem_filter.mp (mem_filter.mp (mem_filter.mp z.property).1).1).2
    have v := (b (up z)).1.2.1
    change shell z.val ≤ _ at v
    omega
  have inj : Function.Injective g := by
    intro z y e
    obtain ⟨l,r⟩ := Prod.mk.inj e
    have eq : entries 0 (f (up z)).1 = entries 0 (f (up y)).1 := by
      rcases lt_trichotomy (entries 0 (f (up z)).1) (entries 0 (f (up y)).1) with a|a|a
      · exact False.elim (l.not_lt (nested (high z) (high y) a))
      · exact a
      · exact False.elim (l.symm.not_lt (nested (high y) (high z) a))
    have q' : up z = up y := u (Prod.ext eq r)
    exact Subtype.ext (congrArg (fun v : ↥(leaders 0 t) => v.val) q')
  have sub : univ.image g ⊆ Icc 1 (crossesRing d t / 2) ×ˢ range q := by
    intro a m
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    have hi := (b (up z)).1.2.2.2.trans_le (dates (up z)).2.2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(cut_high (high z)).1,back (high z) hi⟩,
      mem_range.mpr (b (up z)).2⟩
  have k := card_le_card sub
  simpa [Z,card_image_of_injective _ inj,Nat.card_Icc] using k

theorem deep (d : ℕ) (h : Plan p q t) :
    snapshot (d+p+1) t ≤ ((2*q*crossesRing d t : ℕ):ℤ) := by
  have u := thirds_upper (d+p) t
  have a := two_sites (d+p) t
  have b := at_cut d h
  have e := Nat.mul_le_mul_right q (Nat.div_mul_le_self (crossesRing d t) 2)
  rw [Nat.mul_right_comm, Nat.mul_comm (crossesRing d t) q] at e
  rw [Nat.mul_assoc]
  omega
end TurmiteLean.Highways.PhaseOne.Returns.Home
