import TripExample
/-! Group the sites by the farther face. The first site to switch (third read)
represents its whole fibre, forever. There are at most two sites per fibre. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window Windows Finset Filter Asymptotics
open scoped Classical
variable {d t s : ℕ} {z u : P}

noncomputable def thirds (d t : ℕ) := (band (d+1) t).filter (fun z => 3 < pixel t z)
theorem thirds_mono (d : ℕ) (st : s ≤ t) : thirds d s ⊆ thirds d t := by
  intro z h
  obtain ⟨m,u⟩ := mem_filter.mp h
  obtain ⟨v,g⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨image_mono (fun i => (w i).p) (range_mono st) v,g⟩,lt_of_lt_of_le u (mono z st)⟩
theorem thirds_upper (d t : ℕ) : snapshot (d+1) t ≤ 2 * ((thirds d t).card : ℤ) := by
  refine (upper _ _).trans ?_
  have k : fourth d t ⊆ thirds d t := by
    intro z h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,by omega⟩
  have := card_le_card k
  omega

noncomputable def leaders (d t : ℕ) := (thirds d t).filter fun z =>
  ∀ u ∈ thirds d t, owner u = owner z → whenRead z 3 ≤ whenRead u 3

theorem same_date (a : 3 < pixel t z) (b : 3 < pixel t u) (e : whenRead z 3 = whenRead u 3) :
    z = u := by
  obtain ⟨i,l,x,_⟩ := read_site (by decide) a
  obtain ⟨j,m,y,_⟩ := read_site (by decide) b
  have : i = j := by omega
  rw [← x,← y,this]

theorem one_leader (d t : ℕ) : Set.InjOn owner ↑(leaders d t) := by
  intro z h u k e
  obtain ⟨a,b⟩ := mem_filter.mp (show z ∈ leaders d t from h)
  obtain ⟨c,f⟩ := mem_filter.mp (show u ∈ leaders d t from k)
  exact same_date (mem_filter.mp a).2 (mem_filter.mp c).2 (le_antisymm (b _ c e.symm) (f _ a e))

theorem cover_leaders (d t : ℕ) : (leaders d t).image owner = (thirds d t).image owner := by
  refine le_antisymm (image_mono owner (filter_subset _ _)) ?_
  intro g h
  obtain ⟨z,v,rfl⟩ := mem_image.mp h
  let F := (thirds d t).filter fun u => owner u = owner z
  obtain ⟨u,k,m⟩ := exists_min_image F (fun u => whenRead u 3)
    ⟨z,mem_filter.mpr ⟨v,rfl⟩⟩
  obtain ⟨n,e⟩ := mem_filter.mp k
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨n,fun y a b => m y (mem_filter.mpr ⟨a,b.trans e⟩)⟩,e⟩

theorem two_sites (d t : ℕ) : (thirds d t).card ≤ (leaders d t).card * 2 := by
  have e := cover_leaders d t
  have a : (leaders d t).card = ((thirds d t).image owner).card := by
    rw [← e,card_image_of_injOn (one_leader _ _)]
  let F := (thirds d t).image owner
  let ports := fun g : Frame => ({g.a,g.b} : Finset P)
  have sub : thirds d t ⊆ F.biUnion ports := by
    intro z m
    refine mem_biUnion.mpr ⟨owner z,mem_image_of_mem _ m,?_⟩
    simpa [ports] using first_pair z
  rw [a]
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simp [ports,Frame.diff,F]

theorem leaders_mono (d : ℕ) (st : s ≤ t) : leaders d s ⊆ leaders d t := by
  intro z h
  obtain ⟨a,b⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨thirds_mono d st a, fun u m e => ?_⟩
  by_cases p : 3 < pixel s u
  · have k : u ∈ thirds d s := by
      have g := (mem_filter.mp (mem_filter.mp m).1).2
      obtain ⟨i,l,x,_⟩ := read_site (by decide) p
      have w := (read_spec p).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),x⟩,g⟩,p⟩
    exact b _ k e
  · have i := (read_spec (mem_filter.mp a).2).1
    have k := (read_spec (mem_filter.mp m).2).2.1
    by_contra! no
    exact p (k.trans_le (mono u (by omega)))

noncomputable def beginTrip (d t : ℕ) (z : ↥(leaders d t)) := entries d (whenRead z.val 1)
noncomputable def endTrip (d t : ℕ) (z : ↥(leaders d t)) := entries d (whenRead z.val 3)
def Grouped (d t : ℕ) := Assignment (beginTrip d t) (endTrip d t) 1

theorem dates (z : ↥(leaders d t)) :
    1 ≤ beginTrip d t z ∧ beginTrip d t z ≤ endTrip d t z ∧ endTrip d t z ≤ entries d t := by
  obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp z.property).1
  refine ⟨?_,rising d (ordered (by decide) b),rising d (read_spec b).1⟩
  obtain ⟨u,l,e,_⟩ := read_site (n:=1) (by decide) (show 1 < pixel t z.val by omega)
  unfold beginTrip
  rw [l]
  exact (on_trip (i:=u) (d:=d) (by unfold ringAt;rw [e];exact (mem_filter.mp a).2)).1

theorem grouped_iff (d t : ℕ) : Grouped d t ↔ Room (beginTrip d t) (endTrip d t) 1 :=
  assign_iff _ _ _ fun z => (dates z).2.1

theorem local_test (d t : ℕ) : Grouped d t ↔
    ∀ a b, Test (beginTrip d t) (endTrip d t) 1 a b →
      (jobs (beginTrip d t) (endTrip d t) a b).card ≤ b+1-a := by
  simpa [Grouped] using critical_iff (beginTrip d t) (endTrip d t) 1 (fun z => (dates z).2.1)

theorem grouped_prefix (h : Grouped d t) (l : s ≤ t) : Grouped d s := by
  obtain ⟨f,i,p⟩ := h
  let up : ↥(leaders d s) → ↥(leaders d t) := fun z => ⟨z.val,leaders_mono d l z.property⟩
  have j : Function.Injective up := fun _ _ e => Subtype.ext (congrArg (fun v : ↥(leaders d t) => v.val) e)
  exact ⟨f ∘ up,i.comp j,fun z => p (up z)⟩

theorem leader_bound (h : Grouped d t) : (leaders d t).card ≤ entries d t := by
  have a := (grouped_iff _ _).mp h
  by_cases p : 1 ≤ entries d t
  · have u := a 1 (entries d t) p
    have e : jobs (beginTrip d t) (endTrip d t) 1 (entries d t) = univ := by
      ext z
      simp [jobs,(dates z).1,(dates z).2.2]
    rw [e] at u
    simpa using u
  · have e : leaders d t = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z m
      have := dates (d:=d) (t:=t) ⟨z,m⟩
      omega
    simp [e]

theorem grouped_budget (h : Grouped d t) : Budget.Paid 2 2 d t := by
  have a := thirds_upper d t
  have u := two_sites d t
  have w := leader_bound h
  have v : 2*entries d t ≤ crossesRing d t + 1 := by unfold entries;omega
  unfold Budget.Paid
  omega

theorem grouped_step (h : Grouped d t) :
    70 * C (d+1) t ≤ 69 * C d t + 160 := by
  simpa [Budget.scale,Budget.floorCost] using Budget.paid_step (grouped_budget h)

theorem log_of_grouped (p : ∀ t, First t → ∀ d < R t, Grouped d t) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  apply Budget.budget_iff.mp
  refine ⟨2,2,1,0,fun t ht => ?_⟩
  have g : ∀ j ≤ R t, Budget.tally 2 2 t j = j := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro k
      rw [Budget.tally,ite_eq_left (grouped_budget (p t ht _ k)),ih (by omega)]
  rw [g _ le_rfl];omega
end TurmiteLean.Highways.PhaseOne.Returns
