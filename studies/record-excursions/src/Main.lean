module
public import Runs

@[expose] public section


/- Combine gap ownership, the reduced walk estimate and the raw clock bound. All principal inequalities are exact natural-number statements. -/

open Debit
namespace Ant
variable {rawList outList : List Tick} {bs : List Batch}

theorem byHigh {g h : Gap} (v : g.valid outList) (u : h.valid outList)
    (earlier : g.hi.id < h.hi.id) {x : Tick}
    (a : Debit.inside g x = true) (b : Debit.inside h x = true) : False := by
  obtain ⟨_,_,_,_,_,_,no⟩ := u
  simp only [Debit.inside,decide_eq_true_eq] at a b
  have := v.2.2.2.2.1
  have er := no g.hi v.2.1 (by unfold Debit.inside; simp; grind)
  simp [Debit.right,orig,v.2.2.2.1] at er

-- Debit.assigned and Debit.localized adapted to order by the later crossing.
theorem assignedHigh {gs : List Gap} (r : Red rawList outList bs) (ch : Chron rawList)
    (order : gs.Pairwise (fun g h => g.hi.id < h.hi.id))
    (ok : ∀ g ∈ gs, g.valid outList) (clocks : ∀ e, ∃ k, Reads e k rawList) :
    (gs.flatMap (ticket outList bs)).Nodup ∧
    (gs.flatMap (ticket outList bs)).length = (gs.map (charge outList)).sum := by
  have nd : (owned bs).Nodup := by
    have a := ownership r ch
    rw [List.map_append,List.nodup_append] at a
    exact (List.pairwise_map.mp a.1).imp (by intro x y ne e; exact ne (congrArg Tick.id e))
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨f,t⟩ := List.pairwise_cons.mp order
    obtain ⟨d,l⟩ := ih t (by intro h m; exact ok h (by simp [m]))
    have v := ok g (by simp)
    rw [List.flatMap_cons,List.nodup_append,List.length_append,l,
        enough r ch v (clocks _),List.map_cons,List.sum_cons]
    refine ⟨⟨?_,d,?_⟩,rfl⟩
    · exact (nd.sublist List.filter_sublist).sublist (List.take_sublist _ _)
    intro x a y b e
    subst y
    obtain ⟨h,m,u⟩ := List.mem_flatMap.mp b
    exact byHigh v (ok h (by simp [m])) (f h m)
      (List.mem_filter.mp (List.mem_of_mem_take a)).2
      (List.mem_filter.mp (List.mem_of_mem_take u)).2

-- Endpoint map of the face graph. No restriction on S or the order of rewrites.
theorem localizedHigh {gs : List Gap} (r : Red rawList outList bs) (ch : Chron rawList)
    (order : gs.Pairwise (fun g h => g.hi.id < h.hi.id))
    (ok : ∀ g ∈ gs, g.valid outList) (clocks : ∀ e, ∃ k, Reads e k rawList)
    (ends : Site → Face × Face) (S : Face → Bool)
    (incident : ∀ x ∈ rawList, x.face = (ends x.site).1 ∨ x.face = (ends x.site).2)
    (internal : ∀ g ∈ gs, S (ends g.lo.site).1 ∧ S (ends g.lo.site).2) :
    (gs.map (charge outList)).sum ≤ 3 * localN S bs := by
  obtain ⟨nd,l⟩ := assignedHigh r ch order ok clocks
  rw [← l]
  apply Nat.le_trans _ (capacity r S)
  apply nd.length_le_of_subset
  intro x m
  obtain ⟨g,h,a⟩ := List.mem_flatMap.mp m
  obtain ⟨b,t⟩ := List.mem_filter.mp (List.mem_of_mem_take a)
  have origMem := (partition r).mem_iff.mpr (List.mem_append_left _ b)
  have f := incident x (List.mem_filter.mp origMem).1
  have e := internal g h
  simp [Debit.inside] at t
  exact List.mem_filter.mpr ⟨b,by grind⟩

theorem chronology (r : Red rawList outList bs) (ch : Chron rawList) : Chron outList := by
  induction r with
  | done => exact ch
  | @step d a b o ds ok r ih =>
    apply ih
    unfold Chron at *
    simp only [List.pairwise_append,List.pairwise_singleton,List.mem_append,
      List.mem_singleton] at *
    unfold Batch.fake
    grind

def Last3 (l : List Tick) := ∀ a x, l=a++[x] → x.phase=3
theorem preserve (r : Red rawList outList bs) (last : Last3 rawList) : Finish outList := by
  induction r with
  | done =>
    intro a x e
    simp [Debit.right,orig,last a x e]
  | @step d a b o ds ok r ih =>
    apply ih
    rcases List.eq_nil_or_concat b with rfl|⟨b,x,eq⟩
    ·
      rw [List.append_nil] at last
      have := last _ _ rfl
      have := ok.2.1
      grind
    · rw [List.concat_eq_append] at eq
      subst_vars
      intro c y e
      rw [← List.append_assoc] at e
      have j := (List.append_singleton_inj.mp e).2
      subst y
      exact last _ _ (List.append_assoc _ _ _).symm

variable [c : Clock]
theorem localEstimate (t : Nat) (s : P → Bool) (zero : s (0,0)=false)
 (slack : Nat) (last : slack < 60 → Last3 (raw t)) :
 20*timeIn s (raw t) ≤ 49*cost (hit s) (raw t) + slack := by
 obtain ⟨o,ds,r,red⟩ := reduce (raw t)
 have h := survives r _ _ (actual t)
 have a : Good (view 0) := ⟨rfl,parity 0⟩
 have p := runs s zero o red (chronology r (chronological t)) slack
    (fun u => preserve r (last u)) [] o rfl _ _ a h 0 (.inl ⟨zero,rfl⟩)
 obtain ⟨gs,ord,ok,b⟩ := p
 have debit := localizedHigh r (chronological t) ord (fun g m => (ok g m).1)
   (fun e => ⟨_,clocks e t⟩) ends s (incident t) (fun g m => (ok g m).2.1)
 obtain ⟨c,d⟩ := balance r s (incident t)
 omega


#print axioms localEstimate
end Ant
