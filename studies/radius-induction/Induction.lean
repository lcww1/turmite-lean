import Barrier

namespace TurmiteLean.Highways.Radius
open Memory Excursions Short
variable {w : Word} {s : State} {r : Nat}

/-- The barrier forces an excursion after every time cutoff even if a
finite collection of base sites is excluded. -/
theorem Barrier.trips (b : Barrier w r) (mix : Mixed w) (valid : Valid w s)
    (paint : Painted s) (M : Nat) (avoid : List Cell) : Trip w s (r+1) M avoid := by
  by_cases tr : Highway w s
  · obtain ⟨N,p,v,hp,ne,ht⟩ := tr
    obtain ⟨A,_,out⟩ := avoids ht hp ne avoid
    obtain ⟨a,i,j,h,l,t⟩ := distant (r:=r) (N:=M+A) (avoid:=avoid) paint
      (fun _ q => obstruction mix valid q b) (fun u hu => out u (by omega))
    exact ⟨a,i,j,by omega,l,t⟩
  · obtain ⟨a,i,j,h,_,l,u,e,m,n,k,f⟩ :=
      deep_read mix valid paint tr M 0 avoid (box (0,0) r)
    have d : r<gap (pos w s i) (pos w s j) := by
      apply Nat.lt_of_not_ge
      intro le
      apply f; apply inside
      simp only [gap,displacement,e] at le ⊢
      omega
    have lt : a<i := by
      by_cases q : a=i
      · subst i; simp [e,gap] at d
      omega
    exact ⟨a,i,j,h,lt,u,e,m,n,k,d⟩

theorem incompatible {M : Nat} {avoid : List Cell} (q : Quiet w s r M)
    (h : Trip w s (r+1) M avoid) : False := by
  obtain ⟨a,i,j,m,l,u,_,_,n,skip,z⟩ := h
  have d := q i j (by omega) (by omega) n (fun t lo hi => skip t (by omega) hi)
  omega

theorem barrier_iff (mix : Mixed w) :
    Barrier w r ↔ ∀ s, Valid w s → Painted s →
      ∀ M avoid, Trip w s (r+1) M avoid := by
  refine ⟨fun b _ v p => b.trips mix v p,?_⟩
  intro t u valid rd _ q
  exact incompatible q (t u valid rd.painted 0 [])

/-- An obstruction to one induction step. Every demanded trip reaches
exactly the proposed radius, since the same seed satisfies Quiet at it. -/
def Saturated (w : Word) (r : Nat) :=
  ∃ s, Valid w s ∧ Ready r s ∧ Ahead w s ∧ Quiet w s r 0 ∧
    ∀ M avoid, Trip w s r M avoid

theorem radius_step (mix : Mixed w) :
    Barrier w (r+1) ↔ Barrier w r ∧ ¬Saturated w (r+1) := by
  constructor
  · intro h
    refine ⟨h.lower (by omega),?_⟩
    rintro ⟨s,v,rd,a,q,_⟩
    exact h s v rd a q
  · rintro ⟨b,h⟩ s v rd a q
    exact h ⟨s,v,rd,a,q,b.trips mix v rd.painted⟩

theorem all_barriers (mix : Mixed w) :
    (∀ r, Barrier w r) ↔ ∀ s, Valid w s → Painted s → ¬BoundedMemory w s := by
  constructor
  · intro b s v _ h
    obtain ⟨r,N,q⟩ := (quiet_iff_memory mix v).mpr h
    exact obstruction mix v q (b r)
  · intro h m s v rd _ q
    exact h s v rd.painted (q.memory mix v)

theorem induction_criterion (mix : Mixed w) (base : Barrier w r) :
    (∀ k, r≤k → ¬Saturated w (k+1)) ↔
      ∀ s, Valid w s → Painted s → ¬BoundedMemory w s := by
  rw [← all_barriers mix]
  constructor
  · intro step k
    induction k with
    | zero => exact base.lower (by omega)
    | succ k ih =>
      by_cases h : r≤k
      · exact (radius_step mix).mpr ⟨ih,step k h⟩
      exact base.lower (by omega)
  exact fun b k _ => ((radius_step mix).mp (b (k+1))).2

/-- Every missed step is witnessed by a translating finite seed
whose heading points into the half-plane it never leaves. -/
theorem saturated_highway (mix : Mixed w) (sat : Saturated w r) :
    ∃ s, Painted s ∧ Valid w s ∧ Ready r s ∧ Ahead w s ∧ Highway w s ∧
      Quiet w s r 0 ∧ ∀ M avoid, Trip w s r M avoid := by
  obtain ⟨u,v,rd,a,q,t⟩ := sat
  exact ⟨u,rd.painted,v,rd,a,Highway.of_memory mix v (q.memory mix v),q,t⟩

/-- A bound on the memory radius of the actual blank path is enough to
produce a finite-seed counterexample. The converse concerns finite seeds. -/
theorem blank_if_no_saturation (mix : Mixed w) (base : Barrier w r)
    (step : ∀ k, r≤k → ¬Saturated w (k+1)) :
    ¬ BoundedMemory w blank ∧ DeepRead w blank := by
  have nz := (induction_criterion mix base).mp step blank (valid_blank w) paint_blank
  exact ⟨nz,deep_read mix (valid_blank w) paint_blank (fun h => nz (h.memory paint_blank))⟩

end TurmiteLean.Highways.Radius
