import Results

/-! Spatial memory. A quiet window forbids a nonzero read at a site
when the head has left its radius since the most recent departure.
It also checks first visits against all recorded positions since N. -/
namespace TurmiteLean.Highways.Radius
open Memory Excursions

def gap (p q : Cell) : Nat := max (p.1-q.1).natAbs (p.2-q.2).natAbs

def Quiet (w : Word) (s : State) (r N : Nat) : Prop :=
  ∀ i j, N ≤ i → i ≤ j → old w s j ≠ 0 →
    (∀ t, i ≤ t → t < j → pos w s t ≠ pos w s j) → gap (pos w s i) (pos w s j) ≤ r

def box (p : Cell) (r : Nat) : List Cell :=
  (List.range (2*r+1)).flatMap fun (i : Nat) =>
    (List.range (2*r+1)).map fun (j : Nat) => (p.1+i-r,p.2+j-r)

variable {w : Word} {s : State} {r N i j : Nat}

theorem inside {x p : Cell} (le : gap x p ≤ r) : x ∈ box p r := by
  unfold gap at le
  refine List.mem_flatMap.mpr ⟨(x.1-p.1+r).toNat,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨(x.2-p.2+r).toNat,List.mem_range.mpr (by omega),?_⟩
  apply Prod.ext <;> simp <;> omega

theorem box_length (p : Cell) (r : Nat) : (box p r).length=(2*r+1)*(2*r+1) := by
  let f := fun (i : Nat) => (List.range (2*r+1)).map fun (j : Nat) =>
    (p.1+i-r,p.2+j-r)
  have len (l : List Nat) : (l.flatMap f).length=l.length*(2*r+1) := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.add_mul]; simp [f,Nat.add_comm]
  exact (len (List.range (2*r+1))).trans (by simp)

theorem moves (w : Word) (s : State) (le : i ≤ j) :
    gap (pos w s i) (pos w s j) ≤ j-i := by
  induction j with
  | zero => simp [show i=0 by omega,gap]
  | succ j ih =>
    by_cases h : i≤j
    · have d := ih h
      rw [next_pos]
      unfold gap at d ⊢
      cases dir w s (j+1) <;> simp only [neighbour] <;> omega
    · simp [show i=j+1 by omega,gap]

theorem Quiet.mono (q : Quiet w s r N) {m l : Nat} (hr : r≤m) (hn : N≤l) :
    Quiet w s m l := fun i j a b c d => Nat.le_trans (q i j (by omega) b c d) hr

theorem Quiet.memory (mix : Mixed w) (valid : Valid w s) (q : Quiet w s r N) :
    BoundedMemory w s := by
  let D := capacity w (box (0,0) r) + 1
  refine ⟨D,N+D,?_⟩
  rintro j hj ⟨nz,skip⟩
  have stay : ∀ i, j-D≤i → i<j → pos w s i ∈ box (pos w s j) r :=
    fun i h k => inside (q i j (by omega) (by omega) nz
      (fun t lo hi => skip t hi (by omega)))
  have u := confinement mix valid _ stay
  unfold D capacity at hj u
  simp only [box_length] at hj u
  omega

theorem quiet_iff_memory (mix : Mixed w) (valid : Valid w s) :
    (∃ r N, Quiet w s r N) ↔ BoundedMemory w s := by
  refine ⟨fun ⟨_,_,q⟩ => q.memory mix valid,?_⟩
  rintro ⟨D,N,h⟩
  refine ⟨D,N,?_⟩
  intro i j lo le nz skip
  by_cases d : j-i≤D
  · exact Nat.le_trans (moves w s le) d
  exact False.elim (h j (by omega) ⟨nz,fun t hi u => skip t (by omega) hi⟩)

/-- One actual first return with an attained distance at least k.
The starting site must be outside the prescribed finite list. -/
def Trip (w : Word) (s : State) (k N : Nat) (avoid : List Cell) : Prop :=
  ∃ a i j, N≤a ∧ a<i ∧ i<j ∧ pos w s a=pos w s j ∧ pos w s j ∉ avoid ∧
    old w s j ≠ 0 ∧ (∀ t, a<t → t<j → pos w s t ≠ pos w s j) ∧
    k ≤ gap (pos w s i) (pos w s j)

theorem distant (paint : Painted s) (miss : ∀ m, ¬Quiet w s r m)
    {avoid : List Cell} (outside : ∀ t, N≤t → pos w s t ∉ avoid) :
    Trip w s (r+1) N avoid := by
  obtain ⟨cs,blank⟩ := painted_walk w paint N
  obtain ⟨m,bound⟩ : ∃ m, ∀ z ∈ cs, (∃ t, N≤t ∧ pos w s t=z) →
      ∃ t, N≤t ∧ t<m ∧ pos w s t=z := by
    clear blank
    induction cs with
    | nil => exact ⟨0,fun z mem => False.elim (List.not_mem_nil mem)⟩
    | cons x xs ih =>
      obtain ⟨b,h⟩ := ih
      by_cases f : ∃ t, N≤t ∧ pos w s t=x
      · obtain ⟨p,lp,ep⟩ := f
        refine ⟨b+p+1,fun z mem hz => ?_⟩
        rcases List.mem_cons.mp mem with eq|u
        · exact ⟨p,lp,by omega,ep.trans eq.symm⟩
        obtain ⟨i,j,k,l⟩ := h z u hz
        exact ⟨i,j,by omega,l⟩
      refine ⟨b,fun z mem hz => h z ?_ hz⟩
      rcases List.mem_cons.mp mem with eq|u
      · exact False.elim (f (eq ▸ hz))
      exact u
  have bad : ∃ i j, N+m≤i ∧ i≤j ∧ old w s j≠0 ∧
      (∀ t, i≤t → t<j → pos w s t≠pos w s j) ∧ r<gap (pos w s i) (pos w s j) := by
    apply Classical.byContradiction
    intro h
    exact miss (N+m) (fun i j l e n g => Nat.le_of_not_gt (fun x => h ⟨i,j,l,e,n,g,x⟩))
  obtain ⟨i,j,lo,le,nz,skip,far⟩ := bad
  have lt : i<j := by
    by_cases eq : i=j
    · simp [eq,gap] at far
    omega
  have hit : ∃ t, N≤t ∧ t<j ∧ pos w s t=pos w s j := by
    by_cases mem : pos w s j ∈ cs
    · obtain ⟨t,l,u,e⟩ := bound _ mem ⟨j,by omega,rfl⟩
      exact ⟨t,l,by omega,e⟩
    apply Classical.byContradiction
    intro none
    apply nz
    change ink w s j (pos w s j)=0
    rw [untouched (by omega : N≤j) (fun t l u e => none ⟨t,l,u,e⟩)]
    exact blank _ mem
  obtain ⟨t,l,u,e⟩ := hit
  obtain ⟨_,⟨a,dist,ha,la,ea⟩,least⟩ := exists_least_nat
    (fun d => ∃ a, j-a=d ∧ N≤a ∧ a<j ∧ pos w s a=pos w s j) ⟨j-t,t,rfl,l,u,e⟩
  exact ⟨a,i,j,ha,Nat.lt_of_not_ge (fun z => skip a z la ea),lt,ea,
    outside j (by omega),nz,fun k p q h => least (j-k) (by omega) ⟨k,rfl,by omega,q,h⟩,far⟩

end TurmiteLean.Highways.Radius
