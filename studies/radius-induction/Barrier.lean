import Radius

/-! Last entry. The finite rectangle restricts the colours *needed*
on the future path. It does not assert that stale paint has disappeared. -/
namespace TurmiteLean.Highways.Radius
open Memory Excursions
variable {w : Word} {s : State} {r N : Nat}

def axis : Side → Cell → Int
  | .east,z => z.1
  | .north,z => z.2
  | .south,z => -z.2
  | .west,z => -z.1

def Ahead (w : Word) (s : State) : Prop :=
  ∀ t, axis s.heading s.cell ≤ axis s.heading (pos w s t)

def Ready (r : Nat) (s : State) : Prop :=
  ∀ z, s.symbols z ≠ 0 →
    axis s.heading s.cell ≤ axis s.heading z ∧ gap s.cell z ≤ r ∧
    gap (neighbour s.cell s.heading.opposite) z ≤ r

/-- A run in the half-plane must return through the entrance cut or read
a nonzero beyond the allowed radius. -/
def Barrier (w : Word) (r : Nat) : Prop :=
  ∀ s, Valid w s → Ready r s → Ahead w s → ¬Quiet w s r 0

theorem Ready.painted (h : Ready r s) : Painted s := by
  refine ⟨box s.cell r,fun z out => Classical.byContradiction (fun nz => out (inside ?_))⟩
  have d := (h z nz).2.1
  unfold gap at d ⊢
  omega

theorem Barrier.lower {m : Nat} (b : Barrier w r) (le : m≤r) : Barrier w m := by
  intro a ok h f q
  apply b a ok _ f (q.mono le (Nat.le_refl 0))
  intro z nz
  obtain ⟨x,y,t⟩ := h z nz
  exact ⟨x,by omega,by omega⟩

private theorem growing {p : Nat} {v : Cell} (tr : Translates w s N p v) (hp : 0<p)
    (d : Side) (hd : 0<axis d v) (a : Nat) (ha : N≤a) (k : Nat) :
    ∃ T, ∀ t, T≤t → axis d (pos w s a) - (p:Int) + k ≤ axis d (pos w s t) := by
  have gain (t : Nat) (h : a≤t) :
      axis d (pos w s t)+1 ≤ axis d (pos w s (t+p)) := by
    rw [tr _ (by omega)]
    cases d <;> simp only [axis,shift] at hd ⊢ <;> omega
  induction k with
  | zero =>
    refine ⟨a,?_⟩
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      by_cases u : t<a+p
      · have close := moves w s ht
        unfold gap at close
        cases d <;> simp only [axis] <;> omega
      have h := ih (t-p) (by omega) (by omega)
      have g := gain (t-p) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at g
      omega
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨T+a+p,?_⟩
    intro t ht
    have g := gain (t-p) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at g
    have u := hT (t-p) (by omega)
    omega

/-- An arbitrary late cut can be taken perpendicular to any direction
with positive displacement. Time a is immediately *before* crossing. -/
theorem last_entry {p : Nat} {v : Cell} (tr : Translates w s N p v) (hp : 0<p)
    (d : Side) (hd : 0<axis d v) (M : Nat) :
    ∃ a, M≤a ∧ dir w s (a+1)=d ∧
      ∀ t, a+1≤t → axis d (pos w s (a+1)) ≤ axis d (pos w s t) := by
  let n := N+M
  obtain ⟨T,hi⟩ := growing tr hp d hd n (by unfold n; omega) (p+1)
  let good (k : Nat) := n≤k ∧ ∀ t, k≤t → axis d (pos w s n)<axis d (pos w s t)
  have ex : ∃ k, good k := by
    refine ⟨T+n,by omega,?_⟩
    intro t h
    have u := hi t (by omega)
    omega
  obtain ⟨_|a,⟨lo,h⟩,first⟩ := exists_least_nat good ex
  · exact False.elim ((Int.lt_irrefl _) (h n (by omega)))
  have le : n≤a := Nat.le_of_not_gt (fun gt => (Int.lt_irrefl _) (h n (by omega)))
  have lower : axis d (pos w s a) ≤ axis d (pos w s n) := by
    apply Int.le_of_not_gt
    intro u
    apply first a (by omega)
    refine ⟨le,fun t l => ?_⟩
    by_cases eq : t=a
    · exact eq.symm ▸ u
    exact h t (by omega)
  have up := h (a+1) (by omega)
  have enter : dir w s (a+1)=d ∧ axis d (pos w s (a+1))=axis d (pos w s n)+1 := by
    rw [next_pos] at up ⊢
    generalize dir w s (a+1) = e at up ⊢
    cases d <;> cases e <;> simp [axis,neighbour] at lower up ⊢ <;> omega
  refine ⟨a,by unfold n at le;omega,enter.1,?_⟩
  intro t ht
  rw [enter.2]
  exact h t ht

/-- Restrict the tape at a to sites the actual future uses. -/
noncomputable def trim (w : Word) (s : State) (a : Nat) : State := by
  classical
  exact ⟨pos w s a,dir w s a,fun z => if ∃ t, a≤t ∧ pos w s t=z then ink w s a z else 0⟩

theorem trim_valid (valid : Valid w s) (a : Nat) : Valid w (trim w s a) := by
  intro z
  simp only [trim]
  split
  · exact valid_walk valid a z
  · exact List.length_pos_iff.mpr w.nonempty

theorem trim_exact (w : Word) (s : State) (a i : Nat) :
    pos w (trim w s a) i=pos w s (a+i) ∧ dir w (trim w s a) i=dir w s (a+i) ∧
    ∀ t, a+i≤t → ink w (trim w s a) i (pos w s t)=ink w s (a+i) (pos w s t) := by
  induction i with
  | zero =>
    refine ⟨rfl,rfl,fun t le => ?_⟩
    simp only [ink,walk,trim,Nat.add_zero]
    rw [ite_eq_left ⟨t,le,rfl⟩]
  | succ i ih =>
    obtain ⟨p,d,e⟩ := ih
    have c : old w (trim w s a) i=old w s (a+i) := by
      change ink w (trim w s a) i (pos w (trim w s a) i)=_
      rw [p];exact e (a+i) (by omega)
    have dh : dir w (trim w s a) (i+1)=dir w s (a+i+1) := by
      rw [next_dir,next_dir,c,d]
    simp only [← Nat.add_assoc]
    refine ⟨by rw [next_pos,next_pos,p,dh],dh,fun t ht => ?_⟩
    rw [next_ink,next_ink,c,p,e t (by omega)]

theorem trim_quiet (q : Quiet w s r N) {a : Nat} (le : N≤a) :
    Quiet w (trim w s a) r 0 := by
  intro i j _ h nz skip
  obtain ⟨p,_,e⟩ := trim_exact w s a j
  have eq : old w (trim w s a) j=old w s (a+j) := by
    change ink w (trim w s a) j (pos w (trim w s a) j)=_
    rw [p];exact e (a+j) (by omega)
  rw [eq] at nz
  rw [(trim_exact w s a i).1,p]
  apply q _ _ (by omega) (by omega) nz
  intro t low high
  have z := skip (t-a) (by omega) (by omega)
  rwa [(trim_exact w s a (t-a)).1,p,Nat.add_sub_of_le (by omega)] at z

theorem trim_entrance (q : Quiet w s r N) {a : Nat} (ha : N≤a)
    (future : ∀ t, a+1≤t →
      axis (dir w s (a+1)) (pos w s (a+1)) ≤ axis (dir w s (a+1)) (pos w s t)) :
    Ready r (trim w s (a+1)) ∧ Ahead w (trim w s (a+1)) := by
  have back : neighbour (pos w s (a+1)) (dir w s (a+1)).opposite=pos w s a := by
    rw [next_pos];cases dir w s (a+1) <;>simp [neighbour,Side.opposite]
  have prev (t : Nat) (ht : a+1≤t) : pos w s a≠pos w s t := by
    have u := future t ht
    intro eq
    rw [←eq,next_pos] at u
    generalize dir w s (a+1) = e at u
    cases e <;> simp only [axis,neighbour] at u <;> omega
  constructor
  · intro z nz
    simp only [trim] at nz ⊢
    rw [back]
    split at nz
    next seen =>
      obtain ⟨t,⟨lo,eq⟩,least⟩ := exists_least_nat _ seen
      subst z
      have skip : ∀ i, a+1≤i → i<t → pos w s i≠pos w s t :=
        fun i h g e => least i g ⟨h,e⟩
      have c : old w s t ≠ 0 := by
        change ink w s t (pos w s t) ≠ 0
        rw [untouched lo skip];exact nz
      refine ⟨future t lo,q _ _ (by omega) lo c skip,q _ _ ha (by omega) c ?_⟩
      intro i l e
      by_cases u : i=a
      · exact u.symm ▸ prev t lo
      exact skip i (by omega) e
    next => exact False.elim (nz rfl)
  · intro t
    rw [(trim_exact w s (a+1) t).1]
    exact future _ (by omega)

theorem obstruction (mix : Mixed w) (valid : Valid w s) (q : Quiet w s r N) :
    ¬Barrier w r := by
  obtain ⟨A,p,v,hp,hv,tr⟩ := Highway.of_memory mix valid (q.memory mix valid)
  have dirn : ∃ d, 0<axis d v := by
    by_cases h : 0<v.1
    · exact ⟨.east,h⟩
    by_cases u : v.1<0
    · exact ⟨.west,by simp only [axis];omega⟩
    by_cases k : 0<v.2
    · exact ⟨.north,k⟩
    have z : v.2≠0 := fun e => hv (Prod.ext (by omega) e)
    exact ⟨.south,by simp only [axis];omega⟩
  obtain ⟨a,l,h,f⟩ := last_entry tr hp dirn.choose dirn.choose_spec N
  rw [← h] at f
  obtain ⟨rd,fw⟩ := trim_entrance q l f
  exact fun b => b _ (trim_valid valid _) rd fw (trim_quiet q (by omega))

end TurmiteLean.Highways.Radius
