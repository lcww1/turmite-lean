import Return

/-! Two different kinds of finiteness enter this proof. A path confined
to a finite patch has finitely many local states, and cannot repeat one.
A path of bounded length uses only finitely many relative offsets. -/
namespace TurmiteLean.Highways.Excursions
open Memory Short

variable {w : Word} {s : State} {a b : Nat}

-- Local versions of the finite encodings in Memory.Remote and Memory.Repeat.
private theorem patch_codes (hv : Valid w s) (cs : List Cell) :
    ∃ f : Nat → Fin (w.turns.length ^ cs.length), ∀ a b, f a = f b → Patch w s cs a b := by
  induction cs with
  | nil => exact ⟨fun _ => ⟨0,by simp⟩,fun _ _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons c cs ih =>
    obtain ⟨g,hg⟩ := ih
    rw [List.length_cons,Nat.pow_succ]
    let f := finProduct (w.turns.length ^ cs.length) w.turns.length
    let r (t : Nat) : Fin w.turns.length := ⟨ink w s t c,valid_walk hv t c⟩
    refine ⟨fun t => f.toFun (g t,r t),?_⟩
    intro a b h z hz
    have he : (g a,r a) = (g b,r b) := by
      simpa only [f.left_inv] using congrArg f.invFun h
    rcases List.mem_cons.mp hz with eq|hn
    · subst z; exact congrArg (fun j => j.2.val) he.symm
    · exact hg a b (congrArg Prod.fst he) z hn

private theorem collision {n : Nat} (f : Nat → Fin n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  have nd : ((List.range (n+1)).map f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_map,List.getElem_range]
    simp only [List.length_map,List.length_range] at hj
    exact fun he => h ⟨i,j,hij,by omega,he⟩
  have le := nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simp only [List.length_map, List.length_range, List.length_finRange] at le
  omega

theorem no_repeat (mix : Mixed w) (valid : Valid w s) (ab : a<b)
    (eq : walk w s b=walk w s a) : False := by
  have all : ∀ n, walk w s (b+n)=walk w s (a+n) := by
    intro n
    induction n with
    | zero => exact eq
    | succ n ih => exact congrArg (step w) ih
  have ev := same_forever ab (congrArg State.heading eq) (fun i =>
    congrArg (fun z : State => letter w z.read) (all i))
  have p : pos w s b=pos w s a := congrArg State.cell eq
  exact nonzero_shift mix valid (Nat.sub_pos_of_lt ab) ev (by simp [displacement,p])

def capacity (w : Word) (cs : List Cell) : Nat :=
  cs.length * (4 * w.turns.length ^ cs.length)

theorem confinement (mix : Mixed w) (valid : Valid w s) (cs : List Cell)
    (stay : ∀ t, a ≤ t → t<b → pos w s t ∈ cs) : b ≤ a + capacity w cs := by
  apply Nat.le_of_not_gt
  intro long
  obtain ⟨f,hf⟩ := patch_codes valid cs
  let index (i : Nat) : Fin cs.length := if hi : a+i<b then
    ⟨_,List.idxOf_lt_length_iff.mpr (stay (a+i) (by omega) hi)⟩
    else ⟨_,List.idxOf_lt_length_iff.mpr (stay a (by omega) (by omega))⟩
  have get (i : Nat) (hi : a+i<b) : cs[index i]=pos w s (a+i) := by
    simp only [index,dite_eq_left hi]
    exact List.getElem_idxOf _
  let g := finProduct 4 (w.turns.length ^ cs.length)
  let h := finProduct cs.length (4 * w.turns.length ^ cs.length)
  let pair (i : Nat) := (Side.enumeration.toFun (dir w s (a+i)),f (a+i))
  let code (i : Nat) := (index i,g.toFun (pair i))
  obtain ⟨i,j,lt,hi,he⟩ := collision (fun i => h.toFun (code i))
  have same : code i=code j := by simpa only [h.left_inv] using congrArg h.invFun he
  have ix : index i=index j := congrArg Prod.fst same
  have st : pair i=pair j := by
    simpa only [code,g.left_inv] using congrArg g.invFun (congrArg Prod.snd same)
  have hu : j ≤ capacity w cs := hi
  have e : pos w s (a+i)=pos w s (a+j) := by
    exact (get i (by omega)).symm.trans ((congrArg cs.get ix).trans (get j (by omega)))
  have d : dir w s (a+i)=dir w s (a+j) := by
    simpa only [pair,Side.enumeration.left_inv] using
      congrArg Side.enumeration.invFun (congrArg Prod.fst st)
  have t : (walk w s (a+j)).symbols=(walk w s (a+i)).symbols := by
    funext z
    by_cases m : z ∈ cs
    · exact hf _ _ (congrArg Prod.snd st) z m
    · exact untouched (by omega : a+i ≤ a+j)
        (fun u lo up eq => m (eq ▸ stay u (by omega) (by omega)))
  apply no_repeat (a:=a+i) (b:=a+j) mix valid (by omega)
  unfold pos at e
  unfold dir at d
  cases x : walk w s (a+i)
  cases y : walk w s (a+j)
  rw [x,y] at e d t
  simp only [State.mk.injEq] at *
  exact ⟨e.symm,d.symm,t⟩

def Wide (w : Word) (s : State) :=
  ∀ N (offsets : List Cell), ∃ a c b, N≤a ∧ a≤c ∧ c<b ∧
    pos w s a=pos w s b ∧ displacement w s a c ∉ offsets

def DeepRead (w : Word) (s : State) :=
  ∀ N D (except offsets : List Cell), ∃ a c b, N≤a ∧ a+D<b ∧ a≤c ∧ c<b ∧
    pos w s a=pos w s b ∧ pos w s b ∉ except ∧ old w s b≠0 ∧
    (∀ t, a<t → t<b → pos w s t ≠ pos w s b) ∧ displacement w s a c ∉ offsets

theorem deep_read (mix : Mixed w) (valid : Valid w s) (paint : Painted s) (nh : ¬Highway w s) :
    DeepRead w s := by
  intro N D except offsets
  obtain ⟨a,b,lo,len,out,eq,r,_,gap⟩ :=
    remote_feedback mix valid paint nh (D+capacity w offsets) N except
  apply Classical.byContradiction
  intro h
  have keep : ∀ t, a≤t → t<b → pos w s t ∈ offsets.map (shift (pos w s a)) := by
    intro t p q
    have mem : displacement w s a t ∈ offsets := Classical.byContradiction (fun u =>
      h ⟨a,t,b,lo,by omega,p,q,eq,out,r,gap,u⟩)
    refine List.mem_map.mpr ⟨_,mem,?_⟩
    apply Prod.ext <;> simp [displacement,shift] <;> omega
  have bound := confinement mix valid _ keep
  simp only [capacity,List.length_map] at bound len
  omega

theorem DeepRead.wide (deep : DeepRead w s) : Wide w s := by
  intro N offsets
  obtain ⟨a,c,b,ha,_,i,j,p,_,_,_,h⟩ := deep N 0 [] offsets
  exact ⟨a,c,b,ha,i,j,p,h⟩

def offsetsOf : Nat → List Cell
  | 0 => [(0,0)]
  | k+1 => offsetsOf k ++ (offsetsOf k).flatMap (fun z =>
      [neighbour z .north,neighbour z .east,neighbour z .south,neighbour z .west])

private theorem move_mem (k : Nat) (h : a≤b) (len : b≤a+k) :
    displacement w s a b ∈ offsetsOf k := by
  induction k generalizing b with
  | zero => simp [show b=a by omega,displacement,offsetsOf]
  | succ k ih =>
    rw [offsetsOf,List.mem_append]
    by_cases lt : b≤a+k
    · exact Or.inl (ih h lt)
    obtain _|b := b
    · omega
    right
    refine List.mem_flatMap.mpr ⟨_,ih (b:=b) (by omega) (by omega),?_⟩
    unfold displacement
    rw [next_pos]
    cases dir w s (b+1) <;> simp [neighbour] <;> omega

theorem Wide.no_highway (wide : Wide w s) : ¬Highway w s := by
  rintro ⟨N,p,v,hp,hv,tr⟩
  obtain ⟨a,c,b,lo,i,j,eq,out⟩ := wide N (offsetsOf (horizon p v))
  have bound := return_lag tr hp hv lo (by omega) eq.symm
  exact out (move_mem _ i (by omega))

theorem wide_iff (mix : Mixed w) (valid : Valid w s) (paint : Painted s) :
    Wide w s ↔ ¬BoundedMemory w s := by
  rw [← highway_iff_memory mix valid paint]
  exact ⟨Wide.no_highway, fun h => (deep_read mix valid paint h).wide⟩

end TurmiteLean.Highways.Excursions
