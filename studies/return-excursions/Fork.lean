import Mirrors

/-! Locate an old read from two matching strings of turns. Both the sign
of the original heading and the absolute positions may be supplied independently.
We use equal initial headings in the main definition. -/
namespace TurmiteLean.Highways.Excursions
open Memory Short
set_option maxHeartbeats 1000000

def turnAt (w : Word) (s : State) (t : Nat) := letter w (old w s t)

def Predicts (w : Word) (k : Nat) : Prop :=
  ∀ c d : Fin w.turns.length,
   (∀ i : Fin k, letter w ((c.val+i.val)%w.turns.length)=letter w ((d.val+i.val)%w.turns.length)) →
    letter w ((c.val+k)%w.turns.length)=letter w ((d.val+k)%w.turns.length)

def Fork (w : Word) (s : State) (a b n : Nat) : Prop :=
  dir w s b=dir w s a ∧ (∀ j, j<n → turnAt w s (b+j)=turnAt w s (a+j)) ∧
    turnAt w s (b+n)≠turnAt w s (a+n)

def AtSite (w : Word) (s : State) (a n D : Nat) : Prop :=
  ∃ i, i≤n ∧ pos w s (a+i)=pos w s (a+n) ∧ LongRead w s D (a+i)

variable {w : Word} {s : State} {a b n D k : Nat}

theorem shifted {v : Cell}
    (hd : dir w s b=dir w s a) (hp : pos w s b=shift v (pos w s a))
    (eq : ∀ j, j<n → turnAt w s (b+j)=turnAt w s (a+j)) :
    pos w s (b+n)=shift v (pos w s (a+n)) ∧ dir w s (b+n)=dir w s (a+n) := by
  induction n with
  | zero => exact ⟨hp,hd⟩
  | succ n ih =>
    obtain ⟨p,d⟩ := ih (fun j hj => eq j (by omega))
    have h : dir w s (b+n+1)=dir w s (a+n+1) := by
      rw [next_dir,next_dir w s (a+n),d,show letter w _=letter w _ from eq n (by omega)]
    simp only [← Nat.add_assoc]
    exact ⟨by rw [next_pos,next_pos w s (a+n),p,h,shift_neighbour],h⟩

private theorem same_visits {v : Cell}
    (aligned : ∀ i, i≤n → pos w s (b+i)=shift v (pos w s (a+i))) (i : Nat) (hi : i≤n) :
    pos w s (a+i)=pos w s (a+n) ↔ pos w s (b+i)=pos w s (b+n) := by
  rw [aligned i hi,aligned n (by omega)]
  exact ⟨congrArg _,shift_injective _⟩

private theorem earlier (long : ¬AtSite w s a n D) (nonzero : old w s (a+n)≠0) (space : D≤n) :
    ∃ i, i<n ∧ n≤i+D ∧ pos w s (a+i)=pos w s (a+n) := by
  apply Classical.byContradiction
  intro h
  apply long
  refine ⟨n,Nat.le_refl n,rfl,nonzero,?_⟩
  intro j hj hjd e
  exact h ⟨j-a,by omega,by omega,by rw [show a+(j-a)=j by omega,e]⟩

private theorem consecutive {i : Nat} (lt : i<n)
    (eq : pos w s (a+i)=pos w s (a+n))
    (skip : ∀ j, i<j → j<n → pos w s (a+j)≠pos w s (a+n)) :
    old w s (a+n)=(old w s (a+i)+1)%w.turns.length := by
  change ink w s (a+n) (pos w s (a+n))=_
  rw [untouched (show a+i+1≤a+n by omega) (by
    intro j h l
    have q := skip (j-a) (by omega) (by omega)
    rwa [show a+(j-a)=j by omega] at q),next_ink,ite_eq_left eq.symm]

private theorem retreat {i : Nat} (lt : i<n)
    (eq : pos w s (a+i)=pos w s (a+n)) (h : ¬ AtSite w s a n D) :
    ¬AtSite w s a i D := by
  rintro ⟨j,hj,p,z⟩
  exact h ⟨j,by omega,p.trans eq,z⟩

private theorem histories {v : Cell} (valid : Valid w s)
    (ha : ¬ AtSite w s a n D) (hb : ¬ AtSite w s b n D)
    (aligned : ∀ i, i≤n → pos w s (b+i)=shift v (pos w s (a+i)))
    (same : ∀ i, i<n → turnAt w s (b+i)=turnAt w s (a+i))
    (ne : old w s (b+n)≠old w s (a+n)) (length : k*D≤n) :
    ∃ c d : Fin w.turns.length,
      old w s (b+n)=(c.val+k)%w.turns.length ∧ old w s (a+n)=(d.val+k)%w.turns.length ∧
      ∀ j, j<k → letter w ((c.val+j)%w.turns.length)=letter w ((d.val+j)%w.turns.length) := by
  induction k generalizing n with
  | zero =>
    exact ⟨⟨_,read_valid valid (b+n)⟩,⟨_,read_valid valid (a+n)⟩,
      (Nat.mod_eq_of_lt (read_valid valid _)).symm,(Nat.mod_eq_of_lt (read_valid valid _)).symm,
      fun _ h => False.elim (by omega)⟩
  | succ k ih =>
    rw [Nat.succ_mul] at length
    have found : ∃ i, i<n ∧ n≤i+D ∧ pos w s (a+i)=pos w s (a+n) := by
      by_cases r : old w s (a+n)=0
      · obtain ⟨i,lt,sp,p⟩ := earlier hb (by omega) (by omega)
        exact ⟨i,lt,sp,(same_visits aligned i (by omega)).mpr p⟩
      exact earlier ha r (by omega)
    obtain ⟨j,lt,sp,p⟩ := found
    obtain ⟨z,⟨i,dist,li,si,pi⟩,best⟩ := exists_least_nat
      (fun z => ∃ i, n-i=z ∧ i<n ∧ n≤i+D ∧ pos w s (a+i)=pos w s (a+n))
      ⟨n-j,j,rfl,lt,sp,p⟩
    have sk : ∀ j, i<j → j<n → pos w s (a+j)≠pos w s (a+n) :=
      fun j lo hi e => best (n-j) (by omega) ⟨j,rfl,hi,by omega,e⟩
    have pb := (same_visits aligned i (by omega)).mp pi
    have ca := consecutive li pi sk
    have cb := consecutive li pb (fun j lo hi e => sk j lo hi ((same_visits aligned j (by omega)).mpr e))
    obtain ⟨c,d,u,r,h⟩ := ih (retreat li pi ha) (retreat li pb hb)
      (fun m hm => aligned m (by omega)) (fun m hm => same m (by omega))
      (fun e => ne (by rw [cb,ca,e])) (by omega)
    refine ⟨c,d,?_,?_,?_⟩
    · rw [cb,u,Nat.mod_add_mod,Nat.add_assoc]
    · rw [ca,r,Nat.mod_add_mod,Nat.add_assoc]
    intro l hl
    by_cases eq : l=k
    · subst l;rw [← u,← r];exact same i li
    exact h l (by omega)

/-- A fork after kD matching turns forces a nonzero read with no previous
departure during the preceding D moves, at one of the two branching sites
within the compared histories (including their ends). -/
theorem locate (valid : Valid w s) (pred : Predicts w k)
    (fork : Fork w s a b n) (long : k*D≤n) :
    AtSite w s a n D ∨ AtSite w s b n D := by
  apply Classical.byContradiction
  intro h
  obtain ⟨hd,same,div⟩ := fork
  let v : Cell := ((pos w s b).1-(pos w s a).1,(pos w s b).2-(pos w s a).2)
  have hp : pos w s b=shift v (pos w s a) := by
    apply Prod.ext <;> simp only [shift,v] <;> omega
  have alg (i) (hi : i≤n) := (shifted hd hp (n:=i) (fun j hj => same j (by omega))).1
  obtain ⟨c,d,x,y,r⟩ := histories valid (fun e => h (.inl e)) (fun e => h (.inr e))
    alg same (fun e => div (congrArg (letter w) e)) long
  apply div
  unfold turnAt
  rw [x,y]
  exact pred c d (fun i => r _ i.isLt)

end TurmiteLean.Highways.Excursions
