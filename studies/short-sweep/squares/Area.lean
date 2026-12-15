import Approach

/-!
# Exact area from raw departure counts

A position is counted on its first departure. Counting through departure t
includes the terminal position at move t, with no assumption about its colour.
The cardinality theorem below identifies this number with the size of the
set of physical head positions, including the origin and all cleared cells.
-/
namespace StripMotion
open StripGeometry

def charge (s : State Nat) : Nat := if s.tape s.head.loc=0 then 1 else 0

def fresh (w : Rule Nat) (s : State Nat) : Nat → Nat
  | 0 => 0
  | n+1 => charge s + fresh w (step w s) n

theorem fresh_append (w : Rule Nat) (s : State Nat) (n m : Nat) :
    fresh w s (n+m) = fresh w s n + fresh w (run w s n) m := by
  induction n generalizing s with
  | zero => simp [fresh,run]
  | succ n ih =>
    rw [Nat.succ_add,fresh,ih,fresh,run,Nat.add_assoc]

theorem fresh_next (w : Rule Nat) (s : State Nat) (n : Nat) :
    fresh w s (n+1) = fresh w s n + charge (run w s n) := by
  rw [fresh_append]
  simp [fresh]

def Area (w : Word) (t : Nat) := fresh (raw w.cyclic) blankWalk (t+1)

def Territory (w : Word) (t : Nat) (z : Cell) :=
  ∃ i, i≤t ∧ pathOf w i=z

def HasSize (P : Cell → Prop) (n : Nat) :=
  ∃ xs : List Cell, xs.Nodup ∧ xs.length=n ∧ ∀ z,z∈xs ↔ P z

theorem seen_step (v : Table) (s : State Nat) (z : Cell) :
    (step (raw v) s).tape z ≠ 0 ↔ z=s.head.loc ∨ s.tape z≠0 := by
  simp only [step,write,raw]
  split <;> simp_all

theorem support_step (v : Table) (s : State Nat) (n : Nat)
    (sz : HasSize (fun z => s.tape z≠0) n) :
    HasSize (fun z => (step (raw v) s).tape z≠0) (n+charge s) := by
  obtain ⟨xs,nd,ln,h⟩ := sz
  by_cases fresh : s.tape s.head.loc=0
  · refine ⟨s.head.loc::xs,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
    · simp [h,fresh]
    · simp [charge,ln,fresh]
    · intro z
      simp only [List.mem_cons,h,seen_step]
  · refine ⟨xs,nd,?_,?_⟩
    · simp [charge,ln,fresh]
    · intro z
      simp only [h,seen_step]
      constructor
      · exact Or.inr
      · rintro (rfl|hz)
        · exact fresh
        · exact hz

theorem support_run (v : Table) (n : Nat) :
    HasSize (fun z => (run (raw v) blankWalk n).tape z≠0)
      (fresh (raw v) blankWalk n) := by
  induction n with
  | zero => exact ⟨[],by simp,rfl,by simp [run,blankWalk]⟩
  | succ n ih =>
    rw [fresh_next]
    have eq : run (raw v) blankWalk (n+1)=step (raw v) (run (raw v) blankWalk n) := by
      rw [run_add];rfl
    rw [eq]
    exact support_step _ _ _ ih

theorem raw_seen (v : Table) (n : Nat) (z : Cell) :
    (run (raw v) blankWalk n).tape z≠0 ↔
    ∃ i, i<n ∧ (run (raw v) blankWalk i).head.loc=z := by
  induction n with
  | zero => simp [run,blankWalk]
  | succ n ih =>
    have eq : run (raw v) blankWalk (n+1)=step (raw v) (run (raw v) blankWalk n) := by
      rw [run_add];rfl
    rw [eq,seen_step,ih]
    constructor
    · rintro (e|⟨i,hi,he⟩)
      · exact ⟨n,by omega,e.symm⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases e : i=n
      · exact Or.inl (by rw [←e,he])
      · exact Or.inr ⟨i,by omega,he⟩

theorem area_cardinality (w : Word) (t : Nat) : HasSize (Territory w t) (Area w t) := by
  obtain ⟨xs,hd,len,seen⟩ := support_run w.cyclic (t+1)
  refine ⟨xs,hd,len,?_⟩
  intro z
  simp only [seen,raw_seen]
  have eq (i : Nat) : pathOf w i=(run (raw w.cyclic) blankWalk i).head.loc := by
    have a := w.run_project blankWalk i
    rw [project_blankWalk] at a
    unfold pathOf
    rw [←a]
    rfl
  simp [Territory,eq,Nat.lt_succ_iff]

theorem area_mono (w : Word) {s t : Nat} (le : s≤t) : Area w s ≤ Area w t := by
  unfold Area
  have h := fresh_append (raw w.cyclic) blankWalk (s+1) (t-s)
  rw [show s+1+(t-s)=t+1 by omega] at h
  omega

variable {w : Rule Nat} {p : Plan} {a b n : Nat} {s u : State Nat} {A P : Cell → Prop}

theorem Same.gain {v : Cell} (sync : Same A v s u) (pass : Within w A s n) :
    fresh w u n=fresh w s n := by
  induction n generalizing s u with
  | zero => rfl
  | succ n ih =>
    have inside : A s.head.loc := pass 0 (by omega)
    have k : u.head.loc=add s.head.loc v := congrArg Pose.loc sync.1
    have eq : charge u=charge s := by
      simp only [charge,k,sync.2 _ inside]
    rw [fresh,fresh,eq,ih (sync.next inside) pass.tail]

theorem Copies.gain (cp : Copies p a b A)
    (out : ∀z,P z → p.Exterior 0 z) (sub : ∀z,A z → P z) (pass : Within w A s n)
    (h : Matches p a b P s.tape u.tape)
    (startHead : u.head = s.head.shift (cp.offset 0))
    (chain : ∀ i,i<cp.last → (run w s n).head.shift (cp.offset i) = s.head.shift (cp.offset (i+1)))
    (k : Nat) (hk : k≤cp.last+1) :
    fresh w u (k*n)=k*fresh w s n := by
  induction k with
  | zero => simp [fresh]
  | succ k ih =>
    obtain ⟨done,head,_⟩ := cp.prefix_copies w s u n out sub pass h startHead chain k (by omega)
    have sync := cp.aligned w s u n sub (by omega) done head
    rw [Nat.succ_mul,fresh_append,ih (by omega),sync.gain pass,Nat.succ_mul]

structure Tallied (p : Plan) (P : Cell → Prop) (w : Rule Nat)
    (c : Corner) (s : State Nat) (d : Corner) (t : State Nat) (time gain : Duration) : Prop where
  checked : Checked p P w c s d t time
  cost : ∀ a b u, (∀ z,P z → p.Exterior 0 z) → Aligned p P a b c s u →
    fresh w u (time a b)=gain a b

theorem Tallied.join {c d e : Corner} {t z : State Nat} {i j k l : Duration}
    (f : Tallied p P w c s d t i j) (g : Tallied p P w d t e z k l) :
    Tallied p P w c s e z (fun a b => i a b + k a b) (fun a b => j a b + l a b) := by
  refine ⟨Checked.seq f.checked g.checked,?_⟩
  intro a b u out start
  rw [fresh_append,f.cost _ _ u out start,g.cost _ _ _ out (f.checked.transport out start).1]

end StripMotion
#print axioms StripMotion.area_cardinality
