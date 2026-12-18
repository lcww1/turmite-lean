import TurmiteLean.Highways.SingleRight.PackedRows

/-! Proof that the square computation is exact, including every tie. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine

open Compression
local notation "L" => Parity.turnLeft

theorem cycle (h : Side) : L (L (L (L h))) = h := by cases h <;> rfl

theorem corner_step (z : Grid) (o : Nat) (h : Side) :
    neighbour (corner z o h) (L h) = corner z o (L h) := by
  cases h <;> simp [corner,neighbour,Parity.turnLeft] <;> omega

theorem apart (z : Grid) (o : Nat) (h : Side) :
    let p := corner z o
    p h ≠ p (L h) ∧ p h ≠ p (L (L h)) ∧ p h ≠ p (L (L (L h))) ∧
    p (L h) ≠ p (L (L h)) ∧ p (L h) ≠ p (L (L (L h))) ∧ p (L (L h)) ≠ p (L (L (L h))) := by
  cases h <;> simp [corner,Parity.turnLeft] <;> omega

structure Local (m o : Nat) (z : Grid) (h : Side) (v : Four) (f : Tape) : Prop where
  a : f (corner z o h) = colour m v.a
  b : f (corner z o (L h)) = colour m v.b
  c : f (corner z o (L (L h))) = colour m v.c
  d : f (corner z o (L (L (L h)))) = colour m v.d
  rest : ∀ p, (∀ e, p ≠ corner z o e) → f p = (decode m o z).symbols p

def Four.bound (v : Four) (m : Nat) :=
  v.a ≤ m+1 ∧ v.b ≤ m+1 ∧ v.c ≤ m+1 ∧ v.d ≤ m+1

variable {m o : Nat} {z : Grid} {h : Side} {v : Four} {f : Tape}

theorem Local.putFirst (a : Local m o z h v f) (x : Nat) :
    Local m o z h ⟨x,v.b,v.c,v.d⟩ (put f (corner z o h) (colour m x)) := by
  obtain ⟨ab,ac,ad,_⟩ := apart z o h
  constructor
  · simp [put]
  · simp [put,Ne.symm ab,a.b]
  · simp [put,Ne.symm ac,a.c]
  · simp [put,Ne.symm ad,a.d]
  · intro p hp; simp [put,hp _,a.rest _ hp]

theorem Local.rot (a : Local m o z h v f) :
    Local m o z (L h) ⟨v.b,v.c,v.d,v.a⟩ f :=
  ⟨a.b,a.c,a.d,by rw [cycle]; exact a.a,a.rest⟩

def At (m o : Nat) (z : Grid) (i : Nat) (h : Side) (v : Four) : Prop :=
  ∃ f, Local m o z h v f ∧ run m (decode m o z) i = ⟨corner z o h,h,f⟩

variable {i : Nat}

theorem At.left (a : At m o z i h v) (pos : v.a ≠ 0) (le : v.a ≤ m+1) :
    At m o z (i+1) (L h) ⟨v.b,v.c,v.d,Nat.pred v.a⟩ := by
  obtain ⟨f,b,eq⟩ := a
  have ok := subtract_laps le (show 0+1 ≤ v.a by omega)
  obtain ⟨_,ne,wr,hz⟩ := Bump.next ok
  rw [← hz.zero] at wr
  have e := single (area := [corner z o h]) (d := h)
    (by simp) b.a (decide_eq_false ne) wr
  refine ⟨_,(b.putFirst (Nat.pred v.a)).rot,?_⟩
  rw [run_add,eq]
  have u := e.finish
  simp only [List.length_cons,List.length_nil,Bool.false_eq_true,↓reduceIte,corner_step] at u
  exact u

def leave (go : Bool) (p : Cell) (h : Side) (f : Tape) : State :=
  if go then ⟨neighbour p (Parity.turnRight h),Parity.turnRight h,f⟩ else ⟨p,h,f⟩

def End (m o : Nat) (z : Grid) (go : Bool) (i : Nat) (h : Side) (v : Four) : Prop :=
  ∃ f, Local m o z h v f ∧
    run m (decode m o z) (i+go.toNat) = leave go (corner z o h) h f

def reset (m : Nat) (go : Bool) := if go then m+1 else 0

theorem At.endHere (a : At m o z i h v) (go : Bool) (zero : v.a = 0) :
    End m o z go i h ⟨reset m go,v.b,v.c,v.d⟩ := by
  obtain ⟨f,b,eq⟩ := a
  cases go
  · exact ⟨f,⟨by rw [b.a,zero]; rfl,b.b,b.c,b.d,b.rest⟩,eq⟩
  · refine ⟨_,b.putFirst (m+1),?_⟩
    have read : f (corner z o h) = m := by rw [b.a,zero]; simp [colour]
    have e := single (area := [corner z o h]) (d := h) (r := true) (m := m)
      (by simp) read (by simp) (Nat.mod_eq_of_lt (by omega))
    rw [run_add,eq]
    simp only [colour,↓reduceIte]
    exact e.finish

theorem At.square (a : At m o z 0 h v) (bound : v.bound m) {q : Nat}
    (qa : q ≤ v.a) (qb : q ≤ v.b) (qc : q ≤ v.c) (qd : q ≤ v.d) :
    At m o z (4*q) h ⟨v.a-q,v.b-q,v.c-q,v.d-q⟩ := by
  obtain ⟨f,b,eq⟩ := a
  let p := corner z o
  have step4 : neighbour (p (L (L (L h)))) h = p h := by
    have u := corner_step z o (L (L (L h)))
    rw [cycle] at u
    exact u
  have t := laps (m := m) (k := q) (a := colour m (v.a-q)) (b := colour m (v.b-q))
    (c := colour m (v.c-q)) (i := colour m (v.d-q)) (f := f) (area := [p h,p (L h),p (L (L h)),p (L (L (L h)))])
    (d := h) rfl rfl rfl (cycle h)
    (corner_step z o h) (corner_step z o (L h)) (corner_step z o (L (L h))) step4
    (by simp [p]) (by simp [p]) (by simp [p]) (by simp [p]) (apart z o h)
    (by rw [b.a]; exact subtract_laps bound.1 qa)
    (by rw [b.b]; exact subtract_laps bound.2.1 qb)
    (by rw [b.c]; exact subtract_laps bound.2.2.1 qc)
    (by rw [b.d]; exact subtract_laps bound.2.2.2 qd)
  have e := t.finish
  rw [List.length_replicate] at e
  change decode m o z = _ at eq
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := apart z o h
  refine ⟨_,?_,by rw [eq]; exact e⟩
  constructor
  · simp [put,ab,ac,ad]
  · simp [put,bc,bd]
  · simp [put,cd]
  · simp [put]
  · intro x hx; simp [put,hx _,b.rest _ hx]

private theorem small (a b : Nat) : smaller a b = min a b := by
  simp only [smaller,Bool.cond_eq_ite,Nat.ble_eq,Nat.min_def]

theorem sweep_bound (u : v.bound m) (go : Bool) :
    (sweep (reset m go) h v).vals.bound m := by
  unfold Four.bound at *
  simp only [sweep,Bool.cond_eq_ite,Nat.beq_eq,Nat.sub_eq,reset]
  split <;> split <;> (try split) <;> (try split) <;> simp only [Nat.pred_eq_sub_one] <;> omega

theorem sweep_exact (a : At m o z 0 h v) (u : v.bound m) (go : Bool) :
    let r := sweep (reset m go) h v
    ∃ g, Local m o z h r.vals g ∧ run m (decode m o z) (r.moves+go.toNat) =
      leave go (corner z o r.heading) r.heading g := by
  simp only [sweep,small,Nat.mul_eq,Nat.sub_eq,Nat.add_eq,Bool.cond_eq_ite,Nat.beq_eq]
  let q := min (min v.a v.b) (min v.c v.d)
  have qa : q ≤ v.a := by unfold q; omega
  have qb : q ≤ v.b := by unfold q; omega
  have qc : q ≤ v.c := by unfold q; omega
  have qd : q ≤ v.d := by unfold q; omega
  have k := a.square u qa qb qc qd
  unfold Four.bound at u
  split
  · exact k.endHere go (by assumption)
  · rename_i ha
    have l := k.left ha (by dsimp; omega)
    split
    · rename_i hb
      obtain ⟨g,hg,e⟩ := l.endHere go hb
      have same := hg.rot.rot.rot
      rw [cycle] at same
      exact ⟨g,same,e⟩
    · rename_i hb
      have l' := l.left hb (by dsimp; omega)
      split
      · rename_i hc
        obtain ⟨g,hg,e⟩ := l'.endHere go hc
        have same := hg.rot.rot
        rw [cycle] at same
        exact ⟨g,same,e⟩
      · rename_i hc
        have l'' := l'.left hc (by dsimp; omega)
        obtain ⟨g,hg,e⟩ := l''.endHere go (by dsimp [q]; omega)
        have same := hg.rot
        rw [cycle] at same
        exact ⟨g,same,e⟩

end TurmiteLean.Highways.SingleRight.KernelMachine
