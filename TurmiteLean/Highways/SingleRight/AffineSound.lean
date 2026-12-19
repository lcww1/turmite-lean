import TurmiteLean.Highways.SingleRight.AffineSweep

/-! Link the finite grid, including both unbounded row stacks, to Reached.
Time is constrained by two independent coordinates, value at 2048 and slope. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Affine

open Compression

def field (o : Nat) (z : Grid) : Field := fun p => unpack (dist 2736 o z p)

def board (o : Nat) (z : Grid) (t : Line) : Board :=
  ⟨corner z o z.h,z.h,t,field o z⟩

def Exact (o : Nat) (s : Snapshot) : Prop :=
  ∃ t : Line, t.atK 2048 = s.grid.clock ∧ t.slope = s.slope ∧
    Reached lengthLine (board o s.grid t)

variable {o : Nat} {z : Grid} {s : Snapshot} {t : Line} {v : Four} {h : Side}

theorem start_field (o : Nat) : field o (start o) = fun _ => lengthLine := by
  funext p
  have e (i : Nat) : read 2736 0 i = 2736 := by
    change ((0 >>> (12*i)) % 4096) ^^^ 2736 = 2736
    rw [Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod,Nat.zero_xor]
  have rows (j : Int) : row (start o) j = 0 := by simp [row,start,stack]
  simp only [field,dist,rows,e,ite_self]
  rfl

theorem exact_origin (o : Nat) : Exact o (origin o) := by
  refine ⟨⟨0,0⟩,rfl,rfl,?_⟩
  change Reached lengthLine (board o (start o) _)
  unfold board
  rw [start_field,show corner (start o) o (start o).h = (0,0) by simp [corner,start]]
  exact .start

theorem valid (a : Reached lengthLine (board o z t)) : Valid 2736 o z := by
  intro p
  have b := a.bound 2048 p
  change (unpack (dist 2736 o z p)).atK 2048 ≤ 2736+1 at b
  rwa [unpack_id] at b

theorem clean_view (a : Reached lengthLine (board o z t)) : check (view 2736 z) = true := by
  have each (p : Cell) : clean (dist 2736 o z p) = true := by
    rw [clear_iff]
    simpa only [board,field,unpack,lengthLine,Line.atK,Nat.mul_zero,Nat.add_zero] using a.bound 0 p
  obtain ⟨u,b,c,d⟩ := ordered 2736 o z z.h
  simp only [check,view,← u,← b,← c,← d,each,Bool.and_self]

theorem beginAt (a : Reached lengthLine (board o z t)) :
    At o z (field o z) t z.h (view 2736 z) := by
  obtain ⟨u,b,c,d⟩ := ordered 2736 o z z.h
  exact ⟨_,⟨congrArg unpack u,congrArg unpack b,congrArg unpack c,
    congrArg unpack d,fun _ _ => rfl⟩,a⟩

theorem Local.unique {ref f g : Field}
    (a : Local o z ref h v f) (b : Local o z ref h v g) : f = g := by
  funext p
  by_cases u : ∀ e, p ≠ corner z o e
  · exact (a.rest p u).trans (b.rest p u).symm
  obtain ⟨e,eq⟩ := Classical.not_forall.mp u
  have eq' := Classical.not_not.mp eq
  subst p
  have aa := a.a.trans b.a.symm
  have bb := a.b.trans b.b.symm
  have cc := a.c.trans b.c.symm
  have dd := a.d.trans b.d.symm
  cases e <;> cases h <;> first | exact aa | exact bb | exact cc | exact dd

theorem placed_field (o : Nat) (z : Grid) {r : Result} (b : r.vals.bound 2736) :
    Local o z (field o z) z.h r.vals (field o (place 2736 z r)) := by
  have hm : 2736+1 < 4096 := by decide
  have ht := ordered 2736 o (place 2736 z r) z.h
  dsimp only at ht
  rw [placed z hm b] at ht
  obtain ⟨a,c,d,e⟩ := ht
  exact ⟨congrArg unpack a,congrArg unpack c,congrArg unpack d,congrArg unpack e,
    fun p away => congrArg unpack (untouched hm b p away)⟩

theorem Exact.swept (a : Exact o s) (go : Bool)
    (ok : (update (reset 2736 go) s).safe = true) :
    let w := update (reset 2736 go) s
    ∃ t : Line, t.atK 2048 = w.grid.clock ∧ t.slope = w.slope ∧
      Reached lengthLine (exitBoard go (corner w.grid o w.grid.h) w.grid.h t (field o w.grid)) := by
  obtain ⟨t,ht,hs,past⟩ := a
  let r := sweep (reset 2736 go) s.grid.h (view 2736 s.grid)
  have b : r.vals.bound 2736 := sweep_bound (view_bound (valid past)) go
  obtain ⟨g,loc,run⟩ := sweep_reached (beginAt past) (clean_view past) go (Bool.and_eq_true_iff.mp ok).2
  have eq : g = field o (place 2736 s.grid r) := loc.unique (placed_field o s.grid b)
  rw [eq] at run
  refine ⟨credit t r.moves,?_,?_,run⟩
  · rw [credit_clock,ht]; rfl
  · simp only [credit,hs]; rfl

theorem hop_board (ok : (hop z).ok = true) (o : Nat) (t : Line) :
    board o (hop z) t.tick = exitBoard true (corner z o z.h) z.h t (field o z) := by
  have eq : field o (hop z) = field o z := by
    funext p; exact congrArg unpack (hop_dist 2736 o z p)
  have v := hop_state 2736 o ok
  have pos := congrArg State.cell v
  have face := congrArg State.heading v
  simp only [decode,leave,↓reduceIte] at pos face
  unfold board
  rw [pos,face,eq]
  rfl

def Good (s : Snapshot) : Prop := s.safe = true ∧ s.grid.ok = true

theorem previous (ok : Good (next s)) : Good s :=
  ⟨(Bool.and_eq_true_iff.mp ok.1).1,hop_ok (z := (update 2737 s).grid) ok.2⟩

theorem Exact.advanced (a : Exact o s) (ok : Good (next s)) : Exact o (next s) := by
  obtain ⟨t,ht,hs,r⟩ := a.swept true ok.1
  refine ⟨t.tick,?_,hs,?_⟩
  · change t.tick.atK 2048 = (hop (update (reset 2736 true) s).grid).clock
    rw [hop_clock,Line.tick_eq,ht]
  · exact (hop_board (z := (update 2737 s).grid) ok.2 o t).symm ▸ r

theorem good_before {i : Nat} (ok : Good (many i s)) : Good s := by
  induction i generalizing s with
  | zero => exact ok
  | succ i ih => exact previous (ih (s := next s) ok)

theorem Exact.replay (a : Exact o s) (i : Nat) (ok : Good (many i s)) :
    Exact o (many i s) := by
  induction i generalizing s with
  | zero => exact a
  | succ i ih =>
    rw [many] at ok ⊢
    exact ih (a.advanced (good_before ok)) ok

theorem replay {i : Nat} (cert : many i (origin o) = s)
    (safe : (stop s).safe = true) (ok : s.grid.ok = true) :
    Exact o (stop s) := by
  have a : Exact o s := by
    subst s
    exact (exact_origin o).replay i ⟨(Bool.and_eq_true_iff.mp safe).1,ok⟩
  obtain ⟨t,ht,hs,r⟩ := a.swept false safe
  exact ⟨t,ht,hs,r⟩

end TurmiteLean.Highways.SingleRight.KernelMachine.Affine
