import TurmiteLean.Highways.SingleRight.AffineMachine
import TurmiteLean.Highways.SingleRight.GridSound

/-! The gap in a digit rules out borrowing. Each accepted packed sweep
gives a derivation using only the three exact moves of Compression.Reached. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Affine

open Compression
local notation "L" => Parity.turnLeft

def unpack (a : Nat) : Line := ⟨a % 2048,a / 2048⟩

theorem unpack_id (a : Nat) : (unpack a).atK 2048 = a := by
  simp only [unpack,Line.atK]; omega

theorem clear_iff {a : Nat} : clean a = true ↔ a % 2048 ≤ 689 := by
  change Nat.ble (a % 2048) 689 = true ↔ _
  rw [Nat.ble_eq]

theorem fits {q a : Nat} (cq : clean q = true) (le : q ≤ a)
    (ok : clean (a-q) = true) : (unpack q).fits (unpack a) := by
  rw [clear_iff] at cq ok
  unfold Line.fits unpack
  constructor <;> dsimp <;> omega

theorem sub {q a : Nat} (h : (unpack q).fits (unpack a)) :
    (unpack a).take (unpack q) = unpack (a-q) := by
  simp only [Line.fits,unpack] at h
  simp only [unpack,Line.take,Line.mk.injEq]
  omega

theorem early {q a : Nat} (cq : clean q = true) (le : q ≤ a)
    (ne : a-q ≠ 0) (ok : clean (Nat.pred (a-q)) = true) :
    (unpack q).fits (unpack a) ∧ one.fits (unpack (a-q)) := by
  rw [clear_iff] at cq ok
  simp only [Line.fits,one,unpack,Nat.pred_eq_sub_one] at *
  omega

def credit (c : Line) (i : Nat) : Line :=
  ⟨c.base+i%8192,c.slope+4*(i/8192)⟩

theorem credit_laps (c : Line) (q : Nat) :
    credit c (4*q) = c.addLaps (unpack q) := by
  simp only [credit,Line.addLaps,unpack,Line.mk.injEq]
  omega

theorem credit_tick (c : Line) (q j : Nat) (lt : j < 3) :
    credit c (4*q+j+1) = (credit c (4*q+j)).tick := by
  simp only [credit,Line.tick,Line.mk.injEq]
  have : (4*q+j+1)/8192 = (4*q+j)/8192 := by omega
  omega

theorem credit_clock (c : Line) (i : Nat) :
    (credit c i).atK 2048 = c.atK 2048 + i := by
  simp only [credit,Line.atK]; omega

abbrev Field := Cell → Line

structure Local (o : Nat) (z : Grid) (ref : Field) (h : Side) (v : Four) (f : Field) : Prop where
  a : f (corner z o h) = unpack v.a
  b : f (corner z o (L h)) = unpack v.b
  c : f (corner z o (L (L h))) = unpack v.c
  d : f (corner z o (L (L (L h)))) = unpack v.d
  rest : ∀ p, (∀ e, p ≠ corner z o e) → f p = ref p

variable {o : Nat} {z : Grid} {h : Side} {v : Four} {ref f : Field} {t : Line}

theorem Local.putFirst (a : Local o z ref h v f) (x : Nat) :
    Local o z ref h ⟨x,v.b,v.c,v.d⟩ (putLine f (corner z o h) (unpack x)) := by
  obtain ⟨ab,ac,ad,_⟩ := apart z o h
  constructor
  · simp [putLine]
  · simp [putLine,Ne.symm ab,a.b]
  · simp [putLine,Ne.symm ac,a.c]
  · simp [putLine,Ne.symm ad,a.d]
  · intro p hp; simp [putLine,hp _,a.rest _ hp]

theorem Local.rot (a : Local o z ref h v f) :
    Local o z ref (L h) ⟨v.b,v.c,v.d,v.a⟩ f :=
  ⟨a.b,a.c,a.d,by rw [cycle]; exact a.a,a.rest⟩

def At (o : Nat) (z : Grid) (ref : Field) (t : Line) (h : Side) (v : Four) : Prop :=
  ∃ f, Local o z ref h v f ∧ Reached lengthLine ⟨corner z o h,h,t,f⟩

theorem At.left (a : At o z ref t h v) (pos : one.fits (unpack v.a)) :
    At o z ref t.tick (L h) ⟨v.b,v.c,v.d,Nat.pred v.a⟩ := by
  obtain ⟨f,b,past⟩ := a
  have r := past.left (by simpa only [b.a] using pos)
  simp only [move,corner_step,b.a,show one = unpack 1 by rfl,sub (q := 1) pos] at r
  exact ⟨_,(b.putFirst (Nat.pred v.a)).rot,r⟩

theorem At.laps (a : At o z ref t h v) {q : Nat}
    (qa : (unpack q).fits (unpack v.a)) (qb : (unpack q).fits (unpack v.b))
    (qc : (unpack q).fits (unpack v.c)) (qd : (unpack q).fits (unpack v.d)) :
    At o z ref (t.addLaps (unpack q)) h ⟨v.a-q,v.b-q,v.c-q,v.d-q⟩ := by
  obtain ⟨f,b,past⟩ := a
  let p := corner z o
  have step4 : neighbour (p (L (L (L h)))) h = p h := by
    have u := corner_step z o (L (L (L h)))
    rw [cycle] at u
    exact u
  have r := past.laps (p (L h)) (p (L (L h))) (p (L (L (L h))))
    (L h) (L (L h)) (L (L (L h))) (unpack q) rfl rfl rfl (cycle h)
    (corner_step z o h) (corner_step z o (L h)) (corner_step z o (L (L h))) step4
    (apart z o h) (by simpa only [b.a] using qa) (by simpa only [p,b.b] using qb)
    (by simpa only [p,b.c] using qc) (by simpa only [p,b.d] using qd)
  simp only [square,p,b.a,b.b,b.c,b.d,sub qa,sub qb,sub qc,sub qd] at r
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := apart z o h
  refine ⟨_,?_,r⟩
  constructor
  · simp [putLine,ab,ac,ad]
  · simp [putLine,bc,bd]
  · simp [putLine,cd]
  · simp [putLine]
  · intro x hx; simp [putLine,hx _,b.rest _ hx]

def exitBoard (go : Bool) (p : Cell) (h : Side) (t : Line) (f : Field) : Board :=
  if go then ⟨neighbour p (Parity.turnRight h),Parity.turnRight h,t.tick,f⟩ else ⟨p,h,t,f⟩

theorem At.endHere (a : At o z ref t h v) (go : Bool) (zero : v.a = 0) :
    ∃ f, Local o z ref h ⟨reset 2736 go,v.b,v.c,v.d⟩ f ∧
      Reached lengthLine (exitBoard go (corner z o h) h t f) := by
  obtain ⟨f,b,past⟩ := a
  cases go
  · exact ⟨f,⟨by rw [b.a,zero]; rfl,b.b,b.c,b.d,b.rest⟩,past⟩
  · exact ⟨_,b.putFirst 2737,past.right (by dsimp; rw [b.a,zero]; rfl)⟩

private theorem small (a b : Nat) : smaller a b = min a b := by
  simp only [smaller,Bool.cond_eq_ite,Nat.ble_eq,Nat.min_def]

/-- Packed order is only a proposed winner. The four postconditions
verify simultaneous minimality and every strict comparison before it. -/
theorem sweep_reached (a : At o z ref t h v) (cv : check v = true) (go : Bool)
    (ok : check (sweep (reset 2736 go) h v).vals = true) :
    let r := sweep (reset 2736 go) h v
    ∃ f, Local o z ref h r.vals f ∧
      Reached lengthLine (exitBoard go (corner z o r.heading) r.heading (credit t r.moves) f) := by
  simp only [check,Bool.and_eq_true] at cv
  obtain ⟨⟨⟨ca,cb⟩,cc⟩,cd⟩ := cv
  simp only [sweep,small,Nat.mul_eq,Nat.sub_eq,Nat.add_eq,Bool.cond_eq_ite,Nat.beq_eq] at ok ⊢
  let q := min (min v.a v.b) (min v.c v.d)
  have qa : q ≤ v.a := by unfold q; omega
  have qb : q ≤ v.b := by unfold q; omega
  have qc : q ≤ v.c := by unfold q; omega
  have qd : q ≤ v.d := by unfold q; omega
  have cq : clean q = true := by
    have e : q = v.a ∨ q = v.b ∨ q = v.c ∨ q = v.d := by unfold q; omega
    rcases e with e | e | e | e <;> rw [e] <;> assumption
  have self : (unpack q).fits (unpack q) := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have t₀ := credit_laps t q
  have t₁ := credit_tick t q 0 (by decide)
  have t₂ := credit_tick t q 1 (by decide)
  have t₃ := credit_tick t q 2 (by decide)
  simp only [Nat.add_zero,t₀] at t₁
  rw [t₁] at t₂
  rw [t₂] at t₃
  split
  · rename_i ha
    rw [ite_eq_left ha] at ok
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨_,b⟩,c⟩,d⟩ := ok
    have k := a.laps (q := q) (by rw [show v.a = q by omega]; exact self)
      (fits cq qb b) (fits cq qc c) (fits cq qd d)
    rw [t₀]
    exact k.endHere go ha
  · rename_i ha
    rw [ite_eq_right ha] at ok
    split
    · rename_i hb
      rw [ite_eq_left hb] at ok
      simp only [check,Bool.and_eq_true] at ok
      obtain ⟨⟨⟨aa,_⟩,c⟩,d⟩ := ok
      obtain ⟨fa,pa⟩ := early cq qa ha aa
      have k := a.laps fa (by rw [show v.b = q by omega]; exact self) (fits cq qc c) (fits cq qd d)
      obtain ⟨g,hg,e⟩ := (k.left pa).endHere go hb
      have same := hg.rot.rot.rot
      rw [cycle] at same
      rw [t₁]
      exact ⟨g,same,e⟩
    · rename_i hb
      rw [ite_eq_right hb] at ok
      split
      · rename_i hc
        rw [ite_eq_left hc] at ok
        simp only [check,Bool.and_eq_true] at ok
        obtain ⟨⟨⟨aa,bb⟩,_⟩,d⟩ := ok
        obtain ⟨fa,pa⟩ := early cq qa ha aa
        obtain ⟨fb,pb⟩ := early cq qb hb bb
        have k := a.laps fa fb (by rw [show v.c = q by omega]; exact self) (fits cq qd d)
        obtain ⟨g,hg,e⟩ := ((k.left pa).left pb).endHere go hc
        have same := hg.rot.rot
        rw [cycle] at same
        rw [t₂]
        exact ⟨g,same,e⟩
      · rename_i hc
        rw [ite_eq_right hc] at ok
        simp only [check,Bool.and_eq_true] at ok
        obtain ⟨⟨⟨aa,bb⟩,cc'⟩,_⟩ := ok
        obtain ⟨fa,pa⟩ := early cq qa ha aa
        obtain ⟨fb,pb⟩ := early cq qb hb bb
        obtain ⟨fc,pc⟩ := early cq qc hc cc'
        have hd : v.d = q := by unfold q; omega
        have k := a.laps fa fb fc (by rw [hd]; exact self)
        obtain ⟨g,hg,e⟩ := (((k.left pa).left pb).left pc).endHere go (by dsimp; omega)
        have same := hg.rot
        rw [cycle] at same
        rw [t₃]
        exact ⟨g,same,e⟩

end TurmiteLean.Highways.SingleRight.KernelMachine.Affine
