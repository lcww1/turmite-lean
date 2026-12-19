import Gate

/-! A last entrance with a potential. We do not impose the conservation
law on erased cells of a trimmed state. We only ask for a common extension
on those sites that the walk actually reads. -/
namespace TurmiteLean.Highways.Radius
open Memory Short

def place (e : State) (z : Cell) : Cell :=
  match e.heading with
  | .east => (e.cell.1+z.1,e.cell.2+z.2)
  | .north => (e.cell.1-z.2,e.cell.2+z.1)
  | .west => (e.cell.1-z.1,e.cell.2-z.2)
  | .south => (e.cell.1+z.2,e.cell.2-z.1)

private def anchor (e : State) (z : Cell) : Cell :=
  let u := place e z
  match e.heading with
  | .east => u
  | .north => (u.1-1,u.2)
  | .west => (u.1-1,u.2-1)
  | .south => (u.1,u.2-1)

private theorem place_frame (e : State) (z : Cell) : place e (frame e z)=z := by
  unfold place frame
  cases e.heading <;> simp [axis,Parity.turnLeft,Prod.ext_iff] <;> omega

private theorem anchor_sum (e : State) (b : Cell → Nat) (z : Cell) :
    square b (anchor e z) = square (fun u => b (place e u)) z := by
  unfold square anchor place
  cases e.heading <;> simp only <;> grind

private theorem at_front (e : State) (z : Cell) (h : 0 ≤ z.1) :
    anchor e z ≠ rightFace e.cell e.heading ∧
    (∀ p, (p=anchor e z ∨ p=((anchor e z).1+1,(anchor e z).2) ∨
      p=((anchor e z).1,(anchor e z).2+1) ∨ p=((anchor e z).1+1,(anchor e z).2+1)) →
      axis e.heading e.cell ≤ axis e.heading p) := by
  unfold anchor place
  cases e.heading <;> simp [axis,rightFace,Prod.ext_iff] <;> grind

private theorem at_phase (e : State) (z : Cell) (h : (z.1+z.2)%2=0) :
    height (anchor e z)%2=height (rightFace e.cell e.heading)%2 := by
  unfold anchor place
  cases e.heading <;> simp [height,rightFace] <;> omega

variable {s : State} {r : Nat}

theorem entrance_balanced (v : Valid LRL s) (t : Nat)
    (clear : ∀ p, axis (dir LRL s t) (pos LRL s t) ≤ axis (dir LRL s t) p →
      p≠s.cell ∧ s.symbols p=0) :
    Balanced (fun z => marked (ink LRL s t (place (walk LRL s t) z))) := by
  intro x y hx h
  let e := walk LRL s t
  let f := anchor e (x,y)
  obtain ⟨ne,a⟩ := at_front e (x,y) hx
  have c := right_charge v t f (at_phase e (x,y) h)
  have z₀ := clear f (a _ (.inl rfl))
  have z₁ := clear (f.1+1,f.2) (a _ (.inr (.inl rfl)))
  have z₂ := clear (f.1,f.2+1) (a _ (.inr (.inr (.inl rfl))))
  have z₃ := clear (f.1+1,f.2+1) (a _ (.inr (.inr (.inr rfl))))
  have nf : f≠rightFace s.cell s.heading := by
    intro he
    have u := z₀.1
    have b₁ : (f.1+1,f.2)≠s.cell := z₁.1
    have b₂ : (f.1,f.2+1)≠s.cell := z₂.1
    have b₃ : (f.1+1,f.2+1)≠s.cell := z₃.1
    generalize s.heading = d at he
    cases d <;> simp [rightFace,Prod.ext_iff] at he u b₁ b₂ b₃ <;> omega
  have zero : charge s f=0 := by
    simp only [charge,square]
    rw [ite_eq_right nf,z₀.2,z₁.2,z₂.2,z₃.2]
    rfl
  rw [zero] at c
  unfold charge at c
  rw [ite_eq_right ne,Nat.add_zero,anchor_sum] at c
  exact c


/-- Only the initial colours of sites queried in this half-plane are
constrained. In particular, a first read of zero is still an equation. -/
def Compatible (u : State) : Prop :=
  ∃ P : Nat → Int → Nat, ∀ i,
    let z := pos LRL u i
    let p := frame u z
    edgeValue P p.1.toNat p.2 = marked (u.symbols z)

private theorem compatible_trim (t : Nat)
    (a : Ahead LRL (trim LRL s t))
    (even : Balanced (fun z => marked (ink LRL s t (place (walk LRL s t) z)))) :
    Compatible (trim LRL s t) := by
  let e := walk LRL s t
  let u := trim LRL s t
  refine ⟨potential (fun z => marked (ink LRL s t (place e z))),fun i => ?_⟩
  let z := pos LRL u i
  let p := frame e z
  have nn : 0 ≤ p.1 := Int.sub_nonneg.mpr (a i)
  have h := edge_potential even p.1.toNat p.2
  have eq : ((p.1.toNat : Int),p.2)=p := Prod.ext (Int.toNat_of_nonneg nn) rfl
  rw [eq,place_frame] at h
  have keep : u.symbols z=ink LRL s t z := by
    have v : ∃ j, t≤j ∧ pos LRL s j=z :=
      ⟨t+i, by omega, (trim_exact LRL s t i).1.symm⟩
    change (trim LRL s t).symbols z=_
    simp only [trim,ite_eq_left v]
  change edgeValue _ p.1.toNat p.2=marked (u.symbols z)
  rw [keep]
  exact h.trans (Nat.mod_eq_of_lt (by unfold marked;split <;> decide))

def CutBarrier (r : Nat) : Prop :=
  ∀ u, Valid LRL u → Ready r u → Ahead LRL u → Compatible u → ¬Quiet LRL u r 0

/-- Requiring a single common potential on the queried part of an entry
does not weaken the finite-seed barrier, at any radius. -/
theorem cut_iff (r : Nat) : CutBarrier r ↔ Barrier LRL r := by
  refine ⟨?_,fun b u v rd a _ => b u v rd a⟩
  intro cut u v rd _ q
  have mix : Mixed LRL := by unfold Mixed LRL; decide
  obtain ⟨N,p,w,hp,nz,tr⟩ := Highway.of_memory mix v (q.memory mix v)
  have positive : ∃ d, 0<axis d w := by
    by_cases h : 0<w.1
    · exact ⟨.east,h⟩
    by_cases k : w.1<0
    · exact ⟨.west,by simp only [axis];omega⟩
    by_cases t : 0<w.2
    · exact ⟨.north,t⟩
    have ne : w.2≠0 := fun e => nz (Prod.ext (by omega) e)
    exact ⟨.south,by simp only [axis];omega⟩
  obtain ⟨d,up⟩ := positive
  obtain ⟨T,large⟩ := growing tr hp d up N (Nat.le_refl _) (p+N+r+1)
  obtain ⟨a,low,head,fwd⟩ := last_entry tr hp d up T
  rw [← head] at fwd
  obtain ⟨entry,future⟩ := trim_entrance q (Nat.zero_le a) fwd
  apply cut _ (trim_valid v _) entry future _ (trim_quiet q (by omega))
  apply compatible_trim _ future
  apply entrance_balanced v
  intro z front
  rw [head] at front
  have far := large (a+1) (by omega)
  have init : gap u.cell (pos LRL u N) ≤ N :=
    Nat.le_trans (moves LRL u (Nat.zero_le N)) (by omega)
  have dist : r < gap u.cell z := by
    unfold gap at init ⊢
    cases d <;> simp only [axis] at far front <;> omega
  constructor
  · intro h
    simp [h,gap] at dist
  · exact Classical.byContradiction (fun ne => Nat.not_lt_of_le (rd z ne).2.1 dist)

theorem cut_trips (b : CutBarrier r) (v : Valid LRL s) (p : Painted s)
    (M : Nat) (avoid : List Cell) : Trip LRL s (r+1) M avoid :=
  ((cut_iff _).mp b).trips (by unfold Mixed LRL;decide) v p M avoid

end TurmiteLean.Highways.Radius
