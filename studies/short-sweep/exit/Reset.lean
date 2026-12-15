import Panel
import Rigidity

/-!
# Reducing the infinite ray test to a finite rectangle

Once a ray has passed the eastern or southern edge it cannot return.
Both packed reference states are empty there.
-/
namespace TurmiteLean.Highways.Reserve
namespace Zone
variable (b : Zone)

def Past (z : Cell) : Prop := b.frame.west+b.frame.width≤z.1 ∨ z.2<b.frame.south
instance (z : Cell) : Decidable (b.Past z) := by unfold Past;infer_instance

theorem beyond {z : Cell} (h : b.Past z) : b.Past (shift 1 z) := by
  simp only [Past,shift] at *
  omega

theorem absent (p : Packed) {z : Cell} (h : b.Past z) : b.raw p z=0 := by
  have off : ¬ b.frame.Inside z := by
    unfold Panel.Inside
    unfold Past at h
    omega
  simp [raw,off]

def test (p q : Packed) (z : Cell) : Bool :=
  if b.flag z then
    decide (b.flag (shift 1 z) ∨ b.Past (shift 1 z)) &&
    decide (b.raw p z % 8=b.raw q (shift 1 z) % 8) &&
    decide (b.raw p z=0 ↔ b.raw q (shift 1 z)=0)
  else true

def checked (p q : Packed) := b.frame.cells.all (b.test p q)

variable {b} {p q : Packed}

theorem test_ok (ok : b.checked p q=true) {z : Cell} (active : b.flag z) :
    (b.flag (shift 1 z) ∨ b.Past (shift 1 z)) ∧
    b.raw p z % 8=b.raw q (shift 1 z) % 8 ∧
    (b.raw p z=0 ↔ b.raw q (shift 1 z)=0) := by
  have localStep:=List.all_eq_true.mp ok z (b.frame.covers active.1)
  simpa only [test,active,ite_true,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using localStep

theorem reach (ok : b.checked p q=true) {z : Cell} (h : b.Scope z) :
    b.flag z ∨ b.Past z := by
  obtain ⟨x,k,here,rfl⟩:=h
  induction k with
  | zero => simp [here]
  | succ k ih =>
    rw [←next_shift]
    exact ih.elim (fun hz => (test_ok ok hz).1) (fun hz => Or.inr (b.beyond hz))

theorem agrees (ok : b.checked p q=true) (z : Cell) (hz : b.Scope z) :
    b.raw p z % 8=b.raw q (shift 1 z) % 8 ∧
    (b.raw p z=0 ↔ b.raw q (shift 1 z)=0) := by
  rcases reach ok hz with active|past
  · exact (test_ok ok active).2
  · rw [b.absent _ past,b.absent _ (b.beyond past)]
    exact ⟨rfl,Iff.rfl⟩

theorem reset (ok : b.checked p q=true) (loc : q.cell=shift 1 p.cell) (dir : q.face=p.face) :
    Aligned b.Scope (b.expand p) (b.expand q) 1 := by
  refine ⟨loc,dir,?_,?_⟩
  · intro z hz
    exact (agrees ok z hz).1.symm
  · intro z hz
    have e:=(agrees ok z hz).2
    simp only [expand,Ne,e]

theorem lap {r : Packed} (left : b.Leg p r 790) (right : b.Leg r q 790)
    (ok : b.checked p q=true)
    (loc : q.cell=shift 1 p.cell) (dir : q.face=p.face)
    (half : r.cell.1≠p.cell.1+4) (gain : q.found=p.found+196) :
    Lap b.Scope (b.expand p) := by
  have full : b.Leg p q 1580:=left.append right
  refine ⟨b.closed,full.zone,?_,?_,?_⟩
  · rw [full.destination]
    exact reset ok loc dir
  · rw [left.destination]
    exact half
  · exact Nat.add_left_cancel (full.cost.trans gain)

end Zone

def Agree (P : Cell → Prop) (ref : Walk) (s : State) : Prop :=
  s.cell=ref.head.cell ∧ s.heading=ref.head.heading ∧
  ∀ z,P z → s.symbols z=ref.head.symbols z

variable {P : Cell → Prop} {ref : Walk}

theorem based {s : State} (h : Agree P ref s) :
    Aligned P ref ⟨s,ref.prior⟩ 0 := by
  constructor
  · simpa using h.1
  · exact h.2.1
  · intro z hz
    simpa using h.2.2 z hz
  · simp

theorem Lap.continuation (a : Lap P ref) {s : State} (h : Agree P ref s) :
    Highway (fun i => (execute s i).observe) :=
  a.highway (s:=⟨s,ref.prior⟩) (based h)

theorem Lap.conditional (a : Lap P ref) {T : Nat} (hit : Agree P ref (orbit word T)) :
    Highway (fun i => (orbit word (T+i)).observe) := by
  have h:=a.continuation hit
  simp only [orbit_execute]
  exact h

end TurmiteLean.Highways.Reserve
#print axioms TurmiteLean.Highways.Reserve.Zone.lap
#print axioms TurmiteLean.Highways.Reserve.Lap.conditional
