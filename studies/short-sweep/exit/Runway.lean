import Physical

/-!
# A forward-closed read zone

The projected state is exactly the physical WordWalker. A separate Boolean
records whether a departure has already occurred. No current spin or colour
is inferred from that Boolean.
-/
namespace TurmiteLean.Highways.Reserve

def word : Word := ⟨[.left,.right,.right,.left,.right,.left,.left,.right],by decide⟩

def shift (k : Nat) (z : Cell) : Cell := (z.1+8*(k:Int),z.2-8*(k:Int))
def move (k : Nat) (v : Reading) : Reading := ⟨shift k v.cell,v.heading,v.symbol⟩

@[simp] theorem shift_zero (z : Cell) : shift 0 z=z := by simp [shift]
@[simp] theorem move_zero (v : Reading) : move 0 v=v := by simp [move]
theorem shift_next (k : Nat) (z : Cell) : shift k (shift 1 z)=shift (k+1) z := by
  simp [shift] <;> omega
theorem next_shift (k : Nat) (z : Cell) : shift 1 (shift k z)=shift (k+1) z := by
  simp [shift] <;> omega
theorem move_next (k : Nat) (v : Reading) : move 1 (move k v)=move (k+1) v := by
  simp [move,next_shift]
theorem shift_neighbour (k : Nat) (z : Cell) (d : Side) :
    neighbour (shift k z) d=shift k (neighbour z d) := by
  cases d <;> simp [neighbour,shift] <;> omega
theorem shift_inj (k : Nat) (z y : Cell) : shift k z=shift k y ↔ z=y := by
  simp [shift,Prod.ext_iff]

def execute (s : State) : Nat → State
  | 0 => s
  | n+1 => step word (execute s n)

theorem orbit_execute (t i : Nat) :
    orbit word (t+i)=execute (orbit word t) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [←Nat.add_assoc,orbit,ih,execute]

structure Walk where
  head : State
  prior : Cell → Bool

def launch : Walk := ⟨blank,fun _ => false⟩
def act (s : Walk) : Walk :=
  ⟨step word s.head,fun x => if x=s.head.cell then true else s.prior x⟩

def run (s : Walk) : Nat → Walk
  | 0 => s
  | n+1 => run (act s) n

theorem run_add (s : Walk) (n m : Nat) : run s (n+m) = run (run s n) m := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add,run,run,ih]

theorem run_next (s : Walk) (n : Nat) : run s (n+1) = act (run s n) := by
  rw [run_add]
  rfl

theorem project (s : Walk) (n : Nat) : (run s n).head=execute s.head n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_next,execute,←ih];rfl

theorem blank_project (n : Nat) : (run launch n).head=orbit word n := by
  have eq:=orbit_execute 0 n
  rw [Nat.zero_add] at eq
  exact (project launch n).trans eq.symm

def charge (s : Walk) := if s.prior s.head.cell then 0 else 1
def fresh (s : Walk) : Nat → Nat
  | 0 => 0
  | n+1 => charge s + fresh (act s) n

theorem fresh_add (s : Walk) (n m : Nat) : fresh s (n+m)=fresh s n+fresh (run s n) m := by
  induction n generalizing s with
  | zero => simp [fresh,run]
  | succ n ih => rw [Nat.succ_add,fresh,ih,fresh,run,Nat.add_assoc]

theorem fresh_next (s : Walk) (n : Nat) : fresh s (n+1)=fresh s n+charge (run s n) := by
  rw [fresh_add]
  simp [fresh]

def On (P : Cell → Prop) (s : Walk) (n : Nat) :=
  ∀ i,i<n → P (run s i).head.cell

variable {P : Cell → Prop} {s t u : Walk} {j n m : Nat}

theorem On.tail (h : On P s (n+1)) : On P (act s) n :=
  fun i hi => h (i+1) (by omega)

theorem On.append (h : On P s n) (g : On P (run s n) m) : On P s (n+m) := by
  intro i hi
  by_cases e : i<n
  · exact h _ e
  · have := g (i-n) (by omega)
    rwa [←run_add,Nat.add_sub_of_le (by omega)] at this

structure Aligned (P : Cell → Prop) (s t : Walk) (j : Nat) : Prop where
  loc : t.head.cell=shift j s.head.cell
  dir : t.head.heading=s.head.heading
  hue : ∀ z,P z → t.head.symbols (shift j z)=s.head.symbols z
  seen : ∀ z,P z → t.prior (shift j z)=s.prior z

namespace Aligned

theorem reading (h : Aligned P s t j) (use : P s.head.cell) :
    t.head.observe=move j s.head.observe := by
  simp only [State.observe,move,State.read,h.loc,h.dir,h.hue _ use]

theorem cost (h : Aligned P s t j) (use : P s.head.cell) :
    charge t=charge s := by
  simp only [charge,h.loc,h.seen _ use]

theorem next (h : Aligned P s t j) (use : P s.head.cell) :
    Aligned P (act s) (act t) j := by
  have same : t.head.read=s.head.read := by
    unfold State.read
    rw [h.loc,h.hue _ use]
  constructor
  · simp only [act,step,h.loc,same,h.dir,shift_neighbour]
  · simp only [act,step,same,h.dir]
  · intro z hz
    simp only [act,step,h.loc,same,shift_inj,h.hue _ hz]
  · intro z hz
    simp only [act,h.loc,shift_inj,h.seen _ hz]

theorem replay (h : Aligned P s t j) (inside : On P s n) :
    Aligned P (run s n) (run t n) j ∧ fresh t n=fresh s n := by
  induction n generalizing s t with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    have start : P s.head.cell:=inside 0 (by omega)
    have stepOK:=ih (h.next start) inside.tail
    exact ⟨stepOK.1,by rw [fresh,fresh,h.cost start,stepOK.2]⟩

theorem chain (closed : ∀z,P z → P (shift 1 z))
    (h : Aligned P s t 1) (g : Aligned P t u j) : Aligned P s u (j+1) := by
  constructor
  · rw [g.loc,h.loc,shift_next]
  · rw [g.dir,h.dir]
  · intro z hz
    rw [←shift_next,g.hue _ (closed _ hz),h.hue _ hz]
  · intro z hz
    rw [←shift_next,g.seen _ (closed _ hz),h.seen _ hz]

end Aligned

structure Lap (P : Cell → Prop) (ref : Walk) : Prop where
  closed : ∀ z,P z → P (shift 1 z)
  safe : On P ref 1580
  aligned : Aligned P ref (run ref 1580) 1
  half : (run ref 790).head.cell.1≠ref.head.cell.1+4
  gain : fresh ref 1580=196

namespace Lap
variable {ref : Walk} (a : Lap P ref)
include a

theorem cycle (h : Aligned P ref s j) : Aligned P ref (run s 1580) (j+1) :=
  a.aligned.chain a.closed (h.replay a.safe).1

theorem ready (h : Aligned P ref s 0) (k : Nat) :
    Aligned P ref (run s (1580*k)) k := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih => rw [Nat.mul_succ,run_add];exact a.cycle ih

theorem phase (h : Aligned P ref s 0) (k i : Nat) (hi : i<1580) :
    (run s (1580*k+i)).head.observe=move k (run ref i).head.observe ∧
    charge (run s (1580*k+i))=charge (run ref i) := by
  have align:=((a.ready h k).replay (n:=i) (fun t ht => a.safe t (by omega))).1
  rw [run_add]
  exact ⟨align.reading (a.safe i hi),align.cost (a.safe i hi)⟩

theorem later (h : Aligned P ref s 0) (t : Nat) :
    (run s (t+1580)).head.observe=move 1 (run s t).head.observe ∧
    charge (run s (t+1580))=charge (run s t) := by
  let k:=t/1580
  let i:=t%1580
  have hi : i<1580:=Nat.mod_lt t (by decide)
  have A:=a.phase h k i hi
  have B:=a.phase h (k+1) i hi
  have eq : 1580*k+i=t := by unfold k i;omega
  have eq2 : 1580*(k+1)+i=t+1580 := by omega
  rw [eq] at A
  rw [eq2] at B
  rw [A.1,A.2,B.1,B.2,move_next]
  exact ⟨rfl,rfl⟩

theorem midpoint (h : Aligned P ref s 0) :
    (run s 790).head.cell.1≠s.head.cell.1+4 := by
  have e:=(h.replay (n:=790) (fun t ht => a.safe t (by omega))).1.loc
  rw [shift_zero] at e
  rw [e,h.loc,shift_zero]
  exact a.half

theorem area (h : Aligned P ref s 0) (t : Nat) :
    fresh s (t+1580)=fresh s t+196 := by
  induction t with
  | zero =>
    rw [Nat.zero_add,show fresh s 0=0 from rfl,Nat.zero_add]
    exact (h.replay a.safe).2.trans a.gain
  | succ t ih =>
    rw [Nat.succ_add,fresh_next,ih,fresh_next s t,(a.later h t).2]
    omega

end Lap
end TurmiteLean.Highways.Reserve
#print axioms TurmiteLean.Highways.Reserve.Lap.later
#print axioms TurmiteLean.Highways.Reserve.Lap.area
