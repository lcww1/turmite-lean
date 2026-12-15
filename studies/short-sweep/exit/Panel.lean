import Runway

/-! A raw byte at each site, with no carries allowed. -/
namespace TurmiteLean.Highways.Reserve

structure Panel where
  west : Int
  south : Int
  width : Nat
  height : Nat

namespace Panel
variable (c : Panel)
def Inside (z : Cell) := c.west≤z.1 ∧ z.1<c.west+c.width ∧ c.south≤z.2 ∧ z.2<c.south+c.height
instance (z : Cell) : Decidable (c.Inside z) := by unfold Inside; infer_instance

def slot (z : Cell) := (z.1-c.west).toNat+c.width*(z.2-c.south).toNat

theorem separate {z y : Cell} (hz : c.Inside z) (hy : c.Inside y) (e : c.slot z=c.slot y) :
    z=y := by
  unfold Inside at hz hy
  unfold slot at e
  have left : (z.1-c.west).toNat<c.width := by omega
  have right : (y.1-c.west).toNat<c.width := by omega
  have dx := congrArg (fun a : Nat => a%c.width) e
  have dy := congrArg (fun a : Nat => a/c.width) e
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] at dx
  have pos : 0 < c.width := by omega
  simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt left,Nat.div_eq_of_lt right] at dy
  exact Prod.ext (by omega) (by omega)

def cells : List Cell :=
  (List.range c.height).flatMap fun (j : Nat) => (List.range c.width).map fun (i : Nat) =>
    (c.west+i,c.south+j)

theorem covers {z : Cell} (h : c.Inside z) : z∈c.cells := by
  unfold cells
  apply List.mem_flatMap.mpr
  unfold Inside at h
  refine ⟨(z.2-c.south).toNat,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  exact ⟨(z.1-c.west).toNat,List.mem_range.mpr (by omega),Prod.ext (by simp;omega) (by simp;omega)⟩

def digit (code i : Nat) := (code / 256^i)%256

theorem digit_bump (code i j : Nat) (h : digit code i < 255) :
    digit (code+256^i) j=if j=i then digit code i+1 else digit code j := by
  unfold digit at *
  induction i generalizing j code with
  | zero =>
    cases j with
    | zero => simp;omega
    | succ j =>
      simp only [Nat.pow_zero,Nat.pow_succ',←Nat.div_div_eq_div_mul,Nat.succ_ne_zero,ite_false] at *
      rw [show (code+1)/256=code/256 by simp at h;omega]
  | succ i ih =>
    rw [Nat.pow_succ',←Nat.div_div_eq_div_mul] at h
    cases j with
    | zero => simp [Nat.pow_succ']
    | succ j =>
      simp only [Nat.pow_succ',←Nat.div_div_eq_div_mul,Nat.succ.injEq]
      rw [Nat.add_mul_div_left _ _ (by omega),ih _ _ h]


end Panel
structure Zone where
  frame : Panel
  mask : Nat

structure Packed where
  cell : Cell
  face : Side
  code : Nat
  found : Nat
  deriving DecidableEq

namespace Zone
variable (b : Zone)

def flag (z : Cell) : Prop :=
  b.frame.Inside z ∧ (b.mask/2^(b.frame.slot z))%2=1
instance (z : Cell) : Decidable (b.flag z) := by unfold flag;infer_instance

def Scope (y : Cell) : Prop := ∃ z k,b.flag z ∧ y=shift k z
theorem use {z : Cell} (h : b.flag z) : b.Scope z := ⟨z,0,h,(shift_zero _).symm⟩

theorem closed (y : Cell) (h : b.Scope y) : b.Scope (shift 1 y) := by
  obtain ⟨z,k,h,rfl⟩:=h
  exact ⟨z,k+1,h,next_shift k z⟩

def raw (p : Packed) (z : Cell) :=
  if b.frame.Inside z then Panel.digit p.code (b.frame.slot z) else 0

def expand (p : Packed) : Walk :=
  ⟨⟨p.cell,p.face,fun z => b.raw p z % 8⟩,fun z => decide (b.raw p z ≠ 0)⟩

def bump (p : Packed) : Packed :=
  let i:=b.frame.slot p.cell
  let c:=Panel.digit p.code i
  let d:=Parity.turn (word.turns[c%8]?.getD .left) p.face
  ⟨neighbour p.cell d,d,p.code+256^i,p.found+(if c=0 then 1 else 0)⟩

def safe (p : Packed) : Prop :=
  b.flag p.cell ∧ Panel.digit p.code (b.frame.slot p.cell)<255
instance (p : Packed) : Decidable (b.safe p) := by unfold safe;infer_instance

theorem read {p : Packed} (h : b.safe p) :
    b.raw p p.cell=Panel.digit p.code (b.frame.slot p.cell) := by
  simp [raw,h.1.1]

theorem bump_raw {p : Packed} (h : b.safe p) (z : Cell) :
    b.raw (b.bump p) z=if z=p.cell then b.raw p p.cell+1 else b.raw p z := by
  by_cases inside : b.frame.Inside z
  · have iff : b.frame.slot z=b.frame.slot p.cell ↔ z=p.cell :=
      ⟨b.frame.separate inside h.1.1,fun e=>e ▸ rfl⟩
    simp only [raw,bump,ite_eq_left inside,ite_eq_left h.1.1,Panel.digit_bump _ _ _ h.2,iff]
  · have ne : z≠p.cell := by intro e;subst z;exact inside h.1.1
    simp [raw,inside,ne]

theorem bump_ok {p : Packed} (h : b.safe p) :
    b.expand (b.bump p)=act (b.expand p) ∧
    (b.bump p).found=p.found+charge (b.expand p) := by
  have new : (fun z => b.raw (b.bump p) z % 8) =
      fun z => if z=p.cell then ((b.raw p p.cell % 8)+1)%8 else b.raw p z%8 := by
    funext z
    rw [b.bump_raw h]
    split <;> simp [Nat.mod_add_mod]
  have prior : (fun z => decide (b.raw (b.bump p) z ≠ 0)) =
      fun z => if z=p.cell then true else decide (b.raw p z ≠ 0) := by
    funext z
    rw [b.bump_raw h]
    split <;> simp
  constructor
  · simp only [expand,new,prior,act,step,State.read]
    simp only [bump,b.read h]
    rfl
  · simp [bump,charge,expand,b.read h]

def replay : Nat → Packed → Option Packed
  | 0,p => some p
  | n+1,p => if b.safe p then replay n (b.bump p) else none

structure Leg (p q : Packed) (n : Nat) : Prop where
  destination : run (b.expand p) n=b.expand q
  zone : On b.Scope (b.expand p) n
  cost : p.found+fresh (b.expand p) n=q.found

variable {b} {p q r : Packed} {n m : Nat}

theorem leg (ok : b.replay n p=some q) : b.Leg p q n := by
  induction n generalizing p with
  | zero =>
    simp [replay] at ok
    subst q
    exact ⟨rfl,fun _ e => by omega,rfl⟩
  | succ n ih =>
    rw [replay] at ok
    split at ok <;> try contradiction
    rename_i safe
    have next:=ih ok
    obtain ⟨eq,chargeEq⟩:=b.bump_ok safe
    refine ⟨by rw [run,←eq,next.destination],?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact b.use safe.1
      | succ i => rw [run,←eq];exact next.zone i (by omega)
    · rw [fresh,←eq,←Nat.add_assoc,←chargeEq,next.cost]

theorem Leg.append (a : b.Leg p q n) (c : b.Leg q r m) : b.Leg p r (n+m) := by
  constructor
  · rw [run_add,a.destination,c.destination]
  · apply a.zone.append
    rw [a.destination]
    exact c.zone
  · rw [fresh_add,a.destination,←Nat.add_assoc,a.cost,c.cost]

end Zone
end TurmiteLean.Highways.Reserve
#print axioms TurmiteLean.Highways.Reserve.Zone.leg
