import Credit
/-! Orient each accessible nonhome face with two adjacent ports
looking inward and two strictly outward. At a corner the first
pair includes a spare outward port. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant

def outer (z : P) := if Ant.norm (ends z).1 < Ant.norm (ends z).2 then (ends z).2 else (ends z).1
def inner (z : P) := if Ant.norm (ends z).1 < Ant.norm (ends z).2 then (ends z).1 else (ends z).2

theorem geometry (z : P) :
    diag (outer z) % 2 = 0 ∧ Ant.norm (outer z) = shell z ∧
    Ant.norm (inner z) + 1 = shell z ∧ outer z ≠ (0,0) := by
  have ne : Ant.norm (ends z).1 ≠ Ant.norm (ends z).2 := by
    unfold ends
    split <;> simp only [nw,Ant.norm,diag] at * <;> omega
  have ev : diag (ends z).1 % 2 = 0 ∧ diag (ends z).2 % 2 = 0 := by
    unfold ends
    split <;> simp only [nw,diag] at * <;> omega
  have gap : Ant.norm (ends z).1 ≤ Ant.norm (ends z).2 + 1 ∧ Ant.norm (ends z).2 ≤ Ant.norm (ends z).1 + 1 := by
    unfold ends;split <;> simp only [nw,Ant.norm] <;> omega
  have h : Ant.norm (outer z) = shell z ∧ Ant.norm (inner z)+1 = shell z := by
    unfold outer inner shell
    split <;> omega
  exact ⟨by unfold outer;split <;> tauto,h.1,h.2,fun e => by
    have v := h.1;rw [e,show Ant.norm (0,0) = 0 by rfl] at v;omega⟩

/-- West, east, north or south side, in Miller's reflected frame. -/
def startDir (f : P) : Dir :=
  if f.1.natAbs ≥ f.2.natAbs then if 0 ≤ f.1 then .W else .E
  else if 0 ≤ f.2 then .N else .S

def owner (z : P) : Frame :=
  ⟨outer z,startDir (outer z),(geometry z).1,(geometry z).2.2.2⟩

theorem owner_eq (z : P) : Ant.norm (owner z).f = shell z := (geometry z).2.1

theorem first_pair (z : P) : z = (owner z).a ∨ z = (owner z).b := by
  change z = port (outer z) (startDir (outer z)) ∨ z = port (outer z) (right (startDir (outer z)))
  unfold outer
  split <;> unfold ends at * <;> split_ifs at * <;>
    simp only [nw,diag,Ant.norm] at * <;> unfold startDir <;>
    split_ifs <;> simp [port,right,Prod.ext_iff] <;> omega

def Aligned (g : Frame) := g.i = startDir g.f
theorem aligned (z : P) : Aligned (owner z) := rfl

theorem outward (g : Frame) (ag : Aligned g) :
    inner g.c = g.f ∧ inner g.e = g.f := by
  have ev := g.even
  have ne := g.away
  unfold Frame.c Frame.e
  rw [show g.i = startDir g.f from ag]
  unfold startDir
  split_ifs <;> simp only [right,port] <;> constructor <;>
    unfold inner <;> split <;> unfold ends at * <;> split_ifs at * <;>
    simp [nw,diag,Ant.norm,Prod.ext_iff] at * <;> omega

theorem faithful {g l : Frame} (ag : Aligned g) (al : Aligned l) (e : g.f = l.f) : g = l := by
  have h : g.i = l.i := by rw [ag,al,e]
  cases g;cases l;congr

end TurmiteLean.Highways.PhaseOne.Returns
