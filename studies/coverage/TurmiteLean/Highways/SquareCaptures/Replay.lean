import Std.Data.TreeMap.Lemmas
import TurmiteLean.Highways.SquareCircuit.PathClass

/-! A sparse executable copy of the unwrapped reference walker. Comparing its
two finite supports suffices to establish agreement off a list of old cells. -/
namespace TurmiteLean.Highways.SquareCaptures
open PrefixCertificate SquareCircuit
attribute [local instance] lexOrd

structure Snapshot where
  cell : Cell
  heading : Side
  board : Std.TreeMap Cell Nat
  peak : Nat

def Snapshot.count (s : Snapshot) (z : Cell) := (s.board[z]?).getD 0

def advance (p : Word) (s : Snapshot) : Snapshot :=
  let old := s.count s.cell
  let h := Parity.turn (p.turns[old]?.getD .left) s.heading
  ⟨neighbour s.cell h,h,s.board.insert s.cell (old+1),max s.peak (old+1)⟩

def replay (p : Word) : Nat → Snapshot
  | 0 => ⟨(0,0),.north,∅,0⟩
  | t+1 => advance p (replay p t)

theorem replay_sound (p : Word) (t : Nat) :
    (replay p t).cell=(sample p t).cell ∧ (replay p t).heading=(sample p t).heading ∧
    (replay p t).peak=(sample p t).peak ∧ ∀ z, (replay p t).count z=(sample p t).count z := by
  induction t with
  | zero => simp [replay,sample,Snapshot.count,Model.count]
  | succ t ih =>
    obtain ⟨pos,dir,peak,bd⟩ := ih
    simp only [replay,sample,advance,Model.next,Model.read,bd,pos,dir,peak,true_and]
    intro z
    by_cases h : (sample p t).cell=z
    · subst z; simp [Snapshot.count,Model.count]
    · simp [Snapshot.count,Std.TreeMap.getElem?_insert,h,Model.count] at *
      exact bd z.1 z.2

def agreeOff (a b : Snapshot) (ignored : List Cell) : Bool :=
  (a.board.toList++b.board.toList).all (fun (z,_) => decide (z∈ignored) || a.count z==b.count z)

theorem agreeOff_sound {a b : Snapshot} {ignored : List Cell} (h : agreeOff a b ignored=true)
    {z : Cell} (hz : z∉ignored) : a.count z=b.count z := by
  simp only [agreeOff,List.all_eq_true] at h
  have atKey (v : Nat) (mem : (z,v)∈a.board.toList++b.board.toList) := h _ mem
  cases ha : a.board[z]? with
  | some v =>
    simpa [hz] using atKey v (List.mem_append_left _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ha))
  | none =>
    cases hb : b.board[z]? with
    | some v =>
      simpa [hz] using atKey v (List.mem_append_right _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hb))
    | none => simp [Snapshot.count,ha,hb]

end TurmiteLean.Highways.SquareCaptures
