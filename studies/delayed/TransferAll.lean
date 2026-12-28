import Syntax
import Results
import TurmiteLean.Highways.Recurrence

/-! The physical board has north positive. The auxiliary walk has south
positive. Reflection additionally reverses east. A horizontal translation
allows either starting parity without altering any site phase. -/
namespace TurmiteLean.Highways.Delayed
open Memory

def front (b : Bool) (a : Int) (z : Ant.P) : Cell :=
  (if b then a - z.1 else z.1 + a, -z.2)

def back (b : Bool) (a : Int) (z : Cell) : Ant.P :=
  (if b then a - z.1 else z.1 - a, -z.2)

@[simp] theorem fb (b : Bool) (a : Int) (z : Cell) : front b a (back b a z) = z := by
  cases b <;> simp [front, back, Prod.ext_iff] <;> omega

@[simp] theorem bf (b : Bool) (a : Int) (z : Ant.P) : back b a (front b a z) = z := by
  cases b <;> simp [front, back, Prod.ext_iff] <;> omega

def side (b : Bool) : Ant.Dir → Side
  | .N => .north | .S => .south
  | .E => if b then .west else .east
  | .W => if b then .east else .west

def compass (b : Bool) : Side → Ant.Dir
  | .north => .N | .south => .S
  | .east => if b then .W else .E
  | .west => if b then .E else .W

def encode (b : Bool) (a : Int) (s : State) : Ant.World :=
  ⟨back b a s.cell, compass b s.heading, fun p => s.symbols (front b a p)⟩

theorem moves (b : Bool) (a : Int) (p : Ant.P) (d : Ant.Dir) :
    neighbour (front b a p) (side b d) = front b a (Ant.go p d) := by
  cases b <;> cases d <;> simp [front, side, neighbour, Ant.go] <;> omega

namespace Code
variable (x : Code) (b : Bool) (a : Int)

def decode (r : Ant.World) : State :=
  ⟨front b a r.p, side b r.d, fun c => r.v (back b a c) % x.data.length⟩

theorem initial (s : State) (v : Valid (x.word b) s) :
    x.decode b a (encode b a s) = s := by
  have h : ∀ z, s.symbols z < x.data.length := by simpa [Valid, word] using v
  have inv (d : Side) : side b (compass b d) = d := by cases b <;> cases d <;> rfl
  simp [decode, encode, inv, fun z => Nat.mod_eq_of_lt (h z)]

theorem turn (r : Ant.World) :
    Parity.turn (Memory.letter (x.word b) (r.v r.p % x.data.length)) (side b r.d) =
      side b (@Ant.out x.clock r) := by
  have hi := Nat.mod_lt (r.v r.p) x.positive
  have e : Memory.letter (x.word b) (r.v r.p % x.data.length) =
      Delayed.letter b (x.tag (r.v r.p)) := by
    simp [Memory.letter, word, tag, atOrZero, hi]
  rw [e]
  change Parity.turn (if x.tag (r.v r.p) < 3 then primary b else primary (!b)) _ =
    side b (if x.tag (r.v r.p) < 3 then Ant.right r.d else Ant.left r.d)
  split <;> cases b <;> cases r.d <;> rfl

theorem one_step (r : Ant.World) :
    step (x.word b) (x.decode b a r) = x.decode b a (@Ant.step x.clock r) := by
  have h := x.turn b r
  unfold Memory.letter at h
  simp only [step, State.read, decode, bf, Ant.step, h, moves]
  congr 1
  funext c
  by_cases e : c = front b a r.p
  · subst c
    simp [word, Nat.mod_add_mod]
  · have ne : back b a c ≠ r.p := fun he => e (by rw [← he, fb])
    simp [ne, e]

theorem both : Mixed (x.word b) := by
  have h := List.mem_map_of_mem (f := Delayed.letter b) x.zero
  have k := List.mem_map_of_mem (f := Delayed.letter b) x.three
  cases b
  · exact ⟨k,h⟩
  · exact ⟨h,k⟩

end Code

theorem recurrent_exclusion {w : Word} {s : State}
    (h : ∃ c, ∀ N, ∃ t ≥ N, pos w s t = c) : ¬ Highway w s := by
  obtain ⟨c, recurs⟩ := h
  rintro ⟨N,p,v,hp,hv,tail⟩
  apply recurrent_excludes_translated_tail (pos w s) c recurs
  refine ⟨N,p,hp,v,hv,?_⟩
  intro k j hj
  induction k with
  | zero => simp [PrefixCertificate.shift]
  | succ k ih =>
    rw [show N + p*(k+1) + j = N + p*k + j + p by rw [Nat.mul_succ]; omega,
        tail _ (by omega), ih]
    simp [Memory.shift, PrefixCertificate.shift, Int.add_mul, Int.add_assoc]

end TurmiteLean.Highways.Delayed
