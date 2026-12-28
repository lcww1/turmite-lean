import TransferAll

/-! Direct reflection on physical states. Local colour indices are unchanged.
No assumption of symmetry at later returns is used. -/
namespace TurmiteLean.Highways.Delayed

def swap : Rotor → Rotor
  | .left => .right | .right => .left

def reflect (w : Word) : Word := ⟨w.turns.map swap, by simpa using w.nonempty⟩

def flipSite (z : Cell) : Cell := (-z.1,z.2)

def flipSide : Side → Side
  | .north => .north | .south => .south | .east => .west | .west => .east

def flipState (s : State) : State :=
  ⟨flipSite s.cell, flipSide s.heading, fun z => s.symbols (flipSite z)⟩

@[simp] theorem flip_twice (z : Cell) : flipSite (flipSite z) = z := by simp [flipSite]

theorem reflect_step (w : Word) (s : State) (v : Memory.Valid w s) :
    step (reflect w) (flipState s) = flipState (step w s) := by
  have turn (r : Rotor) (d : Side) : Parity.turn (swap r) (flipSide d) =
      flipSide (Parity.turn r d) := by cases r <;> cases d <;> rfl
  have move (z : Cell) (d : Side) : neighbour (flipSite z) (flipSide d) =
      flipSite (neighbour z d) := by cases d <;> simp [flipSite, flipSide, neighbour] <;> omega
  simp only [reflect, flipState, step, State.read, flip_twice, List.length_map,
    List.getElem?_map, List.getElem?_eq_getElem (v s.cell), Option.map_some,
    Option.getD_some, turn, move]
  congr 1
  funext z
  have eq : flipSite z = s.cell ↔ z = flipSite s.cell :=
    ⟨fun e => by rw [← e, flip_twice], fun e => by rw [e, flip_twice]⟩
  simp only [eq]

theorem reflect_walk (w : Word) (s : State) (v : Memory.Valid w s) (t : Nat) :
    Memory.walk (reflect w) (flipState s) t = flipState (Memory.walk w s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Memory.walk, Memory.walk, ih]
    exact reflect_step _ _ (Memory.valid_walk v t)

theorem Code.opposite (x : Code) (b : Bool) :
    reflect (x.word b) = x.word (!b) := by
  have l : swap ∘ letter b = letter (!b) := by
    funext i
    cases b <;> simp only [Function.comp_apply, letter] <;> split <;> rfl
  simp [reflect, Code.word, List.map_map, l]

end TurmiteLean.Highways.Delayed
