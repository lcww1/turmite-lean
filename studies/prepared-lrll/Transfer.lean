import Start05
import Symmetry
import TurmiteLean.Highways.Recurrence

/-!
Henrique Balieiro's Start05, transferred to the literal physical walker.
First encode an RLRR walker without changing axes. Then use the physical
reflection theorem to identify the prepared LRLL orbit at the same times.
-/
namespace TurmiteLean.Highways.PreparedLRLL

def lrll : Word := ⟨[.left,.right,.left,.left], by decide⟩
def rlrr : Word := ⟨[.right,.left,.right,.right], by decide⟩

def painted (x : Int) (n : Nat) : State :=
  ⟨(0,0), .north, fun z => if z = (x,0) then n else 0⟩

def seed := painted (-1) 3
abbrev path := Memory.walk lrll seed
abbrev source (t : Nat) := FourColourAnt.run .RLRR t (FourColourAnt.start .c3 1 0)

theorem literal :
    lrll.turns[0]? = some .left ∧ lrll.turns[1]? = some .right ∧
    lrll.turns[2]? = some .left ∧ lrll.turns[3]? = some .left ∧
    lrll.turns.length = 4 ∧ seed.cell = (0,0) ∧ seed.heading = .north ∧
    (∀ z, seed.symbols z = if z = (-1,0) then 3 else 0) ∧
    neighbour (0,0) .east = (1,0) ∧ neighbour (0,0) .north = (0,1) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,rfl,rfl⟩

theorem valid (x : Int) : Memory.Valid lrll (painted x 3) := by
  intro z
  change (if z = (x,0) then 3 else 0) < 4
  split <;> decide

theorem finite_seed : Memory.Painted seed :=
  ⟨[(-1,0)], by intro z hz; simp [seed, painted, show z ≠ (-1,0) by simpa using hz]⟩

theorem physical_mirror (t : Nat) :
    Memory.walk rlrr (painted 1 3) t = flipState (path t) := by
  have hs : flipState seed = painted 1 3 := by
    simp only [flipState, seed, painted, flipSite, flipSide, Int.neg_zero]
    congr 1
    funext z
    simp only [Prod.ext_iff]
    split <;> split <;> first | rfl | omega
  rw [← hs]
  exact reflect_walk lrll seed (valid (-1)) t

def pose (z : Cell) : Side → FourColourAnt.Pose
  | .north => ⟨z.1,z.2,0,1⟩
  | .east  => ⟨z.1,z.2,1,0⟩
  | .south => ⟨z.1,z.2,0,-1⟩
  | .west  => ⟨z.1,z.2,-1,0⟩

def encode (a : State) : FourColourAnt.State :=
  ⟨fun x y => FourColourAnt.Color.fromNat (a.symbols (x,y)), pose a.cell a.heading⟩

theorem encode_read (a : State) :
    FourColourAnt.sees (encode a) = FourColourAnt.Color.fromNat a.read := by
  cases a with
  | mk z d g => cases d <;> rfl

private theorem motion (z : Cell) (d : Side) (n : Nat) (hn : n < 4) :
    let e := Parity.turn (Memory.letter rlrr n) d
    pose (neighbour z e) e = FourColourAnt.mv (pose z d)
      (FourColourAnt.ruleTurn .RLRR (FourColourAnt.Color.fromNat n)) := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> cases d <;>
    simp [Memory.letter, rlrr, Parity.turn, Parity.turnLeft, Parity.turnRight,
      neighbour, pose, FourColourAnt.mv, FourColourAnt.ruleTurn, FourColourAnt.Color.fromNat] <;> omega

theorem encode_step (a : State) (h : Memory.Valid rlrr a) :
    encode (step rlrr a) = FourColourAnt.step .RLRR (encode a) := by
  have hr : a.read < 4 := h a.cell
  have move := motion a.cell a.heading a.read hr
  have hx : (encode a).pose.x = a.cell.1 := by
    simp only [encode]; cases a.heading <;> rfl
  have hy : (encode a).pose.y = a.cell.2 := by
    simp only [encode]; cases a.heading <;> rfl
  have write : FourColourAnt.Color.fromNat ((a.read+1)%rlrr.turns.length) =
      (FourColourAnt.Color.fromNat a.read).next := by
    have cases4 : a.read = 0 ∨ a.read = 1 ∨ a.read = 2 ∨ a.read = 3 := by omega
    rcases cases4 with h|h|h|h <;> rw [h] <;> rfl
  rw [FourColourAnt.step, encode_read]
  simp only [encode] at hx hy ⊢
  congr 1
  funext x y
  simp only [FourColourAnt.incCell, hx, hy, step, Prod.ext_iff]
  split
  · next he =>
      rw [write]
      have eq : (x,y) = a.cell := Prod.ext he.1 he.2
      rw [eq]; rfl
  · rfl

theorem encode_orbit (t : Nat) :
    encode (Memory.walk rlrr (painted 1 3) t) = source t := by
  induction t with
  | zero =>
    change encode (painted 1 3) = FourColourAnt.start .c3 1 0
    unfold encode FourColourAnt.start
    congr 1
    funext x y
    simp only [painted, Prod.mk.injEq]
    split <;> rfl
  | succ t ih =>
    have hv : Memory.Valid rlrr (painted 1 3) := valid 1
    rw [Memory.walk, encode_step _ (Memory.valid_walk hv t), ih]
    unfold source
    rw [FourColourAnt.run_add]
    rfl

theorem all_times (t : Nat) : encode (flipState (path t)) = source t := by
  rw [← physical_mirror, encode_orbit]

theorem board (t : Nat) (x y : Int) :
    (path t).symbols (x,y) = ((source t).grid (-x) y).toNat := by
  rw [← all_times]
  simp only [encode, flipState, flipSite, Int.neg_neg]
  have hn : (path t).symbols (x,y) < 4 := Memory.valid_walk (valid (-1)) t (x,y)
  generalize (path t).symbols (x,y) = n at *
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem position (t : Nat) : (path t).cell = (-(source t).pose.x,(source t).pose.y) := by
  rw [← all_times]
  simp only [encode, flipState, flipSite]
  cases (path t).heading <;> simp [flipSide, pose]

def physicalTurn (t : Nat) := Memory.letter lrll (path t).read

theorem read_turn (t : Nat) :
    (path t).read = (FourColourAnt.sees (source t)).toNat ∧
    physicalTurn t = if FourColourAnt.turn .RLRR (FourColourAnt.start .c3 1 0) t
      then Rotor.right else Rotor.left := by
  have h : (path t).read = (FourColourAnt.sees (source t)).toNat := by
    simp [State.read, position, board, FourColourAnt.sees]
  refine ⟨h, ?_⟩
  unfold physicalTurn
  rw [h]
  change _ = if FourColourAnt.ruleTurn .RLRR (FourColourAnt.sees (source t)) then _ else _
  cases FourColourAnt.sees (source t) <;> rfl

end TurmiteLean.Highways.PreparedLRLL
