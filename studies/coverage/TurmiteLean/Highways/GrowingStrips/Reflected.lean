import TurmiteLean.Highways.GrowingStrips.Family

/-! The atlas chooses the first turn to be left. Complementing all turns
reflects the literal blank orbit in the north-south axis, preserving time. -/
namespace TurmiteLean.Highways.GrowingStrips
open PrefixCertificate

def complementTurn : Rotor → Rotor
  | .left => .right | .right => .left

def complementWord (w : Word) : Word := ⟨w.turns.map complementTurn,by simp [w.nonempty]⟩

def flipX (c : Cell) : Cell := (-c.1,c.2)

def flipHeading : Side → Side
  | .west => .east | .east => .west | h => h

def flipState (s : State) : State :=
  ⟨flipX s.cell,flipHeading s.heading,fun c => s.symbols (flipX c)⟩

private theorem flip_twice (c : Cell) : flipX (flipX c)=c := by simp [flipX]
private theorem turn_flip (r : Rotor) (d : Side) :
    flipHeading (Parity.turn r d)=Parity.turn (complementTurn r) (flipHeading d) := by
  cases r <;> cases d <;> rfl
private theorem move_flip (c : Cell) (h : Side) :
    flipX (neighbour c h)=neighbour (flipX c) (flipHeading h) := by
  cases h <;> simp [flipX,flipHeading,neighbour,Prod.ext_iff] <;> omega

private theorem flip_step (w : Word) (s : State) (valid : s.read<w.turns.length) :
    step (complementWord w) (flipState s) = flipState (step w s) := by
  have rd : (flipState s).read=s.read := by simp [State.read,flipState,flip_twice]
  have changed : (complementWord w).turns[s.read]?.getD .left =
      complementTurn (w.turns[s.read]?.getD .left) := by simp [complementWord, valid]
  have feq (z : Cell) : flipX z=s.cell ↔ z=flipX s.cell := by
    constructor <;> intro h
    · simpa only [flip_twice] using congrArg flipX h
    · rw [h,flip_twice]
  simp only [step,rd,changed]
  simp only [flipState,move_flip,turn_flip,complementWord,List.length_map]
  congr 1
  funext z
  simp only [feq]

theorem complement_orbit (w : Word) (t : Nat) :
    orbit (complementWord w) t=flipState (orbit w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit,orbit,ih,flip_step]
    exact orbit_symbol_lt w t _

private theorem flip_shift (d z : Cell) (k : Nat) :
    flipX (shift d k z)=shift (flipX d) k (flipX z) := by
  simp [flipX,shift,Int.mul_neg,Prod.ext_iff] <;> omega

private theorem translated_flip {pos : Nat → Cell} (h : TranslatedTail pos) :
    TranslatedTail (fun t => flipX (pos t)) := by
  obtain ⟨s,p,hp,d,nonzero,tail⟩ := h
  refine ⟨s,p,hp,flipX d,?_,?_⟩
  · intro zero
    have := congrArg flipX zero
    rw [flip_twice] at this
    exact nonzero (this.trans (by decide))
  · intro k j hj
    simp only [tail k j hj,flip_shift]

theorem complement_tail_iff (w : Word) :
    TranslatedTail (fun t => (orbit (complementWord w) t).cell) ↔
    TranslatedTail (fun t => (orbit w t).cell) := by
  simp only [complement_orbit,flipState]
  constructor
  · intro h
    simpa only [flip_twice] using translated_flip h
  · exact translated_flip

theorem Family.complement_noHighway (f : Family) :
    ¬ TranslatedTail (fun t => (orbit (complementWord f.word) t).cell) :=
  fun h => f.noHighway ((complement_tail_iff f.word).mp h)

theorem Family.complement_suffix_noHighway (f : Family) (tail : List Rotor) :
    ¬ TranslatedTail (fun t => (orbit (complementWord (f.withSuffix tail)) t).cell) :=
  fun h => f.suffix_noHighway tail ((complement_tail_iff _).mp h)

end TurmiteLean.Highways.GrowingStrips
