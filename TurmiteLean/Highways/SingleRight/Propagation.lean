import TurmiteLean.Highways.SingleRight.Certificate

/-!
# Propagation without a global tape reset

The protected region contains the patch and every forward translate.
A frame records the physical position and compass orientation of this
local coordinate system. The frame never changes the literal turn word.
-/

namespace TurmiteLean.Highways.SingleRight

def Front (p : Cell) : Prop :=
  -4 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 6 ∧
    ((0 ≤ p.1 ∧ 0 ≤ p.2) ∨ (p.1 = -1 ∧ 4 ≤ p.2))

instance (p : Cell) : Decidable (Front p) := by unfold Front; infer_instance

theorem patch_front : ∀ p ∈ patch, Front p := by decide

theorem front_diag {p : Cell} (hp : Front p) : Front (diag p) := by
  unfold Front diag at *
  dsimp at *
  omega

theorem outside_diag {p : Cell} (hp : Front p) (hn : p ∉ patch) : diag p ∉ patch := by
  have back : ∀ q ∈ patch, Front (q.1-1,q.2-1) → (q.1-1,q.2-1) ∈ patch := by decide
  intro h
  have := back _ h
  simp [diag] at this
  exact hn (this hp)

/-- The compass image of local north specifies a rotation, never a reflection. -/
structure Frame where
  base : Cell
  north : Side

def Frame.place (F : Frame) (p : Cell) : Cell :=
  match F.north with
  | .north => (F.base.1+p.1,F.base.2+p.2)
  | .east => (F.base.1+p.2,F.base.2-p.1)
  | .south => (F.base.1-p.1,F.base.2-p.2)
  | .west => (F.base.1-p.2,F.base.2+p.1)

def Frame.dir (F : Frame) (h : Side) : Side :=
  match F.north with
  | .north => h
  | .east => Parity.turnRight h
  | .south => h.opposite
  | .west => Parity.turnLeft h

def Frame.next (F : Frame) : Frame := ⟨F.place (1,1), F.north⟩

def Frame.unit (F : Frame) : Cell :=
  match F.north with
  | .north => (1,1)
  | .east => (1,-1)
  | .south => (-1,-1)
  | .west => (-1,1)

def origin : Frame := ⟨(0,0),.north⟩

theorem Frame.inj (F : Frame) (p q : Cell) : F.place p = F.place q ↔ p = q := by
  cases F with
  | mk b n => cases n <;> simp [place, Prod.ext_iff] <;> omega

theorem Frame.move (F : Frame) (p : Cell) (h : Side) :
    neighbour (F.place p) (F.dir h) = F.place (neighbour p h) := by
  cases F with
  | mk b n =>
    cases n <;> cases h <;>
      simp [place, dir, neighbour, Parity.turnLeft, Parity.turnRight, Side.opposite] <;> omega

theorem Frame.turn (F : Frame) (r : Rotor) (h : Side) :
    Parity.turn r (F.dir h) = F.dir (Parity.turn r h) := by
  cases F with
  | mk b n => cases n <;> cases h <;> cases r <;> rfl

theorem Frame.place_next (F : Frame) (p : Cell) : F.next.place p = F.place (diag p) := by
  cases F with
  | mk b n => cases n <;> simp [next, place, diag] <;> omega

theorem Frame.advance (F : Frame) (p : Cell) :
    F.next.place p = ((F.place p).1 + F.unit.1, (F.place p).2 + F.unit.2) := by
  rw [place_next]
  cases F with
  | mk b n => cases n <;> simp [place, unit, diag] <;> omega

/-- Agreement is required only ahead of the trail. -/
structure Matches (F : Frame) (s ref : State) (zone : Cell → Prop := Front) : Prop where
  cell : s.cell = F.place ref.cell
  heading : s.heading = F.dir ref.heading
  tape : ∀ p, zone p → s.symbols (F.place p) = ref.symbols p

variable {m : Nat} {s ref : State} {F : Frame} {d : Split m}

def Entry (d : Split m) (F : Frame) (s : State) : Prop := Matches F s (seed d)

theorem seed_entry (d : Split m) : Entry d origin (seed d) := by
  refine ⟨rfl,rfl,?_⟩
  intro p _
  simp [Frame.place, origin]

variable {zone : Cell → Prop}

theorem Matches.read (h : Matches F s ref zone) (hp : zone ref.cell) : s.read = ref.read := by
  unfold State.read
  rw [h.cell, h.tape _ hp]

theorem Matches.step_eq (h : Matches F s ref zone) (hp : zone ref.cell) :
    Matches F (step (word m) s) (step (word m) ref) zone := by
  constructor
  · simp only [step, h.read hp, h.cell, h.heading, Frame.turn, Frame.move]
  · simp only [step, h.read hp, h.heading, Frame.turn]
  · intro p hf
    simp only [step, h.read hp, h.cell, Frame.inj, h.tape _ hf]

theorem Matches.follow (h : Matches F s ref zone) (k : Nat)
    (safe : ∀ j, j < k → zone (run m ref j).cell) :
    Matches F (run m s k) (run m ref k) zone ∧ trace m s k = trace m ref k := by
  induction k with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    obtain ⟨hm,ht⟩ := ih (fun j hj => safe j (by omega))
    have hp := safe k (by omega)
    refine ⟨hm.step_eq hp, ?_⟩
    rw [trace, trace, ht]
    simp only [mark, hm.read hp]

theorem unchanged {area : List Cell} (m : Nat) (s : State) (k : Nat)
    (safe : ∀ j, j < k → (run m s j).cell ∈ area) (p : Cell) (hn : p ∉ area) :
    (run m s k).symbols p = s.symbols p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : p ≠ (run m s k).cell := fun he => hn (he.symm ▸ safe k (by omega))
    simp only [run, step, h, ↓reduceIte]
    exact ih (fun j hj => safe j (by omega))

/-- One block, including agreement on all future translates of the patch. -/
theorem propagate (h : Entry d F s) :
    Entry d.flip F.next (run m s (time d)) ∧ trace m s (time d) = block d := by
  obtain ⟨f,t,overlap⟩ := execute d
  obtain ⟨hm,ht⟩ := Matches.follow h (m := m) (block d).length
    (fun j hj => patch_front _ (t.inside j hj))
  rw [t.finish] at hm
  refine ⟨⟨?_,hm.heading,?_⟩, ht.trans t.turns⟩
  · rw [Frame.place_next]
    exact hm.cell
  · intro p hp
    rw [Frame.place_next]
    refine (hm.tape _ (front_diag hp)).trans ?_
    change f (diag p) = _
    by_cases hmem : p ∈ patch
    · exact overlap p hmem
    have hn := outside_diag hp hmem
    have eq := unchanged m (seed d) _ t.inside (diag p) hn
    rw [t.finish] at eq
    exact eq.trans (by simp [seed, hn, hmem])

theorem seed_front (d : Split m) (i : Nat) : Front (run m (seed d) i).cell := by
  induction i using Nat.strongRecOn generalizing d with
  | ind i ih =>
    by_cases h : i < time d
    · obtain ⟨_,t,_⟩ := execute d
      exact patch_front _ (t.inside i h)
    have pos : 0 < time d := by rw [time_eq]; omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have e := (propagate (seed_entry d)).1
    have a := (Matches.follow e (m := m) j
      (fun u hu => ih u (by omega) d.flip)).1
    rw [run_add,a.cell,Frame.place_next]
    simpa [origin, Frame.place] using front_diag (ih j (by omega) d.flip)

/-- All future poses and read symbols agree, even with arbitrary paint behind. -/
theorem follow_forever (h : Entry d F s) (i : Nat) :
    Matches F (run m s i) (run m (seed d) i) ∧
      (run m s i).read = (run m (seed d) i).read := by
  have a := (Matches.follow h (m := m) i (fun j _ => seed_front d j)).1
  exact ⟨a,a.read (seed_front d i)⟩

end TurmiteLean.Highways.SingleRight
