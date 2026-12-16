import TurmiteLean.Parity.SyncSchedule

/-! The two turns on a directed edge determine the two exterior
ports. The visit indices are local to the gap. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync

/-- Four successive departure clocks starting at t, with x → y
as the middle step. -/
structure Edge (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) (t : Nat) : Prop where
  start : a ≤ t
  stop : t+3 < a+n
  atX : (W σ (t+1)).cell = x
  arrow : exitSide (W σ (t+1)) = d

def base (σ : SymbolField) (a : Nat) (x : Cell) (d : Side) : Point :=
  ((W σ a).symbols x,(W σ a).symbols (neighbour x d))

def ranks (σ : SymbolField) (a : Nat) (x : Cell) (d : Side) (t : Nat) : Point :=
  (increment (departureCount σ a (t+1-a) x),
   increment (departureCount σ a (t+2-a) (neighbour x d)))

def pair (σ : SymbolField) (t : Nat) := (readTurn σ (t+1),readTurn σ (t+2))

def source (x : Cell) (d : Side) (r : Rotor) := neighbour x (turn r d)
def target (x : Cell) (d : Side) (r : Rotor) := neighbour (neighbour x d) (turn r d)

variable {σ : SymbolField} {a n t : Nat} {x : Cell} {d : Side}

theorem Edge.atY (e : Edge σ a n x d t) : (W σ (t+2)).cell = neighbour x d := by
  change neighbour (W σ (t+1)).cell (exitSide (W σ (t+1))) = _
  rw [e.atX,e.arrow]

theorem Edge.phase (e : Edge σ a n x d t) :
    pair σ t = turns (base σ a x d) (ranks σ a x d t) := by
  have lo := e.start
  have p (k : Nat) (c : Cell) (l : a ≤ k) : (W σ k).symbols c =
      (W σ a).symbols c + increment (departureCount σ a (k-a) c) := by
    have h := W_symbols_interval σ a (k-a) c
    rw [Nat.add_sub_of_le l] at h
    exact h
  unfold pair readTurn
  rw [e.atX,e.atY,p (t+1) _ (by omega),p (t+2) _ (by omega)]
  rfl

theorem Edge.ports (e : Edge σ a n x d t) :
    (W σ t).cell = source x d (pair σ t).1 ∧
    (W σ (t+3)).cell = target x d (pair σ t).2 := by
  have twice (r : Rotor) (h : Side) : turn r (turn r h) = h.opposite := by
    cases r <;> cases h <;> rfl
  constructor
  · rw [W_pred_cell σ t,e.atX]
    unfold source
    rw [← e.arrow]
    exact congrArg (neighbour x) (twice (readTurn σ (t+1)) (W σ (t+1)).heading).symm
  · change neighbour (W σ (t+2)).cell (turn (readTurn σ (t+2)) (exitSide (W σ (t+1)))) = _
    rw [e.atY,e.arrow]
    rfl

/-- Schedules may omit occurrences. A single pair of reads at the
appropriate ranks suffices to witness the corresponding leg. -/
def Sample (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) (vs : List Point) :=
  ∀ v ∈ vs, ∃ t, Edge σ a n x d t ∧ ranks σ a x d t = v

def Realised (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) (r s : Rotor) :=
  ∃ t, Edge σ a n x d t ∧ pair σ t = (r,s)

theorem hit_of_sample {vs : List Point} (sub : Sample σ a n x d vs) (r s : Rotor)
    (hit : ∃ v ∈ vs, turns (base σ a x d) v = (r,s)) :
    Realised σ a n x d r s := by
  obtain ⟨v,hv,yes⟩ := hit
  obtain ⟨t,e,eq⟩ := sub v hv
  exact ⟨t,e,by rw [e.phase,eq,yes]⟩

theorem full_edge {vs : List Point} (sub : Sample σ a n x d vs) (all : Covers vs)
    (r s : Rotor) : Realised σ a n x d r s :=
  hit_of_sample sub r s ((covers_iff vs).mp all _ r s)

/-- Both positions on side k are in the core. Nothing is assumed
about either position on the other side, even that it was visited. -/
structure CoreSide (N : Cell → Nat) (x : Cell) (d : Side) (k : Rotor) : Prop where
  fromCore : Core N (source x d k)
  toCore : Core N (target x d k)

/-- When both opposite sites are known second-ring neighbours,
unequal turns are necessary and sufficient. -/
structure Straight (N : Cell → Nat) (x : Cell) (d : Side) (k : Rotor) : Prop
    extends CoreSide N x d k where
  fromOuter : Second N (source x d (Tile.switchRotor k))
  toOuter : Second N (target x d (Tile.switchRotor k))

theorem straight_iff {k : Rotor} (h : Straight (departureCount σ a n) x d k)
    (e : Edge σ a n x d t) : Across σ a n t ↔ (pair σ t).1 ≠ (pair σ t).2 := by
  refine ⟨opposite σ a n t,?_⟩
  intro diff
  have alt : ∀ r s : Rotor, r ≠ s →
      (r = k ∧ s = Tile.switchRotor k) ∨ (r = Tile.switchRotor k ∧ s = k) := by
    intro r s; cases k <;> cases r <;> cases s <;> decide
  unfold Across
  dsimp only
  rw [e.ports.1,e.ports.2]
  rcases alt _ _ diff with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v]; exact .inl ⟨h.fromCore,h.toOuter⟩
  · rw [u,v]; exact .inr ⟨h.fromOuter,h.toCore⟩

/-- A crossing entirely inside a trip must fold away from the core.
This determines both turns without reading either initial colour. -/
theorem interior_turn {k : Rotor} (h : CoreSide (departureCount σ a n) x d k)
    (e : Edge σ a n x d t) {s v : Nat} (p : Trip σ a n s v)
    (l : s < t) (r : t+3 < v) :
    pair σ t = (Tile.switchRotor k, Tile.switchRotor k) := by
  have flip (u : Rotor) (diff : u ≠ k) : u = Tile.switchRotor k := by
    cases u <;> cases k <;> first | rfl | contradiction
  apply Prod.ext
  · apply flip
    intro eq
    apply p.absent _ l (by omega)
    rw [e.ports.1,eq]
    exact h.fromCore
  · apply flip
    intro eq
    apply p.absent _ (by omega) r
    rw [e.ports.2,eq]
    exact h.toCore

theorem interior_equal {k : Rotor} (h : CoreSide (departureCount σ a n) x d k)
    (e : Edge σ a n x d t) {s v : Nat} (p : Trip σ a n s v)
    (l : s < t) (r : t+3 < v) : (pair σ t).1 = (pair σ t).2 := by
  rw [interior_turn h e p l r]

def splitRanks (i j k : Point) :=
  j.1 = i.1 ∧ j.2 = i.2+2 ∧ k.1 = i.1+2 ∧ k.2 = i.2

/-- Starting from equal turns, leaving one rank unchanged modulo four
and advancing the other by two produces the two opposite words. -/
theorem stagger (p i j k : Point) (step : splitRanks i j k)
    (same : (turns p i).1 = (turns p i).2) :
    (turns p j = (.left,.right) ∧ turns p k = (.right,.left)) ∨
    (turns p j = (.right,.left) ∧ turns p k = (.left,.right)) := by
  obtain ⟨a,b,c,d⟩ := step
  have flip (s v : Symbol) : rotorOf (s+(v+2)) = Tile.switchRotor (rotorOf (s+v)) := by
    revert s v; decide
  simp only [turns,state] at same ⊢
  rw [a,b,c,d,flip,flip,same]
  cases rotorOf (p.2 + i.2) <;> decide

theorem two_sites (x : Cell) (d : Side) (r : Rotor) :
    source x d r ≠ target x d r := by
  cases d <;> cases r <;> simp [source,target,turn,turnLeft,turnRight,neighbour] <;> omega

/-- Once one fold lies strictly inside a trip, the two rank shifts
force visits to both sites opposite the core. No bound or positive
visit count at the two destinations is required. -/
theorem staggered_visits {k : Rotor} {u w s v : Nat}
    (h : CoreSide (departureCount σ a n) x d k)
    (e : Edge σ a n x d t) (f : Edge σ a n x d u) (g : Edge σ a n x d w)
    (p : Trip σ a n s v) (l : s < t) (r : t+3 < v)
    (step : splitRanks (ranks σ a x d t) (ranks σ a x d u) (ranks σ a x d w)) :
    (W σ u).cell = source x d (Tile.switchRotor k) ∧
    (W σ (u+3)).cell = target x d k ∧
    (W σ w).cell = source x d k ∧
    (W σ (w+3)).cell = target x d (Tile.switchRotor k) ∧
    (W σ u).cell ≠ (W σ (w+3)).cell := by
  have fixed := interior_turn h e p l r
  have code : pair σ u = (Tile.switchRotor k,k) ∧ pair σ w = (k,Tile.switchRotor k) := by
    rw [e.phase] at fixed
    rw [f.phase,g.phase]
    obtain ⟨a,b,c,d⟩ := step
    have flip (z i : Symbol) : rotorOf (z+(i+2)) = Tile.switchRotor (rotorOf (z+i)) := by
      revert z i; decide
    simp only [turns,state,Prod.mk.injEq] at fixed ⊢
    rw [a,b,c,d,flip,flip,fixed.1,fixed.2]
    cases k <;> decide
  rw [f.ports.1,f.ports.2,g.ports.1,g.ports.2,code.1,code.2]
  exact ⟨rfl,rfl,rfl,rfl,two_sites _ _ _⟩

/-- This forces opposite crossings of different second-ring sites.
Either crossing can come first. -/
theorem staggered_edge {k : Rotor} {u w s v : Nat}
    (h : Straight (departureCount σ a n) x d k)
    (e : Edge σ a n x d t) (f : Edge σ a n x d u) (g : Edge σ a n x d w)
    (p : Trip σ a n s v) (l : s < t) (r : t+3 < v)
    (step : splitRanks (ranks σ a x d t) (ranks σ a x d u) (ranks σ a x d w)) :
    Across σ a n u ∧ Across σ a n w ∧ pair σ u ≠ pair σ w ∧
    source x d (Tile.switchRotor k) ≠ target x d (Tile.switchRotor k) := by
  have same := interior_equal h.toCoreSide e p l r
  rw [e.phase] at same
  rw [straight_iff h f,straight_iff h g,f.phase,g.phase]
  refine ⟨?_,?_,?_,two_sites _ _ _⟩ <;>
    rcases stagger _ _ _ _ step same with ⟨left,right⟩|⟨left,right⟩ <;>
    simp [left,right]

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync
