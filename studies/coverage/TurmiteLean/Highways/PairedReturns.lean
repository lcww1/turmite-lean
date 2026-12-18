import TurmiteLean.Highways.Recurrence
import TurmiteLean.Parity.ReflectionLap

/-!
# Mirror-symmetric returns for blank, pair-aligned turn words

At a lap boundary the frozen Truchet geometry needs only the current turn and
the parity of the physical symbol. The actual updates below keep the full
symbol modulo the literal word length. Arc labels certify that any cell visited
twice in one lap starts even. Its first increment therefore retains its turn.

This is the pair-aligned blank phase of the recurrent-symmetry argument in
Gale, Propp, Sutherland and Troubetzkoy, *Further Travels with My Ant*, §§3–4
(https://arxiv.org/abs/math/9501233). We use the repository's Truchet
edge-label certificate to prove the local evenness condition. The mirror
on cells is (x,y) ↦ (x,−1−y), with the north-facing head at the origin.
-/

namespace TurmiteLean.Highways
open TurmiteLean.Parity

private abbrev Colour (w : Word) := Fin w.turns.length
private abbrev Board (w : Word) := Cell → Colour w

private def rotor (w : Word) (a : Colour w) : Rotor := w.turns[a.val]?.getD .left

private def advance {w : Word} (a : Colour w) (v : Nat) : Colour w :=
  ⟨(a.val+v) % w.turns.length, Nat.mod_lt _ (List.length_pos_iff.mpr w.nonempty)⟩

private def zeroColour (w : Word) : Colour w := ⟨0, List.length_pos_iff.mpr w.nonempty⟩

/-- The physical blank phase starts with L and groups successive turns as
equal pairs at indices (0,1), (2,3), and so on. -/
structure PairAligned (w : Word) : Prop where
  blank_left : w.turns[0]?.getD .left = .left
  even_length : 2 ∣ w.turns.length
  pair : ∀ a : Fin w.turns.length, a.val % 2 = 0 →
    w.turns[(a.val+1) % w.turns.length]?.getD .left = w.turns[a.val]?.getD .left

namespace PairAligned

private def encode {w : Word} (a : Colour w) : Symbol :=
  match rotor w a with
  | .left => ⟨a.val%2, by omega⟩
  | .right => ⟨2+a.val%2, by omega⟩

private def shadow {w : Word} (f : Board w) : SymbolField := fun x => encode (f x)

private theorem encode_rotor {w : Word} (a : Colour w) : rotorOf (encode a) = rotor w a := by
  unfold encode
  cases rotor w a <;> simp [rotorOf, show a.val%2 < 2 by omega]

private theorem encode_parity {w : Word} (a : Colour w) : (parity (encode a)).val = a.val%2 := by
  unfold encode
  cases rotor w a <;> simp [parity]

private theorem advance_zero {w : Word} (a : Colour w) : advance a 0 = a := by
  apply Fin.ext; simp [advance, Nat.mod_eq_of_lt a.isLt]

private theorem advance_succ {w : Word} (a : Colour w) (n : Nat) :
    (advance a (n+1)).val = ((advance a n).val + 1) % w.turns.length := by
  simp [advance, Nat.add_assoc]

private theorem updated_parity {w : Word} (h : PairAligned w) (a : Colour w) (v : Nat) :
    parity (encode (advance a v)) = parity (encode a + increment v) := by
  rw [parity_add]
  apply Fin.ext
  rw [Fin.val_add, encode_parity, encode_parity]
  change ((a.val+v) % w.turns.length) % 2 = (a.val%2 + (v%4)%2)%2
  rw [Nat.mod_mod_of_dvd _ h.even_length]
  omega

/-- A four-colour lap permits a switch after two visits or after one visit from
an odd symbol. The longer physical word can keep its turn in either case. -/
private theorem actual_change_allowed {w : Word} (h : PairAligned w) (a : Colour w)
    (v : Nat) (hv : v ≤ 2) (noSwitch : rotorOf (encode a + increment v) = rotorOf (encode a)) :
    rotorOf (encode (advance a v)) = rotorOf (encode a + increment v) := by
  rw [noSwitch, encode_rotor, encode_rotor]
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
  · rw [advance_zero]
  · have even : parity (encode a) = 0 := by
      rcases parity_cases (parity (encode a)) with p | p
      · exact p
      · simp only [rotorOf_add_one, p] at noSwitch
        exact (switchRotor_ne _ noSwitch).elim
    apply h.pair a
    rw [← encode_parity a, even]; rfl
  · rw [rotorOf_add_two] at noSwitch
    exact (switchRotor_ne _ noSwitch).elim

private noncomputable def afterLap {w : Word} (f : Board w) : Board w :=
  fun x => advance (f x) (visitCount (shadow f) x)

private noncomputable def nextCertificate {w : Word} (h : PairAligned w) (f : Board w)
    {V : Cell → Bool} {o : TurmiteLean.Parity.Parity} (C : Certificate (shadow f) V o) :
    Certificate (shadow (afterLap f)) (lapVisited (shadow f) V) (o+1) where
  τ := lapLabels (shadow f) C.τ
  cross_consistent := C.lapLabels_cross
  origin_label := C.lapLabels_origin
  unvisited_zero := C.lapLabels_unvisited
  cell_equation x := (updated_parity h _ _).trans (C.lapLabels_cell_equation x)
  arc_constant := by
    rintro ⟨x,s⟩
    change lapLabels _ _ ⟨x,(tiling (shadow (afterLap f)) x).mate s⟩ = _
    by_cases hx : Exchanged (shadow f) x
    · rw [C.exchanged_uniform x hx, C.exchanged_uniform x hx]
    · have same := actual_change_allowed h (f x) _ (visitCount_le_two (shadow f) x)
          (Classical.not_not.mp hx)
      have tile : tiling (shadow (afterLap f)) x = tiling (lapSymbols (shadow f)) x :=
        congrArg (Tile.ofRotor (oddColour x)) same
      rw [tile]
      exact C.lapLabels_arc_constant ⟨x,s⟩

private theorem support_after {w : Word} (f : Board w) (hs : FiniteRotorSupport (shadow f)) :
    FiniteRotorSupport (shadow (afterLap f)) := by
  apply finitePorts_mono _ (finitePorts_or hs (originCells_finite _ (finiteOrigin_of_finiteRotorSupport hs)))
  intro x hx
  by_cases v : visitCount (shadow f) x = 0
  · exact Or.inl (by simpa only [shadow, afterLap, v, advance_zero] using hx)
  · exact Or.inr (Nat.pos_of_ne_zero v)

private abbrev model {w : Word} (f : Board w) (n : Nat) : WalkerState :=
  Parity.run n (Parity.initial (shadow f) emptyVisited zeroCounters)

/-- The literal configuration at the start of a contour traversal. -/
private structure AtStage (w : Word) (t : Nat) (f : Board w) : Prop where
  cell : (orbit w t).cell = (0,0)
  heading : (orbit w t).heading = .north
  colours : ∀ x, (orbit w t).symbols x = (f x).val

private structure Tracks (w : Word) (t n : Nat) (f : Board w) : Prop where
  cell : (orbit w (t+n)).cell = (model f n).cell
  heading : (orbit w (t+n)).heading = (model f n).heading
  colours : ∀ x, (orbit w (t+n)).symbols x = (advance (f x) (visitsBefore (shadow f) n x)).val

private theorem turn_before_visit {w : Word} (h : PairAligned w) (f : Board w)
    (safe : H1 (shadow f)) (x : Cell) (v : Nat) (hv : v+1 ≤ visitCount (shadow f) x) :
    rotor w (advance (f x) v) = rotorOf (shadow f x) := by
  have bound := visitCount_le_two (shadow f) x
  rcases (show v=0 ∨ v=1 by omega) with rfl | rfl
  · rw [advance_zero, shadow, encode_rotor]
  · rw [shadow, encode_rotor]
    apply h.pair
    rw [← encode_parity (f x)]
    have even := safe x (by omega)
    exact congrArg Fin.val even

private theorem tracks_lap {w : Word} (h : PairAligned w) (f : Board w) (t : Nat)
    (start : AtStage w t f) (lap : Lap (shadow f)) (safe : H1 (shadow f))
    (n : Nat) (hn : n ≤ lap.length) : Tracks w t n f := by
  induction n with
  | zero =>
    exact ⟨start.cell,start.heading,fun x => by
      simpa only [Nat.add_zero, visitsBefore_zero, advance_zero] using start.colours x⟩
  | succ n ih =>
    have before := ih (by omega)
    let x := (model f n).cell
    have virtual := prefix_invariant (shadow f) emptyVisited zeroCounters lap safe n (by omega)
    have site : (itinerary (shadow f) n).cell = x := (congrArg HalfEdge.cell virtual.head).symm
    have bound : visitsBefore (shadow f) n x + 1 ≤ visitCount (shadow f) x := by
      rw [← lap.occurrences_eq_visitCount]
      have eq := visitsBefore_succ (shadow f) n x
      rw [site, ite_eq_left rfl] at eq
      exact eq ▸ visitsBefore_mono (shadow f) hn x
    have agree : w.turns[(orbit w (t+n)).read]?.getD .left = rotorOf ((model f n).symbols x) := by
      rw [State.read, before.cell, before.colours, virtual.symbols x, rotorOf_visits _ safe x _ bound]
      exact turn_before_visit h f safe x _ bound
    have exit : turn (w.turns[(orbit w (t+n)).read]?.getD .left) (orbit w (t+n)).heading =
        exitSide (model f n) := by rw [agree, before.heading]; rfl
    refine ⟨?_, ?_, ?_⟩
    · exact congr (congrArg neighbour before.cell) exit
    · exact exit
    · intro y
      change (if y = (orbit w (t+n)).cell then ((orbit w (t+n)).read+1) % w.turns.length
        else (orbit w (t+n)).symbols y) = _
      rw [State.read, before.cell, before.colours, before.colours, visitsBefore_succ, site]
      change (if y = x then _ else _) = _
      by_cases hy : y = x
      · subst y; simp [advance_succ, x]
      · simp [hy, Ne.symm hy]

private theorem finish_lap {w : Word} (h : PairAligned w) (f : Board w) (t : Nat)
    (start : AtStage w t f) (lap : Lap (shadow f)) (safe : H1 (shadow f)) :
    AtStage w (t+lap.length) (afterLap f) := by
  have tracks := tracks_lap h f t start lap safe lap.length (Nat.le_refl _)
  have home : AtOrigin (model f lap.length) :=
    (atOrigin_iff _).mpr ((prefix_invariant _ _ _ lap safe _ (Nat.le_refl _)).head.trans lap.period)
  refine ⟨tracks.cell.trans home.1, tracks.heading.trans home.2, fun x => ?_⟩
  have cnt : visitsBefore (shadow f) lap.length x = visitCount (shadow f) x :=
    lap.occurrences_eq_visitCount x
  simpa only [cnt, afterLap] using tracks.colours x

/-- Induction data at a completed lap. The symmetry here compares the entire
physical colour, even when two different colours select the same turn. -/
private structure Boundary (w : Word) where
  time : Nat
  board : Board w
  atStage : AtStage w time board
  symmetric : ∀ x, board (reflectCell x) = board x
  finite : FiniteRotorSupport (shadow board)
  visited : Cell → Bool
  label : TurmiteLean.Parity.Parity
  cert : Certificate (shadow board) visited label

private def first {w : Word} (h : PairAligned w) : Boundary w where
  time := 0
  board := fun _ => zeroColour w
  atStage := ⟨rfl, rfl, fun _ => rfl⟩
  symmetric _ := rfl
  finite := by
    refine ⟨[], fun c => ?_⟩
    have impossible := c.property
    change rotorOf (encode (zeroColour w)) = .right at impossible
    rw [encode_rotor] at impossible
    exact Rotor.noConfusion (h.blank_left.symm.trans impossible)
  visited := emptyVisited
  label := 0
  cert := evenZeroCertificate _ (fun _ => Fin.ext (encode_parity (zeroColour w))) _

private noncomputable def Boundary.lap {w : Word} (b : Boundary w) : Lap (shadow b.board) :=
  Classical.choice (exists_lap (finiteOrigin_of_finiteRotorSupport b.finite))

private noncomputable def Boundary.next {w : Word} (b : Boundary w) (h : PairAligned w) : Boundary w where
  time := b.time+b.lap.length
  board := afterLap b.board
  atStage := finish_lap h _ _ b.atStage b.lap b.cert.h1
  symmetric x := by
    have refl : ReflInvariant (shadow b.board) := fun y => congrArg encode (b.symmetric y)
    unfold afterLap
    rw [b.symmetric x, visitCount_reflect refl x]
  finite := support_after b.board b.finite
  visited := lapVisited (shadow b.board) b.visited
  label := b.label+1
  cert := nextCertificate h _ b.cert

private noncomputable def boundary {w : Word} (h : PairAligned w) : Nat → Boundary w
  | 0 => first h
  | i+1 => (boundary h i).next h

/-- Physical step at the end of the i-th contour, counting the initial state as i = 0. -/
noncomputable def returnTime {w : Word} (h : PairAligned w) (i : Nat) : Nat := (boundary h i).time

theorem returnTime_lt {w : Word} (h : PairAligned w) (i : Nat) :
    h.returnTime i < h.returnTime (i+1) :=
  Nat.lt_add_of_pos_right (boundary h i).lap.positive

theorem returnTime_ge {w : Word} (h : PairAligned w) (i : Nat) : i ≤ h.returnTime i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (h.returnTime_lt i))

theorem at_return {w : Word} (h : PairAligned w) (i : Nat) :
    let s := orbit w (h.returnTime i)
    s.cell = (0,0) ∧ s.heading = .north ∧ ∀ c, s.symbols (reflectCell c) = s.symbols c := by
  let b := boundary h i
  exact ⟨b.atStage.cell, b.atStage.heading, fun c =>
    (b.atStage.colours _).trans ((congrArg Fin.val (b.symmetric c)).trans (b.atStage.colours c).symm)⟩

/-- The first positive return to the same directed entry edge finishes the lap. -/
private theorem no_home_between {w : Word} (h : PairAligned w) (b : Boundary w) (m : Nat)
    (hm : 0 < m) (inside : m < b.lap.length) :
    ¬ ((orbit w (b.time+m)).cell = (0,0) ∧ (orbit w (b.time+m)).heading = .north) := by
  intro home
  have tracks := tracks_lap h b.board b.time b.atStage b.lap b.cert.h1 m (Nat.le_of_lt inside)
  have virtual := prefix_invariant (shadow b.board) emptyVisited zeroCounters b.lap b.cert.h1 m
    (Nat.le_of_lt inside)
  have returned : AtOrigin (model b.board m) :=
    ⟨tracks.cell.symm.trans home.1, tracks.heading.symm.trans home.2⟩
  exact b.lap.not_axis_of_lt m hm inside (virtual.head.symm.trans ((atOrigin_iff _).mp returned))

/-- Every physical origin/north return is one of the contour boundaries. -/
theorem return_index_of_home {w : Word} (h : PairAligned w) (t : Nat)
    (hc : (orbit w t).cell = (0,0)) (hh : (orbit w t).heading = .north) :
    ∃ i, t = h.returnTime i := by
  obtain ⟨k,gt,firstGt⟩ := exists_least_nat (fun i => t < h.returnTime i)
    ⟨t+1, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (h.returnTime_ge _)⟩
  cases k with
  | zero => exact (Nat.not_lt_zero t gt).elim
  | succ i =>
    have le := Nat.le_of_not_lt (firstGt i (Nat.lt_succ_self i))
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · let b := boundary h i
      change b.time < t at lt
      change t < b.time+b.lap.length at gt
      have n := no_home_between h b (t-b.time) (by omega) (by omega)
      rw [show b.time + (t-b.time) = t by omega] at n
      exact (n ⟨hc,hh⟩).elim
    · exact ⟨i,eq.symm⟩

theorem mirror_at_home {w : Word} (h : PairAligned w) (t : Nat)
    (hc : (orbit w t).cell = (0,0)) (hh : (orbit w t).heading = .north) (c : Cell) :
    (orbit w t).symbols (reflectCell c) = (orbit w t).symbols c := by
  obtain ⟨i,rfl⟩ := h.return_index_of_home t hc hh
  exact (h.at_return i).2.2 c

theorem no_translated_tail {w : Word} (h : PairAligned w) :
    ¬ TranslatedTail (fun t => (orbit w t).cell) :=
  recurrent_excludes_translated_tail _ (0,0) (fun n => ⟨h.returnTime n, h.returnTime_ge n, (h.at_return n).1⟩)

end PairAligned
end TurmiteLean.Highways
