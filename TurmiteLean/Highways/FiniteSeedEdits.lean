import TurmiteLean.Highways.PrefixCertificate

/-! Decide preservation of a blank highway's position and incoming heading under
finite changes to its initial colours. A turn mismatch on read t changes pose at t+1. -/

namespace TurmiteLean.Highways.FiniteSeedEdits
open PrefixCertificate

/-- Initial cell colours. The first entry at a repeated coordinate takes precedence.
Colours are interpreted modulo the literal rule length. -/
abbrev Edits := List (Cell × Nat)

def offset : Edits → Cell → Nat
  | [], _ => 0
  | (site, colour) :: rest, c => if c = site then colour else offset rest c

private theorem offset_zero {es : Edits} {c : Cell} (h : c ∉ es.map Prod.fst) :
    offset es c = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [offset, h.1, ih h.2]

def editedOrbit (w : Word) (es : Edits) : Nat → State
  | 0 => { blank with symbols := fun c => offset es c % w.turns.length }
  | t+1 => step w (editedOrbit w es t)

def pose (s : State) : Cell × Side := (s.cell, s.heading)

private def rotor (w : Word) (i : Nat) : Rotor := w.turns[i]?.getD .left

/-- Turns disagree at a reference read if the edited walker has followed the
same path up to this read. The offset survives every common increment. -/
def mismatch (w : Word) (es : Edits) (c : Cell) (symbol : Nat) : Bool :=
  decide (rotor w ((symbol + offset es c) % w.turns.length) ≠ rotor w symbol)

private structure Aligned (w : Word) (es : Edits) (t : Nat) : Prop where
  cell : (editedOrbit w es t).cell = (orbit w t).cell
  heading : (editedOrbit w es t).heading = (orbit w t).heading
  colours : ∀ c, (editedOrbit w es t).symbols c =
    ((orbit w t).symbols c + offset es c) % w.turns.length

private abbrev bad (w : Word) (es : Edits) (t : Nat) :=
  mismatch w es (orbit w t).cell (orbit w t).read

private theorem rotor_injective_at (h : Side) {a b : Rotor}
    (eq : Parity.turn a h = Parity.turn b h) : a = b := by
  cases h <;> cases a <;> cases b <;> first | rfl | contradiction

private theorem read_aligned {w es t} (a : Aligned w es t) :
    (editedOrbit w es t).read =
      ((orbit w t).read + offset es (orbit w t).cell) % w.turns.length := by
  simpa [State.read, a.cell] using a.colours (orbit w t).cell

private theorem next_aligned {w es t} (a : Aligned w es t) (ok : bad w es t = false) :
    Aligned w es (t+1) := by
  have same : rotor w (editedOrbit w es t).read = rotor w (orbit w t).read := by
    simpa [bad, mismatch, read_aligned a] using ok
  unfold rotor at same
  refine ⟨?_, ?_, ?_⟩
  · simp only [editedOrbit, orbit, step, a.cell, a.heading, same]
  · simp only [editedOrbit, orbit, step, a.heading, same]
  · intro c
    by_cases he : c = (orbit w t).cell
    · subst c
      simp only [editedOrbit, orbit, step, a.cell, read_aligned a]
      simp [Nat.add_comm, Nat.add_left_comm]
    · simp [editedOrbit, orbit, step, a.cell, he, a.colours]

private theorem aligned_before {w es} (t : Nat) (ok : ∀ i < t, bad w es i = false) :
    Aligned w es t := by
  induction t with
  | zero => exact ⟨rfl, rfl, fun c => by simp [editedOrbit, orbit, blank]⟩
  | succ t ih => exact next_aligned (ih (fun i h => ok i (by omega))) (ok t (by omega))

private theorem next_differs {w es t} (a : Aligned w es t) (no : bad w es t = true) :
    pose (editedOrbit w es (t+1)) ≠ pose (orbit w (t+1)) := by
  intro eq
  have heading := congrArg Prod.snd eq
  change Parity.turn (rotor w (editedOrbit w es t).read) (editedOrbit w es t).heading =
    Parity.turn (rotor w (orbit w t).read) (orbit w t).heading at heading
  rw [a.heading] at heading
  have same := rotor_injective_at _ heading
  simp [bad, mismatch, ← read_aligned a, same] at no

/-- A finite window and an all-phase translation theorem for the physical blank
orbit. Other certificate formats can instantiate the same checker. -/
structure Highway (w : Word) where
  start : Nat
  period : Nat
  drift : Cell
  window : Nat → Reading
  positive : 0 < period
  moving : drift ≠ (0,0)
  initial : ∀ t < start + period, (orbit w t).observe = window t
  tail : ∀ k j, j < period → (orbit w (start + period*k + j)).observe =
    translate drift k (window (start+j))

def ofPrefix {a : Pattern} (ok : Checked a) (suffix : List Rotor) : Highway (a.word suffix) where
  start := a.start
  period := a.period
  drift := a.drift
  window t := (sample a.opening t).observe
  positive := ok.period_pos
  moving := ok.drift_ne_zero
  initial _ ht := initial_trace ok suffix ht
  tail k j hj := (blank_highway ok suffix k j hj).trans
    (congrArg _ (initial_trace ok [] (Nat.add_lt_add_left hj _)))

/-- Solve site = base + k * drift for the nonnegative integer k. -/
private def rayIndex (d base site : Cell) : Option Nat :=
  let k := (if d.1 = 0 then (site.2-base.2)/d.2 else (site.1-base.1)/d.1).toNat
  if shift d k base = site then some k else none

private theorem rayIndex_hit (d base : Cell) (moving : d ≠ (0,0)) (k : Nat) :
    rayIndex d base (shift d k base) = some k := by
  have cancel (a b : Int) : a+b-a=b := by omega
  by_cases hx : d.1 = 0
  · have hy : d.2 ≠ 0 := fun h => moving (Prod.ext hx h)
    simp [rayIndex, shift, hx, cancel, Int.mul_ediv_cancel _ hy]
  · simp [rayIndex, shift, hx, cancel, Int.mul_ediv_cancel _ hx]

private theorem rayIndex_sound {d base site k} (h : rayIndex d base site = some k) :
    shift d k base = site := by
  let i := (if d.1 = 0 then (site.2-base.2)/d.2 else (site.1-base.1)/d.1).toNat
  change (if shift d i base = site then some i else none) = some k at h
  split at h
  next hsite => exact (Option.some.inj h) ▸ hsite
  next => contradiction

private def lateRead {w} (hw : Highway w) (es : Edits) (j : Nat) (r : Reading)
    (site : Cell) : Option Nat := do
  let k ← rayIndex hw.drift r.cell site
  if mismatch w es site r.symbol then some (hw.start + hw.period*k + j) else none

private def badTimes {w} (hw : Highway w) (es : Edits) : List Nat :=
  let sites := es.map Prod.fst
  let early := (List.range hw.start).filter fun t =>
    let r := hw.window t
    mismatch w es r.cell r.symbol
  early ++ (List.range hw.period).flatMap fun j =>
    let r := hw.window (hw.start+j)
    sites.filterMap (lateRead hw es j r)

private theorem late_iff {w} (hw : Highway w) (es : Edits) (j : Nat) (r : Reading)
    (site : Cell) (t : Nat) :
    lateRead hw es j r site = some t ↔
    ∃ k, shift hw.drift k r.cell = site ∧ mismatch w es site r.symbol = true ∧
      hw.start + hw.period*k + j = t := by
  constructor
  · intro h
    unfold lateRead at h
    cases hk : rayIndex hw.drift r.cell site with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h
      split at h
      next hm => exact ⟨k, rayIndex_sound hk, hm, Option.some.inj h⟩
      next => contradiction
  · rintro ⟨k,rfl,hm,rfl⟩
    simp [lateRead, rayIndex_hit _ _ hw.moving, hm]

private theorem mem_badTimes {w} (hw : Highway w) (es : Edits) (t : Nat) :
    t ∈ badTimes hw es ↔ bad w es t = true := by
  have atRead (i : Nat) (r : Reading) (h : (orbit w i).observe = r) :
      bad w es i = mismatch w es r.cell r.symbol := by
    rw [← h]; rfl
  simp only [badTimes, List.mem_append, List.mem_filter, List.mem_range,
    List.mem_flatMap, List.mem_filterMap, late_iff]
  constructor
  · rintro (⟨ht,hm⟩ | ⟨j,hj,c,_,k,hc,hm,rfl⟩)
    · rwa [atRead _ _ (hw.initial _ (by omega))]
    · simpa only [atRead _ _ (hw.tail k j hj), translate, hc] using hm
  · intro hm
    by_cases early : t < hw.start
    · exact Or.inl ⟨early, (atRead t _ (hw.initial t (by omega))) ▸ hm⟩
    · let k := (t-hw.start)/hw.period
      let j := (t-hw.start)%hw.period
      have hj : j < hw.period := Nat.mod_lt _ hw.positive
      have ht : hw.start + hw.period*k + j = t := by
        have := Nat.mod_add_div (t-hw.start) hw.period
        dsimp [k,j]; omega
      let r := hw.window (hw.start+j)
      let c := shift hw.drift k r.cell
      have hread := hw.tail k j hj
      rw [ht] at hread
      have hm' : mismatch w es c r.symbol = true := by
        simpa only [atRead _ _ hread, translate, c, r] using hm
      have hc : c ∈ es.map Prod.fst := by
        apply Classical.byContradiction
        intro h
        have small := orbit_symbol_lt w t (orbit w t).cell
        change (orbit w t).read < w.turns.length at small
        have hs := congrArg Reading.symbol hread
        change (orbit w t).read = r.symbol at hs
        simp [mismatch, offset_zero h, ← hs, Nat.mod_eq_of_lt small] at hm'
      exact Or.inr ⟨j,hj,c,hc,k,rfl,hm',ht⟩

/-- First move number at which the pose differs, or none for agreement forever. -/
def firstDivergence {w} (hw : Highway w) (es : Edits) : Option Nat :=
  (badTimes hw es).min?.map Nat.succ

def Preserved (w : Word) (es : Edits) : Prop :=
  ∀ t, pose (editedOrbit w es t) = pose (orbit w t)

def FirstDifference (w : Word) (es : Edits) (move : Nat) : Prop :=
  (∀ t < move, pose (editedOrbit w es t) = pose (orbit w t)) ∧
    pose (editedOrbit w es move) ≠ pose (orbit w move)

theorem correct {w} (hw : Highway w) (es : Edits) :
    match firstDivergence hw es with
    | none => Preserved w es
    | some move => FirstDifference w es move := by
  unfold firstDivergence
  cases h : (badTimes hw es).min? with
  | none =>
    have hempty := List.min?_eq_none_iff.mp h
    intro t
    have al := aligned_before t (w := w) (es := es) fun i _ => by
      cases hi : bad w es i with
      | false => rfl
      | true => simpa [hempty] using (mem_badTimes hw es i).mpr hi
    exact Prod.ext al.cell al.heading
  | some i =>
    obtain ⟨hm,least⟩ := List.min?_eq_some_iff.mp h
    have before (t : Nat) (ht : t < i) : bad w es t = false := by
      cases hbad : bad w es t with
      | false => rfl
      | true => exact False.elim ((Nat.not_le_of_gt ht) (least _ ((mem_badTimes hw es t).mpr hbad)))
    refine ⟨fun t ht => ?_, next_differs (aligned_before i before) ((mem_badTimes hw es i).mp hm)⟩
    have al := aligned_before t (w := w) (es := es) fun j hj => before j (by omega)
    exact Prod.ext al.cell al.heading

theorem preserved_iff {w} (hw : Highway w) (es : Edits) :
    firstDivergence hw es = none ↔ Preserved w es := by
  have verdict := correct hw es
  cases result : firstDivergence hw es with
  | none => simpa [result] using verdict
  | some m =>
    simp only [result] at verdict
    exact ⟨(fun h => by cases h), fun h => False.elim (verdict.2 (h m))⟩

theorem firstDifference_iff {w} (hw : Highway w) (es : Edits) (m : Nat) :
    firstDivergence hw es = some m ↔ FirstDifference w es m := by
  have verdict := correct hw es
  cases result : firstDivergence hw es with
  | none =>
    simp only [result] at verdict
    exact ⟨(fun h => by cases h), fun h => False.elim (h.2 (verdict m))⟩
  | some n =>
    simp only [result] at verdict
    constructor
    · intro eq; cases eq; exact verdict
    · intro h
      by_cases hn : n < m
      · exact False.elim (verdict.2 (h.1 n hn))
      by_cases hm : m < n
      · exact False.elim (h.2 (verdict.1 m hm))
      exact congrArg some (by omega)

end TurmiteLean.Highways.FiniteSeedEdits
