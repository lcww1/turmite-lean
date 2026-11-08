import TurmiteLean.Parity.BlankReplayState

/-!
# Finite-state blank replay, item 2: correspondence to the genuine walker, first-exit stopping, the cap

Item 2 of the m6-blank-replay commission.

* `BlankReplayRepresents st w`: the finite state `st` over `D` represents the walker state `w` — the same head cell
  and heading, and on every row of `D` the same symbol, the same visited flag and, at each of the row's four
  half-edges, the counter parity of `w` (the reviewed projection `ProjEq`, restricted to the table's rows).
* `blankReplayStep_represents`: one finite step corresponds exactly to the genuine `step` (`Walker.lean`), field by
  field — symbols (the public update `+ 1`), heading and cell (`blankReplayStep_exitSide`: the exit side reads only
  the head row's symbol), visitedness (the DEPARTURE cell becomes visited; arriving does not mark) and the parities
  of every row's half-edges (both representatives of the crossed edge).
* `blankReplayTraj D t`: the trajectory from `blankReplayInit D`; `blankReplayAdvance` takes a step only while the
  head lies in `D` and otherwise retains the state unchanged, so after an exit no step is taken and no symbol is read
  (`blankReplayTraj_frozen`). `blankReplayTraj_represents`: while the head of the genuine blank walk stays in `D`
  before time t, the trajectory represents `W blank t` (induction on t).
* `blankReplay_reconstruct`: the full genuine symbol field, visited set and every counter parity at t are the
  decoded table contents — blank and false outside `D`, through the reviewed `before_departure`, and zero on edges
  with neither endpoint in `D`; a half-edge whose own cell is outside `D` is read through its other representative,
  by the genuine cross-consistency `run_crossConsistent`.
* `blankReplayFirstExit D n`: the least t < n at which the table's head is outside `D` (a bounded search on the
  trajectory; it inspects only head membership), characterised operationally and on the genuine walk.
* `blankReplayInspected D B`: the number of inspected times under the cap B — the inspected times are exactly
  0, …, `blankReplayInspected D B` − 1, namely the t ≤ B with the head of the genuine walk in `D` at every time
  s ≤ t (`blankReplayInspected_iff`); time B is inspected exactly when the head is in `D` up to B.

No hypothesis about authenticity, returns or records enters any definition: the operational inputs are the list and
the cap only.
-/

namespace TurmiteLean.Parity

attribute [local instance high] blankReplayMemDec

/-- Parity arithmetic: one more crossing flips the parity bit. -/
theorem blankReplay_succ_mod_two (n : Nat) (b : Bool) (h : n % 2 = b.toNat) : (n + 1) % 2 = (!b).toNat := by
  cases b
  · have h' : n % 2 = 0 := h
    show (n + 1) % 2 = 1
    omega
  · have h' : n % 2 = 1 := h
    show (n + 1) % 2 = 0
    omega

/-! ## The correspondence relation and the step -/

/-- **The finite state represents a walker state**: the same head cell and heading, and on every row of `D` the same
symbol, the same visited flag and the counter parity of each of the row's half-edges. -/
def BlankReplayRepresents {D : List Cell} (st : BlankReplayState D) (w : WalkerState) : Prop :=
  w.cell = st.cell ∧ w.heading = st.heading ∧ (∀ y : {x : Cell // x ∈ D}, w.symbols y.val = st.symbols y) ∧
    (∀ y : {x : Cell // x ∈ D}, w.visited y.val = st.visited y) ∧
    ∀ (y : {x : Cell // x ∈ D}) (d : Side), w.counters ⟨y.val, d⟩ % 2 = (st.parities y d).toNat

/-- The initial state represents the genuine walk at time zero (`W_zero_fields`). -/
theorem blankReplayInit_represents (D : List Cell) : BlankReplayRepresents (blankReplayInit D) (W blank 0) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := W_zero_fields blank
  refine ⟨h1, h2, fun y => ?_, fun y => ?_, fun y d => ?_⟩
  · rw [h4]
    rfl
  · rw [h3]
    rfl
  · rw [h5]
    rfl

/-- **The exit side reads only the head row**: from a represented state, the genuine exit side is the finite exit
side (the reviewed `exitSide_congr` in the table's terms). -/
theorem blankReplayStep_exitSide {D : List Cell} (st : BlankReplayState D) (w : WalkerState) (h : st.cell ∈ D)
    (hr : BlankReplayRepresents st w) : exitSide w = st.exitSide h := by
  show turn (rotorOf (w.symbols w.cell)) w.heading = turn (rotorOf (st.symbols ⟨st.cell, h⟩)) st.heading
  rw [hr.1, hr.2.1]
  exact congrArg (fun a => turn (rotorOf a) st.heading) (hr.2.2.1 ⟨st.cell, h⟩)

/-- **Step correspondence.** With the head in `D`, one finite step represents one genuine `step`: cell, heading,
symbols, visitedness (the departure row is marked, the arrival row is not) and the counter parity of every row's
half-edges, both representatives of the crossed physical edge included. -/
theorem blankReplayStep_represents {D : List Cell} (st : BlankReplayState D) (w : WalkerState) (h : st.cell ∈ D)
    (hr : BlankReplayRepresents st w) : BlankReplayRepresents (blankReplayStep st h) (step w) := by
  have hexit : exitSide w = st.exitSide h := blankReplayStep_exitSide st w h hr
  refine ⟨?_, hexit, fun y => ?_, fun y => ?_, fun y d => ?_⟩
  · show neighbour w.cell (exitSide w) = neighbour st.cell (st.exitSide h)
    rw [hr.1, hexit]
  · show (if y.val = w.cell then w.symbols y.val + 1 else w.symbols y.val) =
      (if y.val = st.cell then st.symbols y + 1 else st.symbols y)
    rw [hr.1, hr.2.2.1 y]
  · show (w.visited y.val || decide (y.val = w.cell)) = (st.visited y || decide (y.val = st.cell))
    rw [hr.1, hr.2.2.2.1 y]
  · show (w.counters ⟨y.val, d⟩ + if (⟨y.val, d⟩ : LatticeHalfEdge) = ⟨w.cell, exitSide w⟩ ∨
        (⟨y.val, d⟩ : LatticeHalfEdge) = cross ⟨w.cell, exitSide w⟩ then 1 else 0) % 2 =
      (if (y.val = st.cell ∧ d = st.exitSide h) ∨
          (y.val = neighbour st.cell (st.exitSide h) ∧ d = (st.exitSide h).opposite) then
        !(st.parities y d)
      else st.parities y d).toNat
    rw [hr.1, hexit]
    have hiff : ((⟨y.val, d⟩ : LatticeHalfEdge) = ⟨st.cell, st.exitSide h⟩ ∨
        (⟨y.val, d⟩ : LatticeHalfEdge) = cross ⟨st.cell, st.exitSide h⟩) ↔
        ((y.val = st.cell ∧ d = st.exitSide h) ∨
          (y.val = neighbour st.cell (st.exitSide h) ∧ d = (st.exitSide h).opposite)) := by
      rw [show cross (⟨st.cell, st.exitSide h⟩ : LatticeHalfEdge) =
          ⟨neighbour st.cell (st.exitSide h), (st.exitSide h).opposite⟩ from rfl,
        HalfEdge.mk.injEq, HalfEdge.mk.injEq]
    by_cases hc : (y.val = st.cell ∧ d = st.exitSide h) ∨
        (y.val = neighbour st.cell (st.exitSide h) ∧ d = (st.exitSide h).opposite)
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      exact blankReplay_succ_mod_two _ _ (hr.2.2.2.2 y d)
    · rw [ite_eq_right (fun h' => hc (hiff.mp h')), ite_eq_right hc, Nat.add_zero]
      exact hr.2.2.2.2 y d

/-! ## The trajectory, frozen after an exit -/

/-- One replay move: a finite step while the head lies in `D`; otherwise the state is retained unchanged (no step is
taken and no symbol is read outside `D`). -/
def blankReplayAdvance {D : List Cell} (st : BlankReplayState D) : BlankReplayState D :=
  if h : st.cell ∈ D then blankReplayStep st h else st

/-- **The replay trajectory** from the initial state. -/
def blankReplayTraj (D : List Cell) : Nat → BlankReplayState D
  | 0 => blankReplayInit D
  | t + 1 => blankReplayAdvance (blankReplayTraj D t)

theorem blankReplayAdvance_of_mem {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D) :
    blankReplayAdvance st = blankReplayStep st h := dite_eq_left h

theorem blankReplayAdvance_of_not_mem {D : List Cell} (st : BlankReplayState D) (h : st.cell ∉ D) :
    blankReplayAdvance st = st := dite_eq_right h

theorem blankReplayTraj_zero (D : List Cell) : blankReplayTraj D 0 = blankReplayInit D := rfl

theorem blankReplayTraj_succ (D : List Cell) (t : Nat) :
    blankReplayTraj D (t + 1) = blankReplayAdvance (blankReplayTraj D t) := rfl

theorem blankReplayTraj_succ_of_mem (D : List Cell) (t : Nat) (h : (blankReplayTraj D t).cell ∈ D) :
    blankReplayTraj D (t + 1) = blankReplayStep (blankReplayTraj D t) h :=
  blankReplayAdvance_of_mem _ h

theorem blankReplayTraj_succ_of_not_mem (D : List Cell) (t : Nat) (h : (blankReplayTraj D t).cell ∉ D) :
    blankReplayTraj D (t + 1) = blankReplayTraj D t :=
  blankReplayAdvance_of_not_mem _ h

/-- Every state of the trajectory is consistent. -/
theorem blankReplayTraj_consistent (D : List Cell) (t : Nat) : (blankReplayTraj D t).Consistent := by
  induction t with
  | zero => exact blankReplayInit_consistent D
  | succ t ih =>
    by_cases h : (blankReplayTraj D t).cell ∈ D
    · rw [blankReplayTraj_succ_of_mem D t h]
      exact blankReplayStep_consistent _ h ih
    · rw [blankReplayTraj_succ_of_not_mem D t h]
      exact ih

/-- **Frozen after an exit**: once the table's head is outside `D` the trajectory never changes again. -/
theorem blankReplayTraj_frozen (D : List Cell) (e : Nat) (he : (blankReplayTraj D e).cell ∉ D) :
    ∀ k : Nat, blankReplayTraj D (e + k) = blankReplayTraj D e := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show blankReplayAdvance (blankReplayTraj D (e + k)) = blankReplayTraj D e
    rw [ih]
    exact blankReplayAdvance_of_not_mem _ he

/-- The head of the table lies in `D` at time t (the only thing the stopping rule inspects). -/
def blankReplayInside (D : List Cell) (t : Nat) : Bool := decide ((blankReplayTraj D t).cell ∈ D)

theorem blankReplayInside_eq_true_iff (D : List Cell) (t : Nat) :
    blankReplayInside D t = true ↔ (blankReplayTraj D t).cell ∈ D := decide_eq_true_iff

theorem blankReplayInside_eq_false_iff (D : List Cell) (t : Nat) :
    blankReplayInside D t = false ↔ (blankReplayTraj D t).cell ∉ D := decide_eq_false_iff_not

/-! ## Correspondence to the genuine blank walk -/

/-- **Correspondence to `W blank t`, by induction**: while the genuine head stays in `D` before t, the replay
trajectory represents the genuine state at t. -/
theorem blankReplayTraj_represents (D : List Cell) (t : Nat) (hin : ∀ s : Nat, s < t → (W blank s).cell ∈ D) :
    BlankReplayRepresents (blankReplayTraj D t) (W blank t) := by
  induction t with
  | zero => exact blankReplayInit_represents D
  | succ t ih =>
    have ih' := ih (fun s hs => hin s (Nat.lt_succ_of_lt hs))
    have hmem : (blankReplayTraj D t).cell ∈ D := by
      rw [← ih'.1]
      exact hin t (Nat.lt_succ_self t)
    rw [blankReplayTraj_succ_of_mem D t hmem, W_succ]
    exact blankReplayStep_represents _ _ hmem ih'

theorem blankReplayTraj_cell (D : List Cell) (t : Nat) (hin : ∀ s : Nat, s < t → (W blank s).cell ∈ D) :
    (blankReplayTraj D t).cell = (W blank t).cell :=
  (blankReplayTraj_represents D t hin).1.symm

theorem blankReplayInside_iff (D : List Cell) (t : Nat) (hin : ∀ s : Nat, s < t → (W blank s).cell ∈ D) :
    blankReplayInside D t = true ↔ (W blank t).cell ∈ D := by
  rw [blankReplayInside_eq_true_iff, blankReplayTraj_cell D t hin]

/-- **The prefix transfer**: the replay's head stays in `D` before t exactly when the genuine head does. -/
theorem blankReplayInside_prefix_iff (D : List Cell) (t : Nat) :
    (∀ s : Nat, s < t → blankReplayInside D s = true) ↔ (∀ s : Nat, s < t → (W blank s).cell ∈ D) := by
  induction t with
  | zero =>
    exact ⟨fun _ s hs => absurd hs (Nat.not_lt_zero s), fun _ s hs => absurd hs (Nat.not_lt_zero s)⟩
  | succ t ih =>
    constructor
    · intro h
      have hW : ∀ s : Nat, s < t → (W blank s).cell ∈ D := ih.mp (fun s hs => h s (Nat.lt_succ_of_lt hs))
      intro s hs
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | heq
      · exact hW s hlt
      · rw [heq]
        exact (blankReplayInside_iff D t hW).mp (h t (Nat.lt_succ_self t))
    · intro hW
      have hW' : ∀ s : Nat, s < t → (W blank s).cell ∈ D := fun s hs => hW s (Nat.lt_succ_of_lt hs)
      intro s hs
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | heq
      · exact ih.mpr hW' s hlt
      · rw [heq]
        exact (blankReplayInside_iff D t hW').mpr (hW t (Nat.lt_succ_self t))

/-- **Reconstruction of the full genuine fields.** While the genuine head stays in `D` before t, the genuine symbol
field and visited set at t are the decoded table contents (blank and false outside `D`, by `before_departure`), and
every half-edge's counter parity is the decoded parity: a row entry when an endpoint cell lies in `D` (through the
genuine cross-consistency when only the other endpoint does), zero otherwise (`before_departure`). -/
theorem blankReplay_reconstruct (D : List Cell) (t : Nat) (hin : ∀ s : Nat, s < t → (W blank s).cell ∈ D) :
    (W blank t).symbols = blankReplaySymbols (blankReplayTraj D t) ∧
      (W blank t).visited = blankReplayVisited (blankReplayTraj D t) ∧
      ∀ p : LatticeHalfEdge, (W blank t).counters p % 2 = (blankReplayParity (blankReplayTraj D t) p).toNat := by
  have hr := blankReplayTraj_represents D t hin
  have hbd := before_departure blank t (· ∈ D) hin
  refine ⟨?_, ?_, ?_⟩
  · funext x
    by_cases hx : x ∈ D
    · rw [blankReplaySymbols_of_mem _ x hx]
      exact hr.2.2.1 ⟨x, hx⟩
    · rw [blankReplaySymbols_of_not_mem _ x hx]
      exact (hbd.1 x hx).2
  · funext x
    by_cases hx : x ∈ D
    · rw [blankReplayVisited_of_mem _ x hx]
      exact hr.2.2.2.1 ⟨x, hx⟩
    · rw [blankReplayVisited_of_not_mem _ x hx]
      exact (hbd.1 x hx).1
  · intro p
    by_cases hp : p.cell ∈ D
    · rw [blankReplayParity_of_mem _ p hp]
      exact hr.2.2.2.2 ⟨p.cell, hp⟩ p.side
    · by_cases hcp : (cross p).cell ∈ D
      · rw [blankReplayParity_of_cross_mem _ p hp hcp]
        have hcc : (W blank t).counters p = (W blank t).counters (cross p) :=
          (run_crossConsistent t (initial blank emptyVisited zeroCounters) (fun _ => rfl) p).symm
        rw [hcc]
        exact hr.2.2.2.2 ⟨(cross p).cell, hcp⟩ (cross p).side
      · rw [blankReplayParity_of_not_mem _ p hp hcp, hbd.2 p hp hcp]
        rfl

/-! ## First exit and the cap -/

/-- **The first exit**: the least t < n at which the table's head lies outside `D`, if any. A bounded search on the
trajectory that inspects only head membership. -/
def blankReplayFirstExit (D : List Cell) : Nat → Option Nat
  | 0 => none
  | n + 1 => (blankReplayFirstExit D n).elim (if blankReplayInside D n then none else some n) some

theorem blankReplayFirstExit_zero (D : List Cell) : blankReplayFirstExit D 0 = none := rfl

theorem blankReplayFirstExit_succ (D : List Cell) (n : Nat) :
    blankReplayFirstExit D (n + 1) =
      (blankReplayFirstExit D n).elim (if blankReplayInside D n then none else some n) some := rfl

theorem blankReplayFirstExit_succ_of_some (D : List Cell) (n e : Nat) (h : blankReplayFirstExit D n = some e) :
    blankReplayFirstExit D (n + 1) = some e :=
  congrArg (fun o => Option.elim o (if blankReplayInside D n then none else some n) some) h

theorem blankReplayFirstExit_succ_of_none (D : List Cell) (n : Nat) (h : blankReplayFirstExit D n = none) :
    blankReplayFirstExit D (n + 1) = if blankReplayInside D n then none else some n :=
  congrArg (fun o => Option.elim o (if blankReplayInside D n then none else some n) some) h

/-- No exit before n exactly when the table's head stays in `D` at every time before n. -/
theorem blankReplayFirstExit_none_iff (D : List Cell) (n : Nat) :
    blankReplayFirstExit D n = none ↔ ∀ s : Nat, s < n → blankReplayInside D s = true := by
  induction n with
  | zero => exact ⟨fun _ s hs => absurd hs (Nat.not_lt_zero s), fun _ => rfl⟩
  | succ n ih =>
    cases hn : blankReplayFirstExit D n with
    | some e =>
      rw [blankReplayFirstExit_succ_of_some D n e hn]
      constructor
      · intro h
        exact absurd h (fun h' => nomatch h')
      · intro h
        have h2 := ih.mpr (fun s hs => h s (Nat.lt_succ_of_lt hs))
        rw [hn] at h2
        exact absurd h2 (fun h' => nomatch h')
    | none =>
      rw [blankReplayFirstExit_succ_of_none D n hn]
      have hpre := ih.mp hn
      by_cases hin : blankReplayInside D n = true
      · rw [ite_eq_left hin]
        refine ⟨fun _ s hs => ?_, fun _ => rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | heq
        · exact hpre s hlt
        · rw [heq]
          exact hin
      · rw [ite_eq_right hin]
        constructor
        · intro h
          exact absurd h (fun h' => nomatch h')
        · intro h
          exact absurd (h n (Nat.lt_succ_self n)) hin

/-- The first exit before n is at e exactly when e < n, the table's head is outside `D` at e and inside before. -/
theorem blankReplayFirstExit_some_iff (D : List Cell) (n e : Nat) :
    blankReplayFirstExit D n = some e ↔
      e < n ∧ blankReplayInside D e = false ∧ ∀ s : Nat, s < e → blankReplayInside D s = true := by
  induction n generalizing e with
  | zero => exact ⟨fun h => absurd h (fun h' => nomatch h'), fun h => absurd h.1 (Nat.not_lt_zero e)⟩
  | succ n ih =>
    cases hn : blankReplayFirstExit D n with
    | some e₀ =>
      rw [blankReplayFirstExit_succ_of_some D n e₀ hn]
      obtain ⟨h0, h0f, h0p⟩ := (ih e₀).mp hn
      constructor
      · intro h
        have he : e₀ = e := Option.some.inj h
        subst he
        exact ⟨Nat.lt_succ_of_lt h0, h0f, h0p⟩
      · rintro ⟨_, hf, hp⟩
        rcases Nat.lt_trichotomy e₀ e with hlt | heq | hgt
        · exact absurd (hp e₀ hlt) (by rw [h0f]; exact Bool.false_ne_true)
        · rw [heq]
        · exact absurd (h0p e hgt) (by rw [hf]; exact Bool.false_ne_true)
    | none =>
      rw [blankReplayFirstExit_succ_of_none D n hn]
      have hpre := (blankReplayFirstExit_none_iff D n).mp hn
      by_cases hin : blankReplayInside D n = true
      · rw [ite_eq_left hin]
        constructor
        · intro h
          exact absurd h (fun h' => nomatch h')
        · rintro ⟨hlt, hf, _⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
          · exact absurd (hpre e hlt') (by rw [hf]; exact Bool.false_ne_true)
          · rw [heq] at hf
            exact absurd hin (by rw [hf]; exact Bool.false_ne_true)
      · rw [ite_eq_right hin]
        have hf : blankReplayInside D n = false := by
          cases hb : blankReplayInside D n with
          | false => rfl
          | true => exact absurd hb hin
        constructor
        · intro h
          have he : n = e := Option.some.inj h
          subst he
          exact ⟨Nat.lt_succ_self _, hf, hpre⟩
        · rintro ⟨hlt, hf', _⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
          · exact absurd (hpre e hlt') (by rw [hf']; exact Bool.false_ne_true)
          · rw [heq]

/-- No exit before n, on the genuine walk: its head stays in `D` at every time before n. -/
theorem blankReplayFirstExit_none_iff_W (D : List Cell) (n : Nat) :
    blankReplayFirstExit D n = none ↔ ∀ s : Nat, s < n → (W blank s).cell ∈ D :=
  (blankReplayFirstExit_none_iff D n).trans (blankReplayInside_prefix_iff D n)

/-- **First-exit stopping, on the genuine walk**: the first exit before n is at e exactly when e < n, the genuine
head is outside `D` at e and inside at every earlier time. -/
theorem blankReplayFirstExit_some_iff_W (D : List Cell) (n e : Nat) :
    blankReplayFirstExit D n = some e ↔
      e < n ∧ (W blank e).cell ∉ D ∧ ∀ s : Nat, s < e → (W blank s).cell ∈ D := by
  rw [blankReplayFirstExit_some_iff]
  constructor
  · rintro ⟨hlt, hf, hp⟩
    have hW := (blankReplayInside_prefix_iff D e).mp hp
    refine ⟨hlt, fun hm => ?_, hW⟩
    have h1 := (blankReplayInside_iff D e hW).mpr hm
    rw [hf] at h1
    exact Bool.false_ne_true h1
  · rintro ⟨hlt, hout, hW⟩
    refine ⟨hlt, ?_, (blankReplayInside_prefix_iff D e).mpr hW⟩
    cases hb : blankReplayInside D e with
    | false => rfl
    | true => exact absurd ((blankReplayInside_iff D e hW).mp hb) hout

/-- **An exit coinciding with the cap**, on the genuine walk: the first exit before B + 1 is at B exactly when the
genuine head is outside `D` at B and inside before. -/
theorem blankReplayFirstExit_eq_cap_iff_W (D : List Cell) (B : Nat) :
    blankReplayFirstExit D (B + 1) = some B ↔ (W blank B).cell ∉ D ∧ ∀ s : Nat, s < B → (W blank s).cell ∈ D := by
  rw [blankReplayFirstExit_some_iff_W]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_self B, h⟩⟩

/-- **The number of inspected times under the cap B**: the first exit e if it occurs at a time ≤ B, otherwise
B + 1. The inspected times are 0, …, `blankReplayInspected D B` − 1. -/
def blankReplayInspected (D : List Cell) (B : Nat) : Nat := (blankReplayFirstExit D (B + 1)).getD (B + 1)

theorem blankReplayInspected_of_some (D : List Cell) (B e : Nat) (h : blankReplayFirstExit D (B + 1) = some e) :
    blankReplayInspected D B = e :=
  congrArg (fun o => Option.getD o (B + 1)) h

theorem blankReplayInspected_of_none (D : List Cell) (B : Nat) (h : blankReplayFirstExit D (B + 1) = none) :
    blankReplayInspected D B = B + 1 :=
  congrArg (fun o => Option.getD o (B + 1)) h

theorem blankReplayInspected_le (D : List Cell) (B : Nat) : blankReplayInspected D B ≤ B + 1 := by
  cases h : blankReplayFirstExit D (B + 1) with
  | some e =>
    rw [blankReplayInspected_of_some D B e h]
    exact Nat.le_of_lt ((blankReplayFirstExit_some_iff D (B + 1) e).mp h).1
  | none =>
    rw [blankReplayInspected_of_none D B h]
    exact Nat.le_refl _

/-- **The inspected times, precisely**: t is inspected exactly when t ≤ B and the genuine head lies in `D` at every
time s ≤ t. In particular time B is inspected when the head is in `D` up to B (no off-by-one loss). -/
theorem blankReplayInspected_iff (D : List Cell) (B t : Nat) :
    t < blankReplayInspected D B ↔ t ≤ B ∧ ∀ s : Nat, s ≤ t → (W blank s).cell ∈ D := by
  cases h : blankReplayFirstExit D (B + 1) with
  | some e =>
    rw [blankReplayInspected_of_some D B e h]
    obtain ⟨hlt, hout, hW⟩ := (blankReplayFirstExit_some_iff_W D (B + 1) e).mp h
    constructor
    · intro ht
      exact ⟨by omega, fun s hs => hW s (by omega)⟩
    · rintro ⟨_, hall⟩
      apply Classical.byContradiction
      intro hnot
      exact hout (hall e (by omega))
  | none =>
    rw [blankReplayInspected_of_none D B h]
    have hW := (blankReplayFirstExit_none_iff_W D (B + 1)).mp h
    constructor
    · intro ht
      exact ⟨by omega, fun s hs => hW s (by omega)⟩
    · rintro ⟨htB, _⟩
      omega

end TurmiteLean.Parity
