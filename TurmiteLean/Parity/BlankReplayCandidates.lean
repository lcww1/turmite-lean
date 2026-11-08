import TurmiteLean.Parity.BlankReplayCorrespondence

/-!
# Finite-state blank replay, item 3: raw candidate snapshots, and the bounded run

Item 3 of the m6-blank-replay commission, with the run record of item 2.

* `blankReplayIsCandidate D st`: the head at the origin heading north, the decoded axis-edge parity one, and every
  row of `D` visited — a finite test on the table, with no return index.
* `blankReplayCandidates D n`: the RAW candidate snapshots at the times t < n, in chronological order, each carrying
  its replay time and the captured finite state: exact membership (`mem_blankReplayCandidates`), strictly increasing
  times (`blankReplayCandidates_pairwise`), uniqueness by time (`blankReplayCandidates_unique`).
* Correctness at a time t before which the genuine head stays in `D`: a candidate is an origin encounter heading
  north with axis bit one (`blankReplayCandidate_atOrigin`, `blankReplayCandidate_axis`), and "every row visited"
  means the FULL genuine visited set at t is exactly `D` (`blankReplayCandidate_visited_eq`, through
  `before_departure`). The odd return index is DERIVED in the proof (`blankReplayCandidate_odd_return`, through the
  reviewed `blank_odd_return_iff_axis`): it is never supplied to, nor searched by, the replay.
* Time zero is never a candidate (`blankReplayInit_not_candidate`: the initial axis parity is false, whether or not
  the origin lies in `D`); semantically an odd index is positive (`returnTime_pos_iff`). The empty domain: every
  state over `[]` fails the axis test, the first exit is at time 0 and nothing is inspected.
* `blankReplayRunWith D B`: the bounded run — the cap B, the number of inspected times, the terminal time and state,
  the explicit exit reason (`BlankExitReason.leftDomain` at the first exit, `BlankExitReason.capReached` when the
  head stays in `D` through B) and the raw candidates of the inspected prefix. The boundary equations
  (`blankReplayRun_leftDomain`, `blankReplayRun_capReached`, `blankReplayRun_exit_at_cap`): an exit state is retained
  with its time and is not inspected; at the cap, time B IS inspected.

This is raw candidate generation. No candidate is compared with any record (no stored record occurs here), no
criterion is applied and no compatibility is claimed.
-/

namespace TurmiteLean.Parity

/-! ## The candidate test and the raw candidate list -/

/-- **The raw candidate test** on a finite state: head at the origin heading north, decoded axis-edge parity one,
every row of `D` visited. No return index is involved. -/
def blankReplayIsCandidate (D : List Cell) (st : BlankReplayState D) : Bool :=
  decide (st.cell = (0, 0)) && decide (st.heading = Side.north) && blankReplayParity st axisEdge &&
    blankReplayAllVisited st

theorem blankReplayIsCandidate_iff (D : List Cell) (st : BlankReplayState D) :
    blankReplayIsCandidate D st = true ↔
      st.cell = (0, 0) ∧ st.heading = Side.north ∧ blankReplayParity st axisEdge = true ∧
        ∀ y : {x : Cell // x ∈ D}, st.visited y = true := by
  show (decide (st.cell = (0, 0)) && decide (st.heading = Side.north) && blankReplayParity st axisEdge &&
    blankReplayAllVisited st) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    blankReplayAllVisited_iff]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

/-- **The raw candidate snapshots** at the times t < n, in chronological order: each carries its replay time and the
captured finite state. -/
def blankReplayCandidates (D : List Cell) (n : Nat) : List (Nat × BlankReplayState D) :=
  ((List.range n).filter (fun t => blankReplayIsCandidate D (blankReplayTraj D t))).map
    (fun t => (t, blankReplayTraj D t))

/-- **Exact membership** over the prefix of times below n. -/
theorem mem_blankReplayCandidates (D : List Cell) (n t : Nat) (st : BlankReplayState D) :
    (t, st) ∈ blankReplayCandidates D n ↔
      t < n ∧ blankReplayIsCandidate D (blankReplayTraj D t) = true ∧ st = blankReplayTraj D t := by
  show (t, st) ∈ List.map (fun t => (t, blankReplayTraj D t))
    (List.filter (fun t => blankReplayIsCandidate D (blankReplayTraj D t)) (List.range n)) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨t', ht', heq⟩
    rw [List.mem_filter, List.mem_range] at ht'
    rw [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨ht'.1, ht'.2, rfl⟩
  · rintro ⟨ht, hc, rfl⟩
    refine ⟨t, ?_, rfl⟩
    rw [List.mem_filter, List.mem_range]
    exact ⟨ht, hc⟩

/-- **Chronological order**: the candidate times are strictly increasing. -/
theorem blankReplayCandidates_pairwise (D : List Cell) (n : Nat) :
    (blankReplayCandidates D n).Pairwise (fun a b => a.1 < b.1) :=
  List.pairwise_map.mpr (List.pairwise_lt_range.sublist List.filter_sublist)

/-- The candidate times are distinct. -/
theorem blankReplayCandidates_times_nodup (D : List Cell) (n : Nat) :
    ((blankReplayCandidates D n).map Prod.fst).Nodup :=
  List.pairwise_map.mpr ((blankReplayCandidates_pairwise D n).imp (fun h => Nat.ne_of_lt h))

/-- **Uniqueness by time**: two candidates with the same time carry the same state. -/
theorem blankReplayCandidates_unique (D : List Cell) (n t : Nat) (st st' : BlankReplayState D)
    (h1 : (t, st) ∈ blankReplayCandidates D n) (h2 : (t, st') ∈ blankReplayCandidates D n) : st = st' :=
  ((mem_blankReplayCandidates D n t st).mp h1).2.2.trans ((mem_blankReplayCandidates D n t st').mp h2).2.2.symm

/-- The candidate times are the times below n that pass the test. -/
theorem blankReplayCandidates_map_fst (D : List Cell) (n : Nat) :
    (blankReplayCandidates D n).map Prod.fst =
      (List.range n).filter (fun t => blankReplayIsCandidate D (blankReplayTraj D t)) := by
  show List.map Prod.fst (List.map (fun t => (t, blankReplayTraj D t))
    (List.filter (fun t => blankReplayIsCandidate D (blankReplayTraj D t)) (List.range n))) = _
  rw [List.map_map]
  exact List.map_id' _

/-! ## Correctness of a candidate before the exit -/

/-- A candidate is an origin encounter heading north. -/
theorem blankReplayCandidate_atOrigin (D : List Cell) (t : Nat) (hin : ∀ s : Nat, s < t → (W blank s).cell ∈ D)
    (hc : blankReplayIsCandidate D (blankReplayTraj D t) = true) : AtOrigin (W blank t) := by
  have hr := blankReplayTraj_represents D t hin
  obtain ⟨h1, h2, _, _⟩ := (blankReplayIsCandidate_iff D _).mp hc
  exact ⟨hr.1.trans h1, hr.2.1.trans h2⟩

/-- A candidate has genuine axis-edge counter parity one. -/
theorem blankReplayCandidate_axis (D : List Cell) (t : Nat) (hin : ∀ s : Nat, s < t → (W blank s).cell ∈ D)
    (hc : blankReplayIsCandidate D (blankReplayTraj D t) = true) : (W blank t).counters axisEdge % 2 = 1 := by
  have hrec := blankReplay_reconstruct D t hin
  obtain ⟨_, _, h3, _⟩ := (blankReplayIsCandidate_iff D _).mp hc
  rw [hrec.2.2 axisEdge, h3]
  rfl

/-- **Every row visited means the full genuine visited set is exactly `D`**: no cell outside `D` is visited before
the exit (`before_departure`, inside `blankReplay_reconstruct`). -/
theorem blankReplayCandidate_visited_eq (D : List Cell) (t : Nat) (hin : ∀ s : Nat, s < t → (W blank s).cell ∈ D)
    (hc : blankReplayIsCandidate D (blankReplayTraj D t) = true) :
    ∀ x : Cell, (W blank t).visited x = true ↔ x ∈ D := by
  intro x
  have hrec := blankReplay_reconstruct D t hin
  obtain ⟨_, _, _, h4⟩ := (blankReplayIsCandidate_iff D _).mp hc
  rw [hrec.2.1]
  constructor
  · intro hv
    by_cases hx : x ∈ D
    · exact hx
    · rw [blankReplayVisited_of_not_mem _ x hx] at hv
      exact absurd hv Bool.false_ne_true
  · intro hx
    rw [blankReplayVisited_of_mem _ x hx]
    exact h4 ⟨x, hx⟩

/-- **Derived odd-return recognition.** A candidate time is an odd blank return with visited set exactly `D`. The
index is derived HERE, in the proof, through the reviewed `blank_odd_return_iff_axis`; it is never supplied to, nor
searched by, the replay. -/
theorem blankReplayCandidate_odd_return (D : List Cell) (t : Nat)
    (hin : ∀ s : Nat, s < t → (W blank s).cell ∈ D) (hc : blankReplayIsCandidate D (blankReplayTraj D t) = true) :
    ∃ i : Nat, i % 2 = 1 ∧ t = returnTime blank blank_blockAligned.finiteRotorSupport i ∧
      ∀ x : Cell, (W blank t).visited x = true ↔ x ∈ D := by
  obtain ⟨i, hi, ht⟩ := (blank_odd_return_iff_axis t).mp
    ⟨blankReplayCandidate_atOrigin D t hin hc, blankReplayCandidate_axis D t hin hc⟩
  exact ⟨i, hi, ht, blankReplayCandidate_visited_eq D t hin hc⟩

/-- **The candidate test, semantically**: before the exit, a time passes the finite test exactly when it is an
origin encounter heading north with axis bit one and full genuine visited set `D`. -/
theorem blankReplayIsCandidate_iff_W (D : List Cell) (t : Nat) (hin : ∀ s : Nat, s < t → (W blank s).cell ∈ D) :
    blankReplayIsCandidate D (blankReplayTraj D t) = true ↔
      AtOrigin (W blank t) ∧ (W blank t).counters axisEdge % 2 = 1 ∧
        ∀ x : Cell, (W blank t).visited x = true ↔ x ∈ D := by
  constructor
  · intro hc
    exact ⟨blankReplayCandidate_atOrigin D t hin hc, blankReplayCandidate_axis D t hin hc,
      blankReplayCandidate_visited_eq D t hin hc⟩
  · rintro ⟨hat, hax, hvis⟩
    have hr := blankReplayTraj_represents D t hin
    have hrec := blankReplay_reconstruct D t hin
    apply (blankReplayIsCandidate_iff D _).mpr
    refine ⟨hr.1.symm.trans hat.1, hr.2.1.symm.trans hat.2, ?_, fun y => ?_⟩
    · have h1 : (blankReplayParity (blankReplayTraj D t) axisEdge).toNat = 1 :=
        (hrec.2.2 axisEdge).symm.trans hax
      cases hb : blankReplayParity (blankReplayTraj D t) axisEdge with
      | true => rfl
      | false =>
        rw [hb] at h1
        exact absurd h1 (by decide)
    · rw [← hr.2.2.2.1 y]
      exact (hvis y.val).mpr y.property

/-! ## Time zero and the empty domain -/

/-- **Time zero is never a candidate**: the initial axis parity is false (whether or not the origin lies in `D`).
Semantically an odd index is positive, and so is its return time (`returnTime_pos_iff`). -/
theorem blankReplayInit_not_candidate (D : List Cell) : blankReplayIsCandidate D (blankReplayInit D) = false := by
  cases h : blankReplayIsCandidate D (blankReplayInit D) with
  | false => rfl
  | true =>
    have hax := ((blankReplayIsCandidate_iff D _).mp h).2.2.1
    rw [blankReplayInit_axis] at hax
    exact absurd hax Bool.false_ne_true

/-- Every candidate time is positive. -/
theorem blankReplayCandidates_time_pos (D : List Cell) (n t : Nat) (st : BlankReplayState D)
    (h : (t, st) ∈ blankReplayCandidates D n) : 0 < t := by
  obtain ⟨_, hc, _⟩ := (mem_blankReplayCandidates D n t st).mp h
  cases t with
  | zero =>
    rw [blankReplayTraj_zero, blankReplayInit_not_candidate] at hc
    exact absurd hc Bool.false_ne_true
  | succ t => exact Nat.succ_pos t

/-- Over the empty domain no state passes the test: the axis edge decodes to false on the empty table. -/
theorem blankReplayIsCandidate_nil (st : BlankReplayState []) : blankReplayIsCandidate [] st = false := by
  cases h : blankReplayIsCandidate [] st with
  | false => rfl
  | true =>
    have hax := ((blankReplayIsCandidate_iff [] st).mp h).2.2.1
    rw [blankReplayParity_of_not_mem st axisEdge List.not_mem_nil List.not_mem_nil] at hax
    exact absurd hax Bool.false_ne_true

/-- Over the empty domain the trajectory is frozen at the initial state: the origin is not in `[]`. -/
theorem blankReplayTraj_nil (t : Nat) : blankReplayTraj [] t = blankReplayInit [] := by
  induction t with
  | zero => exact blankReplayTraj_zero []
  | succ t ih =>
    rw [blankReplayTraj_succ, ih]
    exact blankReplayAdvance_of_not_mem _ List.not_mem_nil

/-- **The empty domain**: the first exit is at time 0 (the origin is not in `[]`). -/
theorem blankReplayFirstExit_nil (B : Nat) : blankReplayFirstExit [] (B + 1) = some 0 :=
  (blankReplayFirstExit_some_iff [] (B + 1) 0).mpr
    ⟨Nat.succ_pos B, (blankReplayInside_eq_false_iff [] 0).mpr List.not_mem_nil,
      fun s hs => absurd hs (Nat.not_lt_zero s)⟩

/-- Over the empty domain nothing is inspected. -/
theorem blankReplayInspected_nil (B : Nat) : blankReplayInspected [] B = 0 :=
  blankReplayInspected_of_some [] B 0 (blankReplayFirstExit_nil B)

/-- Over the empty domain there is no candidate, at any length of prefix. -/
theorem blankReplayCandidates_nil (n : Nat) : blankReplayCandidates [] n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨t, st⟩ hm
  obtain ⟨_, hc, _⟩ := (mem_blankReplayCandidates [] n t st).mp hm
  rw [blankReplayIsCandidate_nil] at hc
  exact Bool.false_ne_true hc

/-! ## The bounded run -/

/-- The explicit exit reason of a bounded run. -/
inductive BlankExitReason where
  /-- The head left the domain: the replay stopped at the first exit, before any further move or lookup there. -/
  | leftDomain
  /-- The head stayed in the domain through the cap. -/
  | capReached

/-- **A bounded run**: the cap, the number of inspected times (the inspected times are 0, …, `inspected` − 1), the
terminal time and state, the exit reason and the raw candidates of the inspected prefix. -/
structure BlankReplayRun (D : List Cell) where
  /-- The cap. -/
  bound : Nat
  /-- The number of inspected times. -/
  inspected : Nat
  /-- The terminal time: the first exit, or the cap. -/
  time : Nat
  /-- The terminal finite state. -/
  state : BlankReplayState D
  /-- The exit reason. -/
  reason : BlankExitReason
  /-- The raw candidate snapshots of the inspected prefix, in chronological order. -/
  candidates : List (Nat × BlankReplayState D)

/-- **The bounded replay run over `D` with cap `B`.** Its inputs are the list and the cap only. -/
def blankReplayRunWith (D : List Cell) (B : Nat) : BlankReplayRun D where
  bound := B
  inspected := blankReplayInspected D B
  time := (blankReplayFirstExit D (B + 1)).getD B
  state := blankReplayTraj D ((blankReplayFirstExit D (B + 1)).getD B)
  reason := (blankReplayFirstExit D (B + 1)).elim BlankExitReason.capReached (fun _ => BlankExitReason.leftDomain)
  candidates := blankReplayCandidates D (blankReplayInspected D B)

theorem blankReplayRun_bound (D : List Cell) (B : Nat) : (blankReplayRunWith D B).bound = B := rfl

/-- **The boundary equations at an exit.** The first exit at e ≤ B: the exit state is retained with its time e, the
reason is `leftDomain`, exactly the times below e are inspected (the exit time itself is not), and the table's head
is outside `D` there — no step is taken from it and no symbol is read there. -/
theorem blankReplayRun_leftDomain (D : List Cell) (B e : Nat) (he : blankReplayFirstExit D (B + 1) = some e) :
    (blankReplayRunWith D B).time = e ∧ (blankReplayRunWith D B).inspected = e ∧
      (blankReplayRunWith D B).reason = BlankExitReason.leftDomain ∧
      (blankReplayRunWith D B).state = blankReplayTraj D e ∧
      (blankReplayRunWith D B).candidates = blankReplayCandidates D e ∧ (blankReplayTraj D e).cell ∉ D := by
  have hins : blankReplayInspected D B = e := blankReplayInspected_of_some D B e he
  refine ⟨congrArg (fun o => Option.getD o B) he, hins,
    congrArg (fun o => Option.elim o BlankExitReason.capReached (fun _ => BlankExitReason.leftDomain)) he,
    congrArg (fun o => blankReplayTraj D (Option.getD o B)) he, congrArg (blankReplayCandidates D) hins, ?_⟩
  exact (blankReplayInside_eq_false_iff D e).mp ((blankReplayFirstExit_some_iff D (B + 1) e).mp he).2.1

/-- **The boundary equations at the cap.** No exit up to B: the terminal time is B, the reason is `capReached`, the
times 0, …, B are inspected — time B INCLUDED — and the table's head is in `D` at B. -/
theorem blankReplayRun_capReached (D : List Cell) (B : Nat) (hn : blankReplayFirstExit D (B + 1) = none) :
    (blankReplayRunWith D B).time = B ∧ (blankReplayRunWith D B).inspected = B + 1 ∧
      (blankReplayRunWith D B).reason = BlankExitReason.capReached ∧
      (blankReplayRunWith D B).state = blankReplayTraj D B ∧
      (blankReplayRunWith D B).candidates = blankReplayCandidates D (B + 1) ∧ (blankReplayTraj D B).cell ∈ D := by
  have hins : blankReplayInspected D B = B + 1 := blankReplayInspected_of_none D B hn
  refine ⟨congrArg (fun o => Option.getD o B) hn, hins,
    congrArg (fun o => Option.elim o BlankExitReason.capReached (fun _ => BlankExitReason.leftDomain)) hn,
    congrArg (fun o => blankReplayTraj D (Option.getD o B)) hn, congrArg (blankReplayCandidates D) hins, ?_⟩
  exact (blankReplayInside_eq_true_iff D B).mp
    ((blankReplayFirstExit_none_iff D (B + 1)).mp hn B (Nat.lt_succ_self B))

theorem blankReplayRun_time_le (D : List Cell) (B : Nat) : (blankReplayRunWith D B).time ≤ B := by
  cases h : blankReplayFirstExit D (B + 1) with
  | some e =>
    rw [(blankReplayRun_leftDomain D B e h).1]
    exact Nat.le_of_lt_succ ((blankReplayFirstExit_some_iff D (B + 1) e).mp h).1
  | none =>
    rw [(blankReplayRun_capReached D B h).1]
    exact Nat.le_refl B

theorem blankReplayRun_inspected_le (D : List Cell) (B : Nat) : (blankReplayRunWith D B).inspected ≤ B + 1 :=
  blankReplayInspected_le D B

/-- **The inspected times of the run**: t is inspected exactly when t ≤ B and the genuine head lies in `D` at every
time s ≤ t. -/
theorem blankReplayRun_inspected_iff (D : List Cell) (B t : Nat) :
    t < (blankReplayRunWith D B).inspected ↔ t ≤ B ∧ ∀ s : Nat, s ≤ t → (W blank s).cell ∈ D :=
  blankReplayInspected_iff D B t

/-- **An exit coinciding with the cap is an exit**: the state at B is outside `D`, is not inspected, and is retained
as the terminal state (W-form of the hypothesis: `blankReplayFirstExit_eq_cap_iff_W`). -/
theorem blankReplayRun_exit_at_cap (D : List Cell) (B : Nat) (he : blankReplayFirstExit D (B + 1) = some B) :
    (blankReplayRunWith D B).reason = BlankExitReason.leftDomain ∧ (blankReplayRunWith D B).inspected = B ∧
      (blankReplayRunWith D B).time = B := by
  obtain ⟨ht, hi, hr, _, _, _⟩ := blankReplayRun_leftDomain D B B he
  exact ⟨hr, hi, ht⟩

/-- The terminal state, at an exit or at the cap, represents the genuine state at the terminal time. -/
theorem blankReplayRun_state_represents (D : List Cell) (B : Nat) :
    BlankReplayRepresents (blankReplayRunWith D B).state (W blank (blankReplayRunWith D B).time) := by
  cases he : blankReplayFirstExit D (B + 1) with
  | some e =>
    obtain ⟨ht, _, _, hs, _, _⟩ := blankReplayRun_leftDomain D B e he
    rw [hs, ht]
    exact blankReplayTraj_represents D e ((blankReplayFirstExit_some_iff_W D (B + 1) e).mp he).2.2
  | none =>
    obtain ⟨ht, _, _, hs, _, _⟩ := blankReplayRun_capReached D B he
    rw [hs, ht]
    exact blankReplayTraj_represents D B
      (fun s hs' => (blankReplayFirstExit_none_iff_W D (B + 1)).mp he s (Nat.lt_succ_of_lt hs'))

/-- **Exact membership over the inspected prefix** of the run. -/
theorem mem_blankReplayRunWith_candidates (D : List Cell) (B t : Nat) (st : BlankReplayState D) :
    (t, st) ∈ (blankReplayRunWith D B).candidates ↔
      t < (blankReplayRunWith D B).inspected ∧ blankReplayIsCandidate D (blankReplayTraj D t) = true ∧
        st = blankReplayTraj D t :=
  mem_blankReplayCandidates D _ t st

/-- An exit coinciding with the cap, in candidate terms: the candidates are those below B, none at time B. -/
theorem blankReplayRun_candidates_exit_at_cap (D : List Cell) (B : Nat)
    (he : blankReplayFirstExit D (B + 1) = some B) :
    (blankReplayRunWith D B).candidates = blankReplayCandidates D B ∧
      ∀ st : BlankReplayState D, (B, st) ∉ (blankReplayRunWith D B).candidates := by
  obtain ⟨_, hins, _, _, hc, _⟩ := blankReplayRun_leftDomain D B B he
  refine ⟨hc, fun st hm => ?_⟩
  have hlt := ((mem_blankReplayRunWith_candidates D B B st).mp hm).1
  rw [hins] at hlt
  exact Nat.lt_irrefl B hlt

/-- The cap with the head inside through B, in candidate terms: time B is inspected, so the state at B is a candidate
exactly when it passes the test. -/
theorem blankReplayRun_candidates_cap (D : List Cell) (B : Nat) (hn : blankReplayFirstExit D (B + 1) = none) :
    (blankReplayRunWith D B).candidates = blankReplayCandidates D (B + 1) ∧
      ∀ st : BlankReplayState D, (B, st) ∈ (blankReplayRunWith D B).candidates ↔
        blankReplayIsCandidate D (blankReplayTraj D B) = true ∧ st = blankReplayTraj D B := by
  obtain ⟨_, hins, _, _, hc, _⟩ := blankReplayRun_capReached D B hn
  refine ⟨hc, fun st => ?_⟩
  rw [mem_blankReplayRunWith_candidates, hins]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_self B, h⟩⟩

/-- **The empty domain, run form**: exit at time 0, reason `leftDomain`, no candidate. -/
theorem blankReplayRunWith_nil (B : Nat) :
    (blankReplayRunWith [] B).time = 0 ∧ (blankReplayRunWith [] B).reason = BlankExitReason.leftDomain ∧
      (blankReplayRunWith [] B).candidates = [] := by
  obtain ⟨ht, _, hr, _, hc, _⟩ := blankReplayRun_leftDomain [] B 0 (blankReplayFirstExit_nil B)
  exact ⟨ht, hr, hc.trans (blankReplayCandidates_nil 0)⟩

end TurmiteLean.Parity
