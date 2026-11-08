import TurmiteLean.Parity.BlankReplayCandidates

/-!
# Finite-state blank replay, item 4: the reviewed bound and representative coverage

Item 4 of the m6-blank-replay commission.

* `blankReplay D₀`: the public wrapper. Its ONLY input is the finite domain list `D₀`; it removes duplicates
  (`dedupCells`), sets m := |dedupCells D₀| and the cap B := `projectedStateBound m` = m · 2 ^ (7m + 2), computed
  internally from m alone (`blankReplay_bound`, `blankReplay_bound_eq`), and runs `blankReplayRunWith`.
* `blankReplay_covers`: for every odd blank return T_j whose visited set is `D₀`, the reviewed
  `bounded_representative` gives a representative odd return T_{j'} ≤ B with the same full symbol field, visited set
  and crossing parity at every half-edge; the head stays in `D₀` up to T_{j'} (`head_in_domain_upto_return`, from the
  reviewed `head_visited_upto_return`), so T_{j'} is inspected and the first-exit stop cannot omit it; T_{j'} passes the
  raw test, and its captured state decodes to the return's full fields and labels. The bound is about the
  REPRESENTATIVE: no hypothesis or conclusion bounds T_j or j (`blankReplayCandidate_time_le_bound` bounds a
  candidate's own time).
* `blankReplay_exit_excludes`, `blankReplay_pending_arrival_excluded`, `no_positive_return_without_origin`: after
  the first exit — the exit state itself included — no positive return has visited set `D₀` (the reviewed
  `departure_excludes_returns` and `pending_arrival_excluded`); the pending arrival outside `D₀` is not inspected and
  is not an admissible candidate. An exit at time 0 happens exactly when the origin is not in `D₀`
  (`blankReplay_exit_zero_iff`), and then no positive return has visited set `D₀`.
* `blankReplay_candidate_sound_general`: every generated snapshot is an actual odd blank return with visited set
  `D₀`, decoding to its full fields and labels (the index derived in the proof).
* `blankReplay_congr`, `blankReplay_candidates_congr`: member-equivalent domain lists (different orderings, repeated
  entries) give the same bound, inspected count, terminal time, exit reason and candidate times, and the same
  DECODED contents at every inspected time and at every candidate — equality of the differently indexed tables is
  not claimed.

The audit's reading M2 is adopted for this R-specific construction: the blank start and the public step rule are
constants of the internally constructed replay. This does not change the frozen M6 interface, and it does not
assert a class-independent recovery rule.
-/

namespace TurmiteLean.Parity

/-! ## The public wrapper -/

/-- **The public replay.** Its only input is the finite domain list `D₀`: duplicates are removed internally, and the
cap is the reviewed bound `projectedStateBound m`, m the length of the duplicate-free list, computed here from m
alone. No history, return index, certificate, crossing label, record, oracle or history-dependent budget is an input.
The audit's reading M2 is adopted for this construction (the blank start and the public step rule as constants);
it does not change the frozen M6 interface and asserts no class-independent recovery rule. -/
def blankReplay (D₀ : List Cell) : BlankReplayRun (dedupCells D₀) :=
  blankReplayRunWith (dedupCells D₀) (projectedStateBound (dedupCells D₀).length)

theorem blankReplay_eq (D₀ : List Cell) :
    blankReplay D₀ = blankReplayRunWith (dedupCells D₀) (projectedStateBound (dedupCells D₀).length) := rfl

/-- The cap is the reviewed bound of the duplicate-free domain's length. -/
theorem blankReplay_bound (D₀ : List Cell) :
    (blankReplay D₀).bound = projectedStateBound (dedupCells D₀).length := rfl

/-- The cap, literally: m · 2 ^ (7m + 2). -/
theorem blankReplay_bound_eq (D₀ : List Cell) :
    (blankReplay D₀).bound = (dedupCells D₀).length * 2 ^ (7 * (dedupCells D₀).length + 2) := rfl

/-- **Exact membership** of the public replay's candidates, on the genuine walk. -/
theorem mem_blankReplay_candidates (D₀ : List Cell) (t : Nat) (st : BlankReplayState (dedupCells D₀)) :
    (t, st) ∈ (blankReplay D₀).candidates ↔
      t ≤ (blankReplay D₀).bound ∧ (∀ s : Nat, s ≤ t → (W blank s).cell ∈ D₀) ∧
        blankReplayIsCandidate (dedupCells D₀) (blankReplayTraj (dedupCells D₀) t) = true ∧
        st = blankReplayTraj (dedupCells D₀) t := by
  rw [blankReplay_eq, mem_blankReplayRunWith_candidates, blankReplayRun_inspected_iff]
  constructor
  · rintro ⟨⟨htB, hW⟩, hc, hst⟩
    exact ⟨htB, fun s hs => (mem_dedupCells D₀ _).mp (hW s hs), hc, hst⟩
  · rintro ⟨htB, hW, hc, hst⟩
    exact ⟨⟨htB, fun s hs => (mem_dedupCells D₀ _).mpr (hW s hs)⟩, hc, hst⟩

/-- A candidate's own time is at most the cap. This bounds the CANDIDATE, not any return given as input. -/
theorem blankReplayCandidate_time_le_bound (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) : c.1 ≤ (blankReplay D₀).bound :=
  ((mem_blankReplay_candidates D₀ c.1 c.2).mp hc).1

/-! ## Representative coverage -/

/-- **The head stays in the domain through a positive return whose visited set is the domain** (the reviewed
`head_visited_upto_return`). -/
theorem head_in_domain_upto_return (D : List Cell) (j : Nat)
    (hpos : 0 < returnTime blank blank_blockAligned.finiteRotorSupport j)
    (hD : ∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔ x ∈ D) :
    ∀ s : Nat, s ≤ returnTime blank blank_blockAligned.finiteRotorSupport j → (W blank s).cell ∈ D :=
  fun s hs => (hD _).mp (head_visited_upto_return blank blank_blockAligned j hpos s hs)

/-- **Representative coverage.** For every odd blank return T_j whose visited set is `D₀`, the generated list holds
a candidate at a representative odd return T_{j'} with the same full symbol field, the same full visited set and the
same crossing-parity label at every half-edge (the reviewed `bounded_representative`); the candidate's captured state
decodes to exactly these fields and labels. The bound concerns the representative only: nothing here bounds T_j or
j. -/
theorem blankReplay_covers (D₀ : List Cell) (j : Nat) (hj : j % 2 = 1)
    (hD : ∀ x : Cell,
      (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔ x ∈ D₀) :
    ∃ c ∈ (blankReplay D₀).candidates, ∃ j' : Nat, j' % 2 = 1 ∧
      c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j' ∧
      (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).symbols =
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols ∧
      (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).visited =
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited ∧
      (∀ p : LatticeHalfEdge, historyParity blank blank_blockAligned j' p = historyParity blank blank_blockAligned j p) ∧
      blankReplaySymbols c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols ∧
      blankReplayVisited c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited ∧
      ∀ p : LatticeHalfEdge, (blankReplayParity c.2 p).toNat = (historyParity blank blank_blockAligned j p).val := by
  have hD' : ∀ x : Cell,
      (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔
        x ∈ dedupCells D₀ :=
    fun x => (hD x).trans (mem_dedupCells D₀ x).symm
  obtain ⟨j', hbound, hpar, hsym, hvis, hlab⟩ := bounded_representative j (dedupCells D₀) hD'
  have hj' : j' % 2 = 1 := hpar.trans hj
  have hle : returnTime blank blank_blockAligned.finiteRotorSupport j' ≤
      projectedStateBound (dedupCells D₀).length := Nat.le_of_lt_succ hbound
  have hpos : 0 < returnTime blank blank_blockAligned.finiteRotorSupport j' :=
    (returnTime_pos_iff blank blank_blockAligned.finiteRotorSupport j').mpr (by omega)
  have hDj' : ∀ x : Cell,
      (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).visited x = true ↔
        x ∈ dedupCells D₀ := by
    intro x
    rw [hvis]
    exact hD' x
  have hin := head_in_domain_upto_return (dedupCells D₀) j' hpos hDj'
  have hprefix : ∀ s : Nat, s < returnTime blank blank_blockAligned.finiteRotorSupport j' →
      (W blank s).cell ∈ dedupCells D₀ := fun s hs => hin s (Nat.le_of_lt hs)
  have hcand : blankReplayIsCandidate (dedupCells D₀)
      (blankReplayTraj (dedupCells D₀) (returnTime blank blank_blockAligned.finiteRotorSupport j')) = true :=
    (blankReplayIsCandidate_iff_W (dedupCells D₀) _ hprefix).mpr
      ⟨atOrigin_W_returnTime blank blank_blockAligned j',
        ((odd_return_iff_axis blank blank_blockAligned _).mpr ⟨j', hj', rfl⟩).2, hDj'⟩
  have hmem : (returnTime blank blank_blockAligned.finiteRotorSupport j',
      blankReplayTraj (dedupCells D₀) (returnTime blank blank_blockAligned.finiteRotorSupport j')) ∈
      (blankReplay D₀).candidates := by
    rw [blankReplay_eq, mem_blankReplayRunWith_candidates, blankReplayRun_inspected_iff]
    exact ⟨⟨hle, hin⟩, hcand, rfl⟩
  obtain ⟨hrs, hrv, hrc⟩ := blankReplay_reconstruct (dedupCells D₀) _ hprefix
  exact ⟨_, hmem, j', hj', rfl, hsym, hvis, hlab, hrs.symm.trans hsym, hrv.symm.trans hvis,
    fun p => (hrc p).symm.trans (congrArg Fin.val (hlab p))⟩

/-! ## Departure exclusion at the exit and after -/

/-- **After the first exit no positive return has visited set `D₀`** — at the exit time itself (the pending
arrival) or at any later time (the reviewed `departure_excludes_returns`). -/
theorem blankReplay_exit_excludes (D₀ : List Cell) (e : Nat)
    (he : blankReplayFirstExit (dedupCells D₀) ((blankReplay D₀).bound + 1) = some e) :
    ∀ i : Nat, e ≤ returnTime blank blank_blockAligned.finiteRotorSupport i →
      0 < returnTime blank blank_blockAligned.finiteRotorSupport i →
      ¬ ∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).visited x = true ↔ x ∈ D₀ := by
  intro i hle hpos hD
  have hout : ¬ (W blank e).cell ∈ dedupCells D₀ := ((blankReplayFirstExit_some_iff_W _ _ e).mp he).2.1
  exact departure_excludes_returns blank blank_blockAligned (· ∈ dedupCells D₀) e hout i hle hpos
    (fun x => (hD x).trans (mem_dedupCells D₀ x).symm)

/-- **The pending arrival is not an admissible candidate**: at a positive exit time the genuine state is not an
origin encounter with visited set `D₀` (the reviewed `pending_arrival_excluded`); the run does not inspect it. -/
theorem blankReplay_pending_arrival_excluded (D₀ : List Cell) (e : Nat)
    (he : blankReplayFirstExit (dedupCells D₀) ((blankReplay D₀).bound + 1) = some e) (hpos : 0 < e) :
    ¬ (AtOrigin (W blank e) ∧ ∀ x : Cell, (W blank e).visited x = true ↔ x ∈ D₀) := by
  rintro ⟨hat, hD⟩
  have hout : ¬ (W blank e).cell ∈ dedupCells D₀ := ((blankReplayFirstExit_some_iff_W _ _ e).mp he).2.1
  exact pending_arrival_excluded blank (· ∈ dedupCells D₀) e hout hpos
    ⟨hat, fun x => (hD x).trans (mem_dedupCells D₀ x).symm⟩

/-- No positive return has visited set `D₀` when the origin is not in `D₀`. -/
theorem no_positive_return_without_origin (D₀ : List Cell) (h0 : (0, 0) ∉ D₀) (i : Nat)
    (hpos : 0 < returnTime blank blank_blockAligned.finiteRotorSupport i) :
    ¬ ∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).visited x = true ↔ x ∈ D₀ := by
  intro hD
  have hi : 0 < i := (returnTime_pos_iff blank blank_blockAligned.finiteRotorSupport i).mp hpos
  exact h0 ((hD (0, 0)).mp
    ((origin_visited_returnTime_iff blank blank_blockAligned.finiteRotorSupport i).mpr hi))

/-- **The exit at time 0** happens exactly when the origin is not in `D₀`. -/
theorem blankReplay_exit_zero_iff (D₀ : List Cell) :
    blankReplayFirstExit (dedupCells D₀) ((blankReplay D₀).bound + 1) = some 0 ↔ (0, 0) ∉ D₀ := by
  rw [blankReplayFirstExit_some_iff_W]
  constructor
  · rintro ⟨_, hout, _⟩ h0
    apply hout
    rw [(W_zero_fields blank).1]
    exact (mem_dedupCells D₀ (0, 0)).mpr h0
  · intro h0
    refine ⟨Nat.succ_pos _, fun hm => h0 ?_, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
    rw [(W_zero_fields blank).1] at hm
    exact (mem_dedupCells D₀ (0, 0)).mp hm

/-! ## Soundness -/

/-- **Soundness, for any domain list.** Every generated raw snapshot is an actual odd blank return with visited set
`D₀`, and its captured state decodes to that return's full symbol field, visited set and crossing labels. The index
is derived in the proof; compatibility with any record is NOT claimed. -/
theorem blankReplay_candidate_sound_general (D₀ : List Cell) :
    ∀ c ∈ (blankReplay D₀).candidates, ∃ j : Nat, j % 2 = 1 ∧
      c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (∀ x : Cell,
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔ x ∈ D₀) ∧
      blankReplaySymbols c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols ∧
      blankReplayVisited c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited ∧
      ∀ p : LatticeHalfEdge, (blankReplayParity c.2 p).toNat = (historyParity blank blank_blockAligned j p).val := by
  rintro ⟨t, st⟩ hc
  obtain ⟨_, hW, hcand, hst⟩ := (mem_blankReplay_candidates D₀ t st).mp hc
  subst hst
  have hprefix : ∀ s : Nat, s < t → (W blank s).cell ∈ dedupCells D₀ :=
    fun s hs => (mem_dedupCells D₀ _).mpr (hW s (Nat.le_of_lt hs))
  obtain ⟨j, hj, ht, hvis⟩ := blankReplayCandidate_odd_return (dedupCells D₀) t hprefix hcand
  obtain ⟨hrs, hrv, hrc⟩ := blankReplay_reconstruct (dedupCells D₀) t hprefix
  subst ht
  exact ⟨j, hj, rfl, fun x => (hvis x).trans (mem_dedupCells D₀ x), hrs.symm, hrv.symm, fun p => (hrc p).symm⟩

/-! ## Order invariance -/

/-- Member-equivalent domains have the same first exit. -/
theorem blankReplayFirstExit_congr (D D' : List Cell) (h : ∀ x : Cell, x ∈ D ↔ x ∈ D') (n : Nat) :
    blankReplayFirstExit D n = blankReplayFirstExit D' n := by
  cases hD : blankReplayFirstExit D n with
  | some e =>
    obtain ⟨hlt, hout, hW⟩ := (blankReplayFirstExit_some_iff_W D n e).mp hD
    exact ((blankReplayFirstExit_some_iff_W D' n e).mpr
      ⟨hlt, fun hm => hout ((h _).mpr hm), fun s hs => (h _).mp (hW s hs)⟩).symm
  | none =>
    have hW := (blankReplayFirstExit_none_iff_W D n).mp hD
    exact ((blankReplayFirstExit_none_iff_W D' n).mpr (fun s hs => (h _).mp (hW s hs))).symm

/-- Equal parity bits from equal `toNat` values. -/
theorem blankReplay_toNat_inj (a b : Bool) (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

/-- **Order invariance.** Member-equivalent domain lists — reorderings, repeated entries — give the same cap, the
same inspected count, terminal time and exit reason, the same candidate times, and at every inspected time the same
DECODED symbol field, visited set and parities; equality of the differently indexed tables is not claimed. -/
theorem blankReplay_congr (D₀ D₀' : List Cell) (h : ∀ x : Cell, x ∈ D₀ ↔ x ∈ D₀') :
    (blankReplay D₀).bound = (blankReplay D₀').bound ∧
      (blankReplay D₀).inspected = (blankReplay D₀').inspected ∧
      (blankReplay D₀).time = (blankReplay D₀').time ∧
      (blankReplay D₀).reason = (blankReplay D₀').reason ∧
      (blankReplay D₀).candidates.map Prod.fst = (blankReplay D₀').candidates.map Prod.fst ∧
      ∀ t : Nat, t < (blankReplay D₀).inspected →
        blankReplaySymbols (blankReplayTraj (dedupCells D₀) t) =
            blankReplaySymbols (blankReplayTraj (dedupCells D₀') t) ∧
          blankReplayVisited (blankReplayTraj (dedupCells D₀) t) =
            blankReplayVisited (blankReplayTraj (dedupCells D₀') t) ∧
          ∀ p : LatticeHalfEdge, blankReplayParity (blankReplayTraj (dedupCells D₀) t) p =
            blankReplayParity (blankReplayTraj (dedupCells D₀') t) p := by
  have hmem : ∀ x : Cell, x ∈ dedupCells D₀ ↔ x ∈ dedupCells D₀' :=
    fun x => (mem_dedupCells D₀ x).trans ((h x).trans (mem_dedupCells D₀' x).symm)
  have hlen : (dedupCells D₀).length = (dedupCells D₀').length :=
    Nat.le_antisymm ((dedupCells_nodup D₀).length_le_of_subset (fun x hx => (hmem x).mp hx))
      ((dedupCells_nodup D₀').length_le_of_subset (fun x hx => (hmem x).mpr hx))
  have hB : (blankReplay D₀).bound = (blankReplay D₀').bound := by
    rw [blankReplay_bound, blankReplay_bound, hlen]
  have hFE : blankReplayFirstExit (dedupCells D₀) ((blankReplay D₀).bound + 1) =
      blankReplayFirstExit (dedupCells D₀') ((blankReplay D₀').bound + 1) := by
    rw [hB]
    exact blankReplayFirstExit_congr _ _ hmem _
  have hI : (blankReplay D₀).inspected = (blankReplay D₀').inspected := by
    show (blankReplayFirstExit (dedupCells D₀) ((blankReplay D₀).bound + 1)).getD ((blankReplay D₀).bound + 1) =
      (blankReplayFirstExit (dedupCells D₀') ((blankReplay D₀').bound + 1)).getD ((blankReplay D₀').bound + 1)
    rw [hFE, hB]
  have hTm : (blankReplay D₀).time = (blankReplay D₀').time := by
    show (blankReplayFirstExit (dedupCells D₀) ((blankReplay D₀).bound + 1)).getD (blankReplay D₀).bound =
      (blankReplayFirstExit (dedupCells D₀') ((blankReplay D₀').bound + 1)).getD (blankReplay D₀').bound
    rw [hFE, hB]
  have hR : (blankReplay D₀).reason = (blankReplay D₀').reason := by
    show (blankReplayFirstExit (dedupCells D₀) ((blankReplay D₀).bound + 1)).elim BlankExitReason.capReached
        (fun _ => BlankExitReason.leftDomain) =
      (blankReplayFirstExit (dedupCells D₀') ((blankReplay D₀').bound + 1)).elim BlankExitReason.capReached
        (fun _ => BlankExitReason.leftDomain)
    rw [hFE]
  have hpre : ∀ t : Nat, t < (blankReplay D₀).inspected →
      (∀ s : Nat, s < t → (W blank s).cell ∈ dedupCells D₀) ∧
        (∀ s : Nat, s < t → (W blank s).cell ∈ dedupCells D₀') := by
    intro t ht
    rw [blankReplay_eq, blankReplayRun_inspected_iff] at ht
    exact ⟨fun s hs => ht.2 s (Nat.le_of_lt hs), fun s hs => (hmem _).mp (ht.2 s (Nat.le_of_lt hs))⟩
  have hT : (blankReplay D₀).candidates.map Prod.fst = (blankReplay D₀').candidates.map Prod.fst := by
    show (blankReplayCandidates (dedupCells D₀) (blankReplay D₀).inspected).map Prod.fst =
      (blankReplayCandidates (dedupCells D₀') (blankReplay D₀').inspected).map Prod.fst
    rw [blankReplayCandidates_map_fst, blankReplayCandidates_map_fst, ← hI]
    apply List.filter_congr
    intro t ht
    obtain ⟨hp, hp'⟩ := hpre t (List.mem_range.mp ht)
    apply Bool.eq_iff_iff.mpr
    rw [blankReplayIsCandidate_iff_W _ t hp, blankReplayIsCandidate_iff_W _ t hp']
    constructor
    · rintro ⟨ha, hb, hc⟩
      exact ⟨ha, hb, fun x => (hc x).trans (hmem x)⟩
    · rintro ⟨ha, hb, hc⟩
      exact ⟨ha, hb, fun x => (hc x).trans (hmem x).symm⟩
  refine ⟨hB, hI, hTm, hR, hT, fun t ht => ?_⟩
  obtain ⟨hp, hp'⟩ := hpre t ht
  obtain ⟨hs1, hv1, hc1⟩ := blankReplay_reconstruct _ t hp
  obtain ⟨hs2, hv2, hc2⟩ := blankReplay_reconstruct _ t hp'
  exact ⟨hs1.symm.trans hs2, hv1.symm.trans hv2,
    fun p => blankReplay_toNat_inj _ _ ((hc1 p).symm.trans (hc2 p))⟩

/-- **Order invariance, candidate by candidate**: every candidate of one ordering has a candidate of the other at the
same time with the same decoded symbol field, visited set and parities. -/
theorem blankReplay_candidates_congr (D₀ D₀' : List Cell) (h : ∀ x : Cell, x ∈ D₀ ↔ x ∈ D₀') :
    ∀ c ∈ (blankReplay D₀).candidates, ∃ c' ∈ (blankReplay D₀').candidates, c'.1 = c.1 ∧
      blankReplaySymbols c'.2 = blankReplaySymbols c.2 ∧ blankReplayVisited c'.2 = blankReplayVisited c.2 ∧
      ∀ p : LatticeHalfEdge, blankReplayParity c'.2 p = blankReplayParity c.2 p := by
  rintro ⟨t, st⟩ hc
  obtain ⟨htB, hW, hcand, hst⟩ := (mem_blankReplay_candidates D₀ t st).mp hc
  subst hst
  have hB : (blankReplay D₀).bound = (blankReplay D₀').bound := (blankReplay_congr D₀ D₀' h).1
  have hW' : ∀ s : Nat, s ≤ t → (W blank s).cell ∈ D₀' := fun s hs => (h _).mp (hW s hs)
  have hp : ∀ s : Nat, s < t → (W blank s).cell ∈ dedupCells D₀ :=
    fun s hs => (mem_dedupCells D₀ _).mpr (hW s (Nat.le_of_lt hs))
  have hp' : ∀ s : Nat, s < t → (W blank s).cell ∈ dedupCells D₀' :=
    fun s hs => (mem_dedupCells D₀' _).mpr (hW' s (Nat.le_of_lt hs))
  have hcand' : blankReplayIsCandidate (dedupCells D₀') (blankReplayTraj (dedupCells D₀') t) = true := by
    obtain ⟨ha, hb, hv⟩ := (blankReplayIsCandidate_iff_W _ t hp).mp hcand
    exact (blankReplayIsCandidate_iff_W _ t hp').mpr
      ⟨ha, hb, fun x => (hv x).trans ((mem_dedupCells D₀ x).trans ((h x).trans (mem_dedupCells D₀' x).symm))⟩
  have hmem' : (t, blankReplayTraj (dedupCells D₀') t) ∈ (blankReplay D₀').candidates :=
    (mem_blankReplay_candidates D₀' t _).mpr ⟨by rw [← hB]; exact htB, hW', hcand', rfl⟩
  obtain ⟨hs1, hv1, hc1⟩ := blankReplay_reconstruct _ t hp
  obtain ⟨hs2, hv2, hc2⟩ := blankReplay_reconstruct _ t hp'
  exact ⟨_, hmem', rfl, hs2.symm.trans hs1, hv2.symm.trans hv1,
    fun p => blankReplay_toNat_inj _ _ ((hc2 p).symm.trans (hc1 p))⟩

end TurmiteLean.Parity
