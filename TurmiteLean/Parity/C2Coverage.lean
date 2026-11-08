import TurmiteLean.Parity.C2PopulationFuel
import TurmiteLean.Parity.C2Correctness

/-!
# The C2 population, part 4: exact acceptance and representative coverage

Item 5 of the m6-c2-population commission.

The input is authentic at the blank return i (`RealisesArcs R blank i`, with correct original-domain rotor and
visitedness oracles at i) and the observer has completed (`(exploration R ov fuel).queue = []`); the population is
the public composition's at the same fuel. Its outcomes are first rewritten through `observation_of_complete`, so
that the candidates are those of the reviewed blank replay on the exploration's positive list and each outcome is
`c2Compare` of the captured observation — the reviewed `c2Observe` by definition, to which `c2_compatibility` applies.

* `c2Survey_candidate_compatibility`, `c2Survey_receipt_compatibility`, `c2Survey_position_compatibility`: every
  definitive candidate receipt has ONE derived odd return index j, identified by its captured time T_j; at that j,
  acceptance is equivalent to the full reviewed compatibility package (`RealisesArcs R blank j`, rotor-oracle
  correctness and visitedness-oracle correctness at j on R's original domains) and rejection to its negation, through
  the reviewed `c2_compatibility` and the candidate's actual complete geometry; candidate realisation, Π-domain
  equality and compatibility are never assumed.
* `c2Survey_acceptedPositions_iff`: under readiness, the accepted positions are exactly the compatible generated
  candidates.
* `c2Survey_covers_compatible`: under readiness, EVERY compatible odd return j, however late (beyond the bounded
  search prefix), has an accepted generated REPRESENTATIVE (the reviewed `blankReplay_covers_compatible`), whose index
  j' is identified through its captured time, with j's full symbol field and visited set; the crossing-label
  correspondence is carried through as a semantic conclusion, with no label-reading operation. This is representative
  coverage, NOT an enumeration of every compatible return index.
* `c2Survey_accepted_nonempty`: for an authentic ODD input (the oddness premise explicit) the accepted positions are
  not empty (the reviewed `blankReplay_covers_input`); nothing is claimed for an even input or an arbitrary record.
* `c2Survey_eventually_covers`: eventual readiness and representative coverage together.

These theorems are CONDITIONAL ON INPUT AUTHENTICITY: neither readiness nor acceptance is an authenticity test, and
for an inauthentic record the population is still produced and nothing is claimed about it. The indices i, j and j'
appear in theorem statements only, never as inputs of an operational definition.

Scope. The adopted M2 construction and the M1 reading (individual pointwise stored-field or domain reads, all inside
the reviewed boundary `c2ReadsOf`, reused unchanged) are continued within their recorded scope. U1 remains
unresolved: this is a mathematical operational model, not a claim of executable stored-record access. Everything is
symbolic: no concrete trajectory or candidate is evaluated, and no synthetic witness, Golly run, extraction,
empirical validation, push, amendment of earlier commits or Addendum 4 work is involved. The correctness theorems are
conditional on input authenticity: neither readiness nor acceptance is an authenticity test. The coverage theorem is
representative coverage, not an enumeration of every compatible return index, and nonemptiness is claimed only for
an authentic ODD input. Not done here: no candidate labels, no Λ, no procedure P, no achievement (c), no
determination or non-determination assertion on R, no parity recovery, no residual elimination and no empirical
execution.
-/

namespace TurmiteLean.Parity

/-! ## The outcomes of a completed public composition -/

/-- On a completed exploration the outcomes of the public composition are the comparisons, against the captured
observation, of the candidates generated on the exploration's positive list. -/
theorem c2Survey_outcomes (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    (c2Survey R o ov fuel).outcomes = (blankReplay (exploration R ov fuel).positives).candidates.map
      (fun c => c2Compare R (observation R o ov fuel) (tableOfSnapshot c.2) fuel) := by
  show (c2Population R (observation R o ov fuel) fuel).outcomes = _
  rw [observation_of_complete R o ov fuel hc]
  exact c2Population_outcomes_of_completed R _ _ _ fuel

/-- One outcome per generated candidate. -/
theorem c2Survey_outcomes_length (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    (c2Survey R o ov fuel).outcomes.length = (blankReplay (exploration R ov fuel).positives).candidates.length :=
  (congrArg List.length (c2Survey_outcomes R o ov fuel hc)).trans (List.length_map _)

/-- **The n-th outcome is the comparison of the n-th generated candidate** against the captured observation. -/
theorem c2Survey_outcome_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) (n : Nat)
    (h : n < (blankReplay (exploration R ov fuel).positives).candidates.length) :
    (c2Survey R o ov fuel).outcomes[n]'(by rw [c2Survey_outcomes_length R o ov fuel hc]; exact h) =
      c2Compare R (observation R o ov fuel)
        (tableOfSnapshot ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).2) fuel :=
  (List.getElem_of_eq (c2Survey_outcomes R o ov fuel hc) _).trans (List.getElem_map _)

/-! ## Per-receipt compatibility -/

/-- **Every definitive candidate receipt has one derived odd return index j, identified by its captured time**; at
that j, acceptance is equivalent to the full reviewed compatibility package and rejection to its negation (the
reviewed `c2_compatibility`, with the candidate's actual complete geometry obtained from definiteness). Conditional on
input authenticity; candidate realisation, Π-domain equality and compatibility are never assumed. -/
theorem c2Survey_candidate_compatibility (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (c : Nat × BlankReplayState (dedupCells (exploration R ov fuel).positives))
    (hcm : c ∈ (blankReplay (exploration R ov fuel).positives).candidates)
    (hdef : (c2Compare R (observation R o ov fuel) (tableOfSnapshot c.2) fuel).IsAccepted ∨
      (c2Compare R (observation R o ov fuel) (tableOfSnapshot c.2) fuel).IsRejected) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (∀ x : Cell, visitedIter j blank emptyVisited x = true ↔ x ∈ (exploration R ov fuel).positives) ∧
      visitedIter j blank emptyVisited = visitedIter i blank emptyVisited ∧
      ((c2Compare R (observation R o ov fuel) (tableOfSnapshot c.2) fuel).IsAccepted ↔
        (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
          VisOracleCorrect blank blank_blockAligned j R.erase ov)) ∧
      ((c2Compare R (observation R o ov fuel) (tableOfSnapshot c.2) fuel).IsRejected ↔
        ¬ (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
          VisOracleCorrect blank blank_blockAligned j R.erase ov)) := by
  obtain ⟨_, r₁, F₁, r₂, sites, rs, pi, hp⟩ := (c2Compare_definitive_iff R _ _ fuel).mp hdef
  obtain ⟨j, hj, ht, hE, hV, hacc, hrej, _⟩ :=
    c2_compatibility i R o ov fuel hR ho hov hc c hcm fuel r₁ F₁ r₂ sites rs pi hp
  exact ⟨j, hj, ht, hE, hV, hacc, hrej⟩

/-- The explicit dependent transport of one generated candidate along equal domain lists: the same captured time
and the same decoded table. -/
theorem c2_candidate_transport {A B : List Cell} (hAB : A = B) (c : Nat × BlankReplayState (dedupCells A))
    (hc : c ∈ (blankReplay A).candidates) :
    ∃ c' ∈ (blankReplay B).candidates, c'.1 = c.1 ∧ tableOfSnapshot c'.2 = tableOfSnapshot c.2 := by
  subst hAB
  exact ⟨c, hc, rfl, rfl⟩

/-- **Every definitive candidate RECEIPT has one derived odd return index j, identified by its captured time**: for a
receipt of the completed public composition whose comparison is definitive, the receipt's own candidate time is T_j
for one odd j at which acceptance is the full compatibility package and rejection its negation. The receipts are
indexed by the observation's own positive list; the transport to the exploration's list is explicit
(`observation_positives_state`, `c2_candidate_transport`). -/
theorem c2Survey_receipt_compatibility (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (r : C2Receipt (observation R o ov fuel).state.positives) (hr : r ∈ c2Receipts R (observation R o ov fuel) fuel)
    (hdef : r.outcome.IsAccepted ∨ r.outcome.IsRejected) :
    ∃ j : Nat, j % 2 = 1 ∧ r.candidate.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (r.outcome.IsAccepted ↔ (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
        VisOracleCorrect blank blank_blockAligned j R.erase ov)) ∧
      (r.outcome.IsRejected ↔ ¬ (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
        VisOracleCorrect blank blank_blockAligned j R.erase ov)) := by
  obtain ⟨hcand, hout⟩ := (mem_c2Receipts R (observation R o ov fuel) fuel r).mp hr
  obtain ⟨c, hcm, htime, htab⟩ := c2_candidate_transport (observation_positives_state R o ov fuel) r.candidate hcand
  have hoc : r.outcome = c2Compare R (observation R o ov fuel) (tableOfSnapshot c.2) fuel := by
    rw [htab]
    exact hout
  rw [hoc] at hdef ⊢
  obtain ⟨j, hj, ht, _, _, hacc, hrej⟩ := c2Survey_candidate_compatibility i R o ov fuel hR ho hov hc c hcm hdef
  exact ⟨j, hj, htime.symm.trans ht, hacc, hrej⟩

/-- **Per-receipt compatibility, positionally**: the definitive outcome at position n is the comparison of the n-th
generated candidate, whose captured time is T_j for one derived odd j; acceptance there is the full compatibility
package at j and rejection its negation. -/
theorem c2Survey_position_compatibility (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (n : Nat) (hn : n < (c2Survey R o ov fuel).outcomes.length)
    (hdef : ((c2Survey R o ov fuel).outcomes[n]'hn).IsAccepted ∨ ((c2Survey R o ov fuel).outcomes[n]'hn).IsRejected) :
    ∃ h : n < (blankReplay (exploration R ov fuel).positives).candidates.length, ∃ j : Nat, j % 2 = 1 ∧
      ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).1 =
        returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (∀ x : Cell, visitedIter j blank emptyVisited x = true ↔ x ∈ (exploration R ov fuel).positives) ∧
      visitedIter j blank emptyVisited = visitedIter i blank emptyVisited ∧
      (((c2Survey R o ov fuel).outcomes[n]'hn).IsAccepted ↔
        (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
          VisOracleCorrect blank blank_blockAligned j R.erase ov)) ∧
      (((c2Survey R o ov fuel).outcomes[n]'hn).IsRejected ↔
        ¬ (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
          VisOracleCorrect blank blank_blockAligned j R.erase ov)) := by
  have hn' : n < (blankReplay (exploration R ov fuel).positives).candidates.length := by
    rw [← c2Survey_outcomes_length R o ov fuel hc]
    exact hn
  have heq := c2Survey_outcome_eq R o ov fuel hc n hn'
  rw [heq] at hdef ⊢
  obtain ⟨j, hj, ht, hE, hV, hacc, hrej⟩ :=
    c2Survey_candidate_compatibility i R o ov fuel hR ho hov hc _ (List.getElem_mem hn') hdef
  exact ⟨hn', j, hj, ht, hE, hV, hacc, hrej⟩

/-! ## The accepted positions under readiness -/

/-- **The accepted positions are exactly the compatible generated candidates** (under readiness, every comparison is
definitive): n is accepted iff it is a candidate position whose captured time is T_j for an odd j at which the full
compatibility package holds. Conditional on input authenticity; neither readiness nor acceptance is an authenticity
test. -/
theorem c2Survey_acceptedPositions_iff (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (hready : (c2Survey R o ov fuel).ready = true) (n : Nat) :
    n ∈ (c2Survey R o ov fuel).acceptedPositions ↔
      ∃ h : n < (blankReplay (exploration R ov fuel).positives).candidates.length, ∃ j : Nat, j % 2 = 1 ∧
        ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).1 =
          returnTime blank blank_blockAligned.finiteRotorSupport j ∧
        RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
        VisOracleCorrect blank blank_blockAligned j R.erase ov := by
  have hdefs := ((c2Population_ready_iff R (observation R o ov fuel) fuel).mp hready).2
  have hlen := c2Survey_outcomes_length R o ov fuel hc
  constructor
  · intro hmem
    obtain ⟨m, hm, hnm, hacc⟩ := (mem_c2AcceptedPositions 0 (c2Survey R o ov fuel).outcomes n).mp hmem
    rw [Nat.zero_add] at hnm
    rw [hnm]
    obtain ⟨h', j, hj, ht, _, _, hiff, _⟩ :=
      c2Survey_position_compatibility i R o ov fuel hR ho hov hc m hm (hdefs _ (List.getElem_mem hm))
    exact ⟨h', j, hj, ht, hiff.mp hacc⟩
  · rintro ⟨h', j, hj, ht, hpkg⟩
    have hm : n < (c2Survey R o ov fuel).outcomes.length := by
      rw [hlen]
      exact h'
    obtain ⟨_, j', _, ht', _, _, hiff, _⟩ :=
      c2Survey_position_compatibility i R o ov fuel hR ho hov hc n hm (hdefs _ (List.getElem_mem hm))
    have e : j = j' := returnTime_inj blank blank_blockAligned.finiteRotorSupport (ht.symm.trans ht')
    subst e
    exact (mem_c2AcceptedPositions 0 (c2Survey R o ov fuel).outcomes n).mpr
      ⟨n, hm, (Nat.zero_add n).symm, hiff.mpr hpkg⟩

/-! ## Representative coverage beyond the bounded search prefix -/

/-- **Representative coverage** (NOT an enumeration of compatible return indices): under readiness, for EVERY
compatible odd return j — however late — some accepted position's generated candidate represents it: its captured
time is T_{j'} for an odd j' (identified through that time) at which the full compatibility package holds, the
crossing labels at every half-edge agree with j's (a semantic conclusion carried through from the reviewed theorem;
no label is read), and its finite state decodes to j's full symbol field and visited set. Nothing is claimed about
which indices occur as candidate times, or about j' = j. Conditional on input authenticity. -/
theorem c2Survey_covers_compatible (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (hready : (c2Survey R o ov fuel).ready = true) (j : Nat) (hj : j % 2 = 1) (hRj : RealisesArcs R blank j)
    (hoj : RotorOracleCorrect blank blank_blockAligned j R o)
    (hovj : VisOracleCorrect blank blank_blockAligned j R.erase ov) :
    ∃ n, ∃ h : n < (blankReplay (exploration R ov fuel).positives).candidates.length,
      n ∈ (c2Survey R o ov fuel).acceptedPositions ∧ ∃ j' : Nat, j' % 2 = 1 ∧
        ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).1 =
          returnTime blank blank_blockAligned.finiteRotorSupport j' ∧
        RealisesArcs R blank j' ∧ RotorOracleCorrect blank blank_blockAligned j' R o ∧
        VisOracleCorrect blank blank_blockAligned j' R.erase ov ∧
        (∀ p : LatticeHalfEdge,
          historyParity blank blank_blockAligned j' p = historyParity blank blank_blockAligned j p) ∧
        blankReplaySymbols ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).2 =
          (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols ∧
        blankReplayVisited ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).2 =
          (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited ∧
        ∀ p : LatticeHalfEdge, (blankReplayParity ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).2
          p).toNat = (historyParity blank blank_blockAligned j p).val := by
  obtain ⟨c, hcm, j', hj', ht, hRj', hoj', hovj', hlab, hs, hv, hp⟩ :=
    blankReplay_covers_compatible j R o ov fuel hc hj hRj hoj hovj
  obtain ⟨n, hn, hcn⟩ := List.mem_iff_getElem.mp hcm
  have ht' : ((blankReplay (exploration R ov fuel).positives).candidates[n]'hn).1 =
      returnTime blank blank_blockAligned.finiteRotorSupport j' := by
    rw [hcn]
    exact ht
  refine ⟨n, hn, ?_, j', hj', ht', hRj', hoj', hovj', hlab, ?_, ?_, ?_⟩
  · exact (c2Survey_acceptedPositions_iff i R o ov fuel hR ho hov hc hready n).mpr
      ⟨hn, j', hj', ht', hRj', hoj', hovj'⟩
  · rw [hcn]
    exact hs
  · rw [hcn]
    exact hv
  · rw [hcn]
    exact hp

/-! ## Nonemptiness for an authentic odd input -/

/-- **Nonemptiness for an authentic ODD input** (the oddness premise is explicit; nothing is claimed for an even
input or for an arbitrary record): under readiness the input's own return is represented by an accepted generated
candidate (the reviewed `blankReplay_covers_input`), so the accepted positions are not empty. -/
theorem c2Survey_accepted_nonempty (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hi : i % 2 = 1) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (hready : (c2Survey R o ov fuel).ready = true) : (c2Survey R o ov fuel).acceptedPositions ≠ [] := by
  obtain ⟨c, hcm, j', hj', ht, hRj', hoj', hovj', _⟩ := blankReplay_covers_input i R o ov fuel hi hR ho hov hc
  obtain ⟨n, hn, hcn⟩ := List.mem_iff_getElem.mp hcm
  have ht' : ((blankReplay (exploration R ov fuel).positives).candidates[n]'hn).1 =
      returnTime blank blank_blockAligned.finiteRotorSupport j' := by
    rw [hcn]
    exact ht
  exact List.ne_nil_of_mem ((c2Survey_acceptedPositions_iff i R o ov fuel hR ho hov hc hready n).mpr
    ⟨hn, j', hj', ht', hRj', hoj', hovj'⟩)

/-! ## Eventually: readiness and representative coverage together -/

/-- **Eventual readiness with representative coverage**: at an authentic input, beyond some fuel (an existential
witness of the proof) the exploration is complete, the public composition is ready, and every compatible odd return
has an accepted generated representative identified through its captured time. -/
theorem c2Survey_eventually_covers (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) :
    ∃ N, ∀ fuel, N ≤ fuel → (exploration R ov fuel).queue = [] ∧ (c2Survey R o ov fuel).ready = true ∧
      ∀ j : Nat, j % 2 = 1 → RealisesArcs R blank j → RotorOracleCorrect blank blank_blockAligned j R o →
        VisOracleCorrect blank blank_blockAligned j R.erase ov →
        ∃ n, ∃ h : n < (blankReplay (exploration R ov fuel).positives).candidates.length,
          n ∈ (c2Survey R o ov fuel).acceptedPositions ∧ ∃ j' : Nat, j' % 2 = 1 ∧
            ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).1 =
              returnTime blank blank_blockAligned.finiteRotorSupport j' ∧
            RealisesArcs R blank j' ∧ RotorOracleCorrect blank blank_blockAligned j' R o ∧
            VisOracleCorrect blank blank_blockAligned j' R.erase ov := by
  obtain ⟨N₀, hc₀⟩ := exploration_terminates blank blank_blockAligned i R ov hR hov
  obtain ⟨N₁, hN₁⟩ := c2Survey_eventually_ready i R o ov hR hov
  refine ⟨max N₀ N₁, fun fuel hf => ?_⟩
  have hc : (exploration R ov fuel).queue = [] := by
    rw [exploration_stable R ov N₀ hc₀ fuel (Nat.le_trans (Nat.le_max_left N₀ N₁) hf)]
    exact hc₀
  have hready : (c2Survey R o ov fuel).ready = true := (hN₁ fuel (Nat.le_trans (Nat.le_max_right N₀ N₁) hf)).1
  refine ⟨hc, hready, fun j hj hRj hoj hovj => ?_⟩
  obtain ⟨n, h, hmem, j', hj', ht, hRj', hoj', hovj', _⟩ :=
    c2Survey_covers_compatible i R o ov fuel hR ho hov hc hready j hj hRj hoj hovj
  exact ⟨n, h, hmem, j', hj', ht, hRj', hoj', hovj'⟩

end TurmiteLean.Parity
