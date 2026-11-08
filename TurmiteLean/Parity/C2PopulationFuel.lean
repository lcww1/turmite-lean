import TurmiteLean.Parity.C2Population

/-!
# The C2 population, part 3: eventual completion and stability

Item 4 of the m6-c2-population commission.

For a fixed completed observation the generated candidate list is finite and does not depend on the geometry fuel, so
one common threshold for all its comparisons exists (`c2_exists_common_fuel`, from the reviewed `c2Compare_exists_fuel`
for each candidate) and the population becomes ready (`c2Population_exists_fuel`). A ready population — receipts,
outcomes, accepted positions and read account included — is unchanged by larger geometry fuel (`c2Receipts_stable`,
`c2Population_stable` and its corollaries, from the reviewed `c2Compare_stable`). For the public composition with ONE
fuel, the observation and its candidate list are stabilised first (`c2Survey_observation_stable`, through the reviewed
`observation_stable`), then a common threshold is taken for their comparisons (`c2Survey_eventually_ready`, at an
authentic input, through the reviewed `exploration_terminates`).

Every threshold is an existential witness inside a proof: no definition carries a hidden budget, nothing is claimed
about the size of any threshold, no uniform or practical bound is claimed, and no bound on the input's original
return time or index is inferred (in particular not from the bounded representative theorem).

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

/-! ## A common geometry fuel for a fixed completed observation -/

/-- **One finite geometry-fuel threshold for a finite list of candidates**: for a fixed completed observation, every
comparison of every candidate of the list is definitive beyond one common fuel (induction on the finite list, with
the reviewed `c2Compare_exists_fuel` per candidate). The threshold is an existential witness of this proof only. -/
theorem c2_exists_common_fuel (R : StoredArcState) (obs : Observation) (hc : obs.IsComplete)
    (L : List (Nat × BlankReplayState (dedupCells obs.state.positives))) :
    ∃ N, ∀ fuel, N ≤ fuel → ∀ c ∈ L,
      (c2Compare R obs (tableOfSnapshot c.2) fuel).IsAccepted ∨ (c2Compare R obs (tableOfSnapshot c.2) fuel).IsRejected := by
  induction L with
  | nil => exact ⟨0, fun _ _ c hc' => absurd hc' List.not_mem_nil⟩
  | cons c L ih =>
    obtain ⟨Nc, hNc⟩ := c2Compare_exists_fuel R obs (tableOfSnapshot c.2) hc
    obtain ⟨N', hN'⟩ := ih
    refine ⟨max Nc N', fun fuel hf c' hc' => ?_⟩
    rcases List.mem_cons.mp hc' with rfl | hc''
    · exact hNc fuel (Nat.le_trans (Nat.le_max_left Nc N') hf)
    · exact hN' fuel (Nat.le_trans (Nat.le_max_right Nc N') hf) c' hc''

/-- **Eventual readiness of the population of a fixed completed observation**: the generated candidate list does not
depend on the geometry fuel, and it is finite, so one threshold serves every candidate. -/
theorem c2Population_exists_fuel (R : StoredArcState) (obs : Observation) (hc : obs.IsComplete) :
    ∃ N, ∀ fuel, N ≤ fuel → (c2Population R obs fuel).ready = true := by
  obtain ⟨N, hN⟩ := c2_exists_common_fuel R obs hc (blankReplay obs.state.positives).candidates
  refine ⟨N, fun fuel hf => (c2Population_ready_iff R obs fuel).mpr ⟨hc, fun out hout => ?_⟩⟩
  obtain ⟨_, c, hcm, rfl⟩ := (mem_c2Population_outcomes R obs fuel out).mp hout
  exact hN fuel hf c hcm

/-! ## Stability of a ready population -/

/-- **The receipts of a ready population are unchanged by larger geometry fuel** (every comparison is definitive, so
the reviewed `c2Compare_stable` applies to each). -/
theorem c2Receipts_stable (R : StoredArcState) (obs : Observation) (fuel fuel' : Nat)
    (h : (c2Population R obs fuel).ready = true) (hle : fuel ≤ fuel') :
    c2Receipts R obs fuel' = c2Receipts R obs fuel := by
  have hdef := (c2Population_ready_iff R obs fuel).mp h
  show (blankReplay obs.state.positives).candidates.map
      (fun c => C2Receipt.mk c (c2Compare R obs (tableOfSnapshot c.2) fuel')) =
    (blankReplay obs.state.positives).candidates.map
      (fun c => C2Receipt.mk c (c2Compare R obs (tableOfSnapshot c.2) fuel))
  apply List.map_congr_left
  intro c hcm
  have hd : (c2Compare R obs (tableOfSnapshot c.2) fuel).IsAccepted ∨
      (c2Compare R obs (tableOfSnapshot c.2) fuel).IsRejected :=
    hdef.2 _ ((mem_c2Population_outcomes R obs fuel _).mpr ⟨hdef.1, c, hcm, rfl⟩)
  exact congrArg (C2Receipt.mk c) (c2Compare_stable R obs (tableOfSnapshot c.2) hd hle)

/-- **A ready population is unchanged by larger geometry fuel**: receipts, outcomes, accepted positions and the read
account included. -/
theorem c2Population_stable (R : StoredArcState) (obs : Observation) (fuel fuel' : Nat)
    (h : (c2Population R obs fuel).ready = true) (hle : fuel ≤ fuel') :
    c2Population R obs fuel' = c2Population R obs fuel := by
  cases obs with
  | exhausted s => exact absurd h Bool.false_ne_true
  | completed s rotors qs =>
    exact congrArg (C2Population.assembled (.completed s rotors qs))
      (c2Receipts_stable R (.completed s rotors qs) fuel fuel' h hle)

theorem c2Population_outcomes_stable (R : StoredArcState) (obs : Observation) (fuel fuel' : Nat)
    (h : (c2Population R obs fuel).ready = true) (hle : fuel ≤ fuel') :
    (c2Population R obs fuel').outcomes = (c2Population R obs fuel).outcomes :=
  congrArg C2Population.outcomes (c2Population_stable R obs fuel fuel' h hle)

/-- The read account of a ready population is unchanged by larger geometry fuel. -/
theorem c2Population_reads_stable (R : StoredArcState) (obs : Observation) (fuel fuel' : Nat)
    (h : (c2Population R obs fuel).ready = true) (hle : fuel ≤ fuel') :
    (c2Population R obs fuel').reads = (c2Population R obs fuel).reads :=
  congrArg C2Population.reads (c2Population_stable R obs fuel fuel' h hle)

theorem c2Population_acceptedPositions_stable (R : StoredArcState) (obs : Observation) (fuel fuel' : Nat)
    (h : (c2Population R obs fuel).ready = true) (hle : fuel ≤ fuel') :
    (c2Population R obs fuel').acceptedPositions = (c2Population R obs fuel).acceptedPositions :=
  congrArg C2Population.acceptedPositions (c2Population_stable R obs fuel fuel' h hle)

theorem c2Population_ready_stable (R : StoredArcState) (obs : Observation) (fuel fuel' : Nat)
    (h : (c2Population R obs fuel).ready = true) (hle : fuel ≤ fuel') : (c2Population R obs fuel').ready = true := by
  rw [c2Population_stable R obs fuel fuel' h hle]
  exact h

/-- **Eventual stability for a fixed completed observation**: beyond one threshold the population is ready and
constant. -/
theorem c2Population_eventually_stable (R : StoredArcState) (obs : Observation) (hc : obs.IsComplete) :
    ∃ N, ∀ fuel, N ≤ fuel → (c2Population R obs fuel).ready = true ∧ c2Population R obs fuel = c2Population R obs N := by
  obtain ⟨N, hN⟩ := c2Population_exists_fuel R obs hc
  exact ⟨N, fun fuel hf => ⟨hN fuel hf, c2Population_stable R obs N fuel (hN N (Nat.le_refl N)) hf⟩⟩

/-! ## The public composition: observation first, then the common threshold -/

/-- **The observation and its candidate list are stabilised first**: once the exploration completes at fuel n, the
public composition at any larger fuel m is the population of the SAME captured observation, with geometry fuel m. -/
theorem c2Survey_observation_stable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat) (hc : (exploration R ov n).queue = []) (m : Nat)
    (hle : n ≤ m) : c2Survey R o ov m = c2Population R (observation R o ov n) m := by
  show c2Population R (observation R o ov m) m = _
  rw [observation_stable R o ov n hc m hle]

/-- **Eventual readiness and stability of the public composition** at an authentic blank return i with a correct
visitedness oracle: the reviewed `exploration_terminates` stabilises the observation (hence the candidate list) at
some fuel; the finite population argument gives a common geometry threshold for that fixed observation; beyond the
larger of the two the public composition is ready and constant. The thresholds are existential witnesses of the
proof; no budget enters any definition, and nothing is claimed about their size, about the input's return time or
about its index. The correct-rotor-oracle hypothesis of the commission's phrase is not needed here (termination needs
only record realisation and the visitedness oracle); it enters in the coverage theorems. -/
theorem c2Survey_eventually_ready (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R blank i)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) :
    ∃ N, ∀ fuel, N ≤ fuel → (c2Survey R o ov fuel).ready = true ∧ c2Survey R o ov fuel = c2Survey R o ov N := by
  obtain ⟨N₀, hc₀⟩ := exploration_terminates blank blank_blockAligned i R ov hR hov
  obtain ⟨N₁, hN₁⟩ :=
    c2Population_exists_fuel R (observation R o ov N₀) ((observation_isComplete_iff R o ov N₀).mpr hc₀)
  refine ⟨max N₀ N₁, fun fuel hf => ?_⟩
  have h0 : N₀ ≤ fuel := Nat.le_trans (Nat.le_max_left N₀ N₁) hf
  have h1 : N₁ ≤ fuel := Nat.le_trans (Nat.le_max_right N₀ N₁) hf
  rw [c2Survey_observation_stable R o ov N₀ hc₀ fuel h0,
    c2Survey_observation_stable R o ov N₀ hc₀ (max N₀ N₁) (Nat.le_max_left N₀ N₁)]
  exact ⟨hN₁ fuel h1,
    c2Population_stable R (observation R o ov N₀) (max N₀ N₁) fuel (hN₁ _ (Nat.le_max_right N₀ N₁)) hf⟩

end TurmiteLean.Parity
