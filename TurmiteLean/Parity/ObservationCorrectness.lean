import TurmiteLean.Parity.Observation
import TurmiteLean.Parity.ExplorationCorrectness

/-!
# Finite lawful observations: authentic-return completeness; the finite observations determine both oracles

The bound of item 2, item 4 and item 3 of the finite-observations commission, through the reviewed exploration
results. The general theorems hold at every actual return T_i of every block-aligned start σ₀, for a record realising
it (`RealisesArcs R σ₀ i`) and a correct visitedness oracle (`VisOracleCorrect σ₀ hb i R.erase ov`); these are
hypotheses of the theorems, never inputs of the observer, which still receives only `R`, `o`, `ov` and the fuel. Write
V for the actual visited set `(W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited`.

* **The bound** (`observation_transcript_le`, `observation_transcript_bound_distinct`): for every list L presenting V,
  at most 1 + 5 · |L| external events — at most 1 + 4 · |L| visitedness questions (the reviewed
  `exploration_lookups_le` through `exploration_externalQuestions_le`) and at most |E| ≤ |L| rotor questions
  (`observation_rotorQuestions_le`; E ⊆ V by `exploration_sound`, E duplicate-free); for a duplicate-free presentation
  |L| = m, the number of distinct visited cells. Stored reads are counted separately (`observation_accounting`): the
  visitedness lookups, stored and external, are at most 1 + 4 · |L|; the rotor values read on E, stored and external,
  number at most |L|, and the rotor questions are at most the rotor values read.
* **Sufficient fuel and stability** (item 4): `observation_terminates`, from `exploration_terminates` — the sufficient
  witness lives in the proof, never as an input of the observer — and `observation_eventually_constant`; two
  completing fuels give the same observation, through their maximum (`observation_complete_eq`, arbitrary inputs);
  the zero return (`observation_zero_return`): E = [] and no rotor question. The rotor oracle's correctness is used by
  none of these.
* **The full-oracle theorem** (item 3, on the blank trajectory): two authentic blank returns j and j', possibly at
  different indices, realising the same R, each with its own correct restricted oracle pair typed on the SAME R's
  domains; the first observer completes and the second pair agrees with its combined transcript. In order:
  `observed_exploration_eq` (footprint determinism: the second exploration is the first, so it completes with the same
  E, `observed_same_completed_E`); `observed_visited_eq` (both actual visited sets are exactly E, by the reviewed
  `frontier_complete_blank` and `exploration_complete_of`); `observed_vis_eq` (the visitedness oracles are equal on
  their whole common domain); `observed_rotor_agree_on_E` (the rotor answers agree at every cell of E outside the
  material); `observed_symbols_blank_outside` (outside E both actual symbol fields are blank, by
  `unvisited_symbols_start` and the equality of the visited sets with E — the ONLY place where blankness enters);
  `observed_rotor_eq` (the rotor oracles are equal on their whole common domain); packaged as `observed_oracles_eq`.
  The converse `agreesWith_of_oracles_eq` holds for arbitrary inputs, and `observed_agree_iff` states the
  characterisation: among authentic blank returns sharing R, this finite transcript characterises equality of the
  permitted oracle data.

Not assumed: equality of the global oracle functions, of the full symbol fields, of the return indices or of the
crossing labels; no oddness hypothesis is used, and the zero return is covered (E = [], so every cell is outside E).
The full-oracle conclusion is restricted to the blank trajectory: the frontier theorem allows different starts, but
outside E the two symbol fields are the two START fields, equal for one common start — the blankness argument does
not extend to arbitrary different starts. For inauthentic inputs nothing here applies: only the execution, accounting
and determinism properties of `Observation.lean` hold; completion is not an authenticity test, and an inconsistent
oracle may exhaust any fuel.
-/

namespace TurmiteLean.Parity

/-! ## The bound at an authentic return, with stored reads kept separate -/

/-- At an authentic return E is inside every list presenting the visited set, so |E| ≤ |L|. -/
theorem exploration_positives_le (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) :
    (exploration R ov fuel).positives.length ≤ L.length :=
  (exploration_positives_nodup R ov fuel).length_le_of_subset
    (fun x hx => (hL x).mp (exploration_sound σ₀ hb i R ov hR hov fuel x hx))

/-- The pointwise visitedness lookups (stored reads and external questions together): at most 1 + 4 · |L|. -/
theorem observation_lookups_le (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) :
    (exploration R ov fuel).lookups ≤ 1 + 4 * L.length :=
  exploration_lookups_le σ₀ hb i R ov hR hov fuel L hL

/-- The rotor values read on E (stored reads and external questions together): at most |L|. -/
theorem observation_rotors_length_le (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hR : RealisesArcs R σ₀ i) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) :
    (observation R o ov fuel).rotors.length ≤ L.length := by
  by_cases hc : (exploration R ov fuel).queue = []
  · rw [observation_rotors_length_of_complete R o ov fuel hc]
    exact exploration_positives_le σ₀ hb i R ov hR hov fuel L hL
  · rw [observation_rotors_of_pending R o ov fuel hc]
    exact Nat.zero_le _

/-- **The total external-event bound.** For every list L presenting the visited set, the combined transcript has at
most 1 + 5 · |L| events: at most 1 + 4 · |L| visitedness questions and at most |L| rotor questions. -/
theorem observation_transcript_le (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hR : RealisesArcs R σ₀ i) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) :
    (observation R o ov fuel).transcript.length ≤ 1 + 5 * L.length := by
  have h1 := exploration_externalQuestions_le R ov fuel
  have h2 := observation_lookups_le σ₀ hb i R ov hR hov fuel L hL
  have h3 := observation_rotorQuestions_le R o ov fuel
  have h4 := exploration_positives_le σ₀ hb i R ov hR hov fuel L hL
  rw [observation_transcript_length]
  omega

/-- **The 1 + 5m bound**, m the number of distinct visited cells: a duplicate-free presentation L of the visited set
(so |L| = m, `nodup_presentation_length_eq`) with at most 1 + 5 · |L| external events. -/
theorem observation_transcript_bound_distinct (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat)
    (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hR : RealisesArcs R σ₀ i) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) :
    ∃ L : List Cell, L.Nodup ∧
      (∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) ∧
      (observation R o ov fuel).transcript.length ≤ 1 + 5 * L.length := by
  obtain ⟨L, hnd, hL⟩ := exists_nodup_visited_presentation σ₀ (returnTime σ₀ hb.finiteRotorSupport i)
  exact ⟨L, hnd, hL, observation_transcript_le σ₀ hb i R o ov hR hov fuel L hL⟩

/-- **The accounting, stored reads separate from external questions**, for every list L presenting the visited set:
external visitedness questions ≤ visitedness lookups ≤ 1 + 4 · |L|; external rotor questions ≤ rotor values read ≤ |L|;
the combined transcript is the two kinds of external question together, at most 1 + 5 · |L|. -/
theorem observation_accounting (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hR : RealisesArcs R σ₀ i) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) :
    (exploration R ov fuel).externalQuestions ≤ (exploration R ov fuel).lookups ∧
      (exploration R ov fuel).lookups ≤ 1 + 4 * L.length ∧
      (observation R o ov fuel).rotorQuestions.length ≤ (observation R o ov fuel).rotors.length ∧
      (observation R o ov fuel).rotors.length ≤ L.length ∧
      (observation R o ov fuel).transcript.length =
        (exploration R ov fuel).externalQuestions + (observation R o ov fuel).rotorQuestions.length ∧
      (observation R o ov fuel).transcript.length ≤ 1 + 5 * L.length :=
  ⟨exploration_externalQuestions_le R ov fuel, observation_lookups_le σ₀ hb i R ov hR hov fuel L hL,
    observation_rotorQuestions_le_rotors R o ov fuel, observation_rotors_length_le σ₀ hb i R o ov hR hov fuel L hL,
    observation_transcript_length R o ov fuel, observation_transcript_le σ₀ hb i R o ov hR hov fuel L hL⟩

/-! ## Sufficient fuel, stability and the zero return (item 4) -/

/-- Fuel 1 + 4 · |L| suffices, for every list L presenting the visited set (L a hypothesis, not an input). -/
theorem observation_complete_of_fuel (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hR : RealisesArcs R σ₀ i) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) (fuel : Nat)
    (hf : 1 + 4 * L.length ≤ fuel) : (observation R o ov fuel).IsComplete :=
  (observation_isComplete_iff R o ov fuel).mpr (exploration_complete_of_fuel σ₀ hb i R ov hR hov L hL fuel hf)

/-- **Sufficient fuel exists** at an authentic return; the witness lives in this proof (`exploration_terminates`),
never as an input of the observer. -/
theorem observation_terminates (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hR : RealisesArcs R σ₀ i) (hov : VisOracleCorrect σ₀ hb i R.erase ov) :
    ∃ fuel : Nat, (observation R o ov fuel).IsComplete := by
  obtain ⟨fuel, hc⟩ := exploration_terminates σ₀ hb i R ov hR hov
  exact ⟨fuel, (observation_isComplete_iff R o ov fuel).mpr hc⟩

/-- **The joint observer is eventually constant**: from some completing fuel on, every larger fuel gives the same
observation. -/
theorem observation_eventually_constant (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hR : RealisesArcs R σ₀ i) (hov : VisOracleCorrect σ₀ hb i R.erase ov) :
    ∃ n : Nat, (observation R o ov n).IsComplete ∧ ∀ m : Nat, n ≤ m → observation R o ov m = observation R o ov n := by
  obtain ⟨n, hc⟩ := exploration_terminates σ₀ hb i R ov hR hov
  exact ⟨n, (observation_isComplete_iff R o ov n).mpr hc, fun m h => observation_stable R o ov n hc m h⟩

/-- **The zero return.** If T_i = 0, one unit of fuel completes the observation with E = [], no rotor value and no
rotor question. -/
theorem observation_zero_return (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hR : RealisesArcs R σ₀ i) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (hz : returnTime σ₀ hb.finiteRotorSupport i = 0) (fuel : Nat) (hf : 1 ≤ fuel) :
    observation R o ov fuel = .completed (exploration R ov fuel) [] [] := by
  obtain ⟨_, hnil, hcomp⟩ := exploration_zero_return σ₀ hb i R ov hR hov hz fuel
  rw [observation_of_complete R o ov fuel (hcomp hf), hnil, rotorSample_nil]

/-! ## The finite observations determine both full oracle functions (item 3, the blank trajectory) -/

/-- **Step 1 — footprint determinism.** Agreement with the combined transcript gives the same exploration (arbitrary
inputs: the visitedness part of the agreement and `exploration_det`). -/
theorem observed_exploration_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (hagree : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    exploration R ov' fuel = exploration R ov fuel :=
  exploration_det R ov ov' fuel (observation_agree_vis R o ov fuel o' ov' hagree)

/-- So the second exploration completes too, with the same E. -/
theorem observed_same_completed_E (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = [])
    (hagree : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (exploration R ov' fuel).queue = [] ∧ (exploration R ov' fuel).positives = (exploration R ov fuel).positives := by
  rw [observed_exploration_eq R o ov o' ov' fuel hagree]
  exact ⟨hc, rfl⟩

/-- **Step 2 — both actual visited sets are exactly E**: the reviewed frontier theorem for the second return, the
reviewed completeness for the first. -/
theorem observed_visited_eq (j j' : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank j)
    (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov) (hR' : RealisesArcs R blank j')
    (hov' : VisOracleCorrect blank blank_blockAligned j' R.erase ov') (hc : (exploration R ov fuel).queue = [])
    (hagree : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).visited x = true ↔
        x ∈ (exploration R ov fuel).positives) ∧
      ∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔
        x ∈ (exploration R ov fuel).positives :=
  ⟨(frontier_complete_blank j j' R ov ov' fuel hR hov hc hR' hov' (observation_agree_vis R o ov fuel o' ov' hagree)).1,
    exploration_complete_of blank blank_blockAligned j R ov hR hov fuel hc⟩

/-- **Step 3 — the two restricted visitedness oracles are equal on their whole common domain**: both are the
characteristic function of E. -/
theorem observed_vis_eq (j j' : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank j)
    (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov) (hR' : RealisesArcs R blank j')
    (hov' : VisOracleCorrect blank blank_blockAligned j' R.erase ov') (hc : (exploration R ov fuel).queue = [])
    (hagree : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    ∀ u : {u : Cell // ¬ R.erase.NDom u}, ov' u = ov u := by
  intro u
  obtain ⟨h', h⟩ := observed_visited_eq j j' R o ov o' ov' fuel hR hov hR' hov' hc hagree
  rw [hov' u, hov u]
  exact Bool.eq_iff_iff.mpr ((h' u.val).trans (h u.val).symm)

/-- **Step 4 — the rotor answers agree at every cell of E outside the material** (arbitrary inputs): on completion the
rotor question at such a cell is in the transcript. -/
theorem observed_rotor_agree_on_E (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = [])
    (hagree : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    ∀ x ∈ (exploration R ov fuel).positives, ∀ h : ¬ R.Material x, o' ⟨x, h⟩ = o ⟨x, h⟩ := by
  intro x hx h
  have hmem : Query.rotor x (o ⟨x, h⟩) ∈ (observation R o ov fuel).transcript := by
    rw [observation_transcript_of_complete R o ov fuel hc]
    exact List.mem_append_right _ ((mem_rotorSample_snd R o _ _).mpr ⟨x, hx, h, rfl⟩)
  exact hagree _ hmem h

/-- **Step 5 — outside E both actual symbol fields are blank**: both returns leave every cell outside E unvisited
(step 2), and an unvisited cell keeps its start symbol (`unvisited_symbols_start`). This is where blankness enters,
and the only place: with two different starts σ₀, σ₀' the two fields outside E would be σ₀ and σ₀', equal only for
one common start, which is why the full-oracle conclusion is restricted to the blank trajectory. -/
theorem observed_symbols_blank_outside (j j' : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank j)
    (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov) (hR' : RealisesArcs R blank j')
    (hov' : VisOracleCorrect blank blank_blockAligned j' R.erase ov') (hc : (exploration R ov fuel).queue = [])
    (hagree : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    ∀ x : Cell, x ∉ (exploration R ov fuel).positives →
      (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols x = blank x ∧
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).symbols x = blank x := by
  intro x hx
  obtain ⟨h', h⟩ := observed_visited_eq j j' R o ov o' ov' fuel hR hov hR' hov' hc hagree
  have hf : (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = false :=
    Bool.eq_false_iff.mpr (fun ht => hx ((h x).mp ht))
  have hf' : (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).visited x = false :=
    Bool.eq_false_iff.mpr (fun ht => hx ((h' x).mp ht))
  exact ⟨unvisited_symbols_start blank _ x hf, unvisited_symbols_start blank _ x hf'⟩

/-- **Step 6 — the two restricted rotor oracles are equal on their whole common domain**: on E by step 4, outside E
because both report the rotor of the blank symbol there (the correctness premises and step 5). -/
theorem observed_rotor_eq (j j' : Nat) (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank j)
    (ho : RotorOracleCorrect blank blank_blockAligned j R o)
    (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov) (hR' : RealisesArcs R blank j')
    (ho' : RotorOracleCorrect blank blank_blockAligned j' R o')
    (hov' : VisOracleCorrect blank blank_blockAligned j' R.erase ov') (hc : (exploration R ov fuel).queue = [])
    (hagree : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    ∀ c : {c : Cell // ¬ R.Material c}, o' c = o c := by
  intro c
  by_cases hx : c.val ∈ (exploration R ov fuel).positives
  · exact observed_rotor_agree_on_E R o o' ov ov' fuel hc hagree c.val hx c.property
  · obtain ⟨hs, hs'⟩ := observed_symbols_blank_outside j j' R o ov o' ov' fuel hR hov hR' hov' hc hagree c.val hx
    rw [ho' c, ho c, hs, hs']

/-- **The finite observations determine both full oracle functions** on the blank trajectory. Two authentic blank
returns j, j' (indices independent) realising the same R, with correct restricted oracle pairs (o, ov), (o', ov') —
both typed on the domains of that one R — where the first observer completes and the second pair agrees with its
combined transcript: the two pairs are equal as functions on their entire common domains. Not assumed: equality of
global oracle functions, of the symbol fields, of the indices or of the labels; no oddness. -/
theorem observed_oracles_eq (j j' : Nat) (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank j)
    (ho : RotorOracleCorrect blank blank_blockAligned j R o)
    (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov) (hR' : RealisesArcs R blank j')
    (ho' : RotorOracleCorrect blank blank_blockAligned j' R o')
    (hov' : VisOracleCorrect blank blank_blockAligned j' R.erase ov') (hc : (exploration R ov fuel).queue = [])
    (hagree : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (∀ u : {u : Cell // ¬ R.erase.NDom u}, ov' u = ov u) ∧ ∀ c : {c : Cell // ¬ R.Material c}, o' c = o c :=
  ⟨observed_vis_eq j j' R o ov o' ov' fuel hR hov hR' hov' hc hagree,
    observed_rotor_eq j j' R o o' ov ov' fuel hR ho hov hR' ho' hov' hc hagree⟩

/-- **The converse, for arbitrary inputs**: oracle pairs equal as functions to the recording pair agree with every
recorded question. -/
theorem agreesWith_of_oracles_eq (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hov : ∀ u, ov' u = ov u) (ho : ∀ c, o' c = o c) :
    ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov' := fun q hq =>
  Query.agreesWith_of_eq R o o' ov ov' (fun c => (ho c).symm) (fun u => (hov u).symm) q
    (observation_transcript_agrees R o ov fuel q hq)

/-- **The characterisation**: among authentic blank returns sharing R, agreement with this finite transcript is
equivalent to equality of the entire permitted oracle data. -/
theorem observed_agree_iff (j j' : Nat) (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank j)
    (ho : RotorOracleCorrect blank blank_blockAligned j R o)
    (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov) (hR' : RealisesArcs R blank j')
    (ho' : RotorOracleCorrect blank blank_blockAligned j' R o')
    (hov' : VisOracleCorrect blank blank_blockAligned j' R.erase ov') (hc : (exploration R ov fuel).queue = []) :
    (∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') ↔
      ((∀ u : {u : Cell // ¬ R.erase.NDom u}, ov' u = ov u) ∧ ∀ c : {c : Cell // ¬ R.Material c}, o' c = o c) :=
  ⟨fun h => observed_oracles_eq j j' R o o' ov ov' fuel hR ho hov hR' ho' hov' hc h,
    fun h => agreesWith_of_oracles_eq R o o' ov ov' fuel h.1 h.2⟩

end TurmiteLean.Parity
