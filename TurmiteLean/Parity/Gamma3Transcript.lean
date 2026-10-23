import TurmiteLean.Parity.Gamma3Coverage

/-!
# Execution-faithful transcript accounting for node (6), prefix failures included

`node6` skips the companion fold when the prefix reconstruction is not closed, while `node6Transcript` (the
LEGACY potential fold footprint) unconditionally describes `foldSites`. This module adds the exact executed
transcript, read from the output actually produced:

* `Node6Output.transcript`: `prefixIncomplete _ ↦ []`, `companionIncomplete rs ↦ SiteReceipt.combined rs`,
  `replayed _ rs _ ↦ SiteReceipt.combined rs` — an accessor on the captured receipts, invoking no fold and no
  oracle; `node6Executed R D o b := (node6 R D o b).transcript`; the instrumented wrapper `node6Q` returns the
  unchanged output paired with its transcript (`node6Q_fst`, `node6Q_snd`).
* **Branch laws** (arbitrary records and oracle functions, no actual-history premise): a prefix failure has
  an empty executed transcript (`node6Executed_of_not_closed`) and its output and transcript are independent of
  the oracle and of the unused companion budgets (`node6_of_not_closed_indep`); a closed prefix has the
  companion fold's ordered combined transcript (`node6Executed_of_closed`, `node6Executed_eq_legacy`); an
  incomplete companion fold retains every question actually asked, exhausted receipts included
  (`node6Executed_mem_iff`, `node6Executed_mem_of_closed`); the replay adds nothing whatever its outcome
  (`Node6Output.transcript_replayed_eq_incomplete`, `node6Executed_replayed`); lawful rotor-only access
  (`node6Executed_rotorOutside`, `node6Executed_lawful`) and the event bound (`node6Executed_length`, zero on
  a prefix failure).
* **Determinism from the executed footprint** (`node6_det_executed`): a second oracle agreeing on the first
  execution's executed transcript gives the same output and the same executed transcript. A prefix failure
  needs no agreement (the branch is oracle-independent); on a closed prefix the receipts are derived equal
  from the recorded companion questions (`receipts_det_executed`) and carried through the bundle, carrier,
  budget and replay (`bundle_det_executed`, …, `replay_det_executed`). Nothing infers hypothetical receipts
  from an empty failure transcript; the unconditional `receipts_det`/`node6_det` of `Gamma3Coverage.lean`
  remain stated against the legacy footprint.
* **Actual returns**: the prefix closes (`node6_prefix_closes`), the executed transcript is the fold footprint
  (`node6Executed_actual`), and the geometric correspondence is restated through the wrapper's projection
  (`node6Q_actual`, `node6Q_outputs_actual`) under the unchanged `AllClosed`, oracle-correctness and
  propagated-H1 requirements. No geometric theorem is weakened or replaced.
-/

namespace TurmiteLean.Parity
open Classical

/-- The executed transcript of a node-(6) output: the questions of the receipts it carries, none on a prefix
failure. An accessor on captured data — no fold, no oracle. -/
def Node6Output.transcript : Node6Output → List Query
  | .prefixIncomplete _ => []
  | .companionIncomplete rs => SiteReceipt.combined rs
  | .replayed _ rs _ => SiteReceipt.combined rs

theorem Node6Output.transcript_prefixIncomplete (out : PrefixOutcome) :
    (Node6Output.prefixIncomplete out).transcript = [] := rfl

theorem Node6Output.transcript_companionIncomplete (rs : List SiteReceipt) :
    (Node6Output.companionIncomplete rs).transcript = SiteReceipt.combined rs := rfl

theorem Node6Output.transcript_replayed (l : List StoredArc) (rs : List SiteReceipt) (r : ReplayResult) :
    (Node6Output.replayed l rs r).transcript = SiteReceipt.combined rs := rfl

/-- The replay contributes no question, whatever its outcome: a replayed output has the transcript of the
same receipts without the replay. -/
theorem Node6Output.transcript_replayed_eq_incomplete (l : List StoredArc) (rs : List SiteReceipt) (r : ReplayResult) :
    (Node6Output.replayed l rs r).transcript = (Node6Output.companionIncomplete rs).transcript := rfl

/-- The public executed transcript of the pipeline. -/
noncomputable def node6Executed (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) : List Query :=
  (node6 R D o b).transcript

/-- The instrumented wrapper: the unchanged output with its executed transcript. -/
noncomputable def node6Q (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) : Node6Output × List Query :=
  (node6 R D o b, (node6 R D o b).transcript)

section Branches
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat)

/-- Projection to the unchanged pipeline. -/
theorem node6Q_fst : (node6Q R D o b).1 = node6 R D o b := rfl

theorem node6Q_snd : (node6Q R D o b).2 = node6Executed R D o b := rfl

/-- **A prefix failure asks nothing.** -/
theorem node6Executed_of_not_closed (h : (reconstructGamma R D).outcome ≠ .closed) : node6Executed R D o b = [] := by
  unfold node6Executed
  rw [node6_of_not_closed R D o b h]
  rfl

/-- **On a prefix failure the output and the executed transcript are independent of the oracle and of the
unused companion budgets.** -/
theorem node6_of_not_closed_indep (o' : {c : Cell // ¬ R.Material c} → Rotor) (b' : Fin (siteListOf R D).length → Nat)
    (h : (reconstructGamma R D).outcome ≠ .closed) :
    node6 R D o' b' = node6 R D o b ∧ node6Executed R D o' b' = node6Executed R D o b := by
  rw [node6Executed_of_not_closed R D o b h, node6Executed_of_not_closed R D o' b' h,
    node6_of_not_closed R D o b h, node6_of_not_closed R D o' b' h]
  exact ⟨rfl, rfl⟩

/-- **A closed prefix: the executed transcript is the companion fold's ordered combined transcript** — on the
incomplete and on the replayed branch alike. -/
theorem node6Executed_of_closed (h : (reconstructGamma R D).outcome = .closed) :
    node6Executed R D o b = SiteReceipt.combined (foldSites R o (siteListOf R D) b) := by
  unfold node6Executed
  by_cases hall : AllClosed (foldSites R o (siteListOf R D) b)
  · rw [node6_of_closed_complete R D o b h hall]
    rfl
  · rw [node6_of_closed_incomplete R D o b h hall]
    rfl

/-- The legacy potential fold footprint agrees with the executed transcript when the prefix is closed (a
sufficient condition; no converse is claimed). -/
theorem node6Executed_eq_legacy (h : (reconstructGamma R D).outcome = .closed) :
    node6Executed R D o b = node6Transcript R D o b :=
  node6Executed_of_closed R D o b h

/-- With a closed prefix, a question is executed iff some receipt of the fold asked it — closed and exhausted
receipts alike. -/
theorem node6Executed_mem_iff (h : (reconstructGamma R D).outcome = .closed) (q : Query) :
    q ∈ node6Executed R D o b ↔ ∃ rc ∈ foldSites R o (siteListOf R D) b, q ∈ rc.result.transcript := by
  rw [node6Executed_of_closed R D o b h]
  exact SiteReceipt.mem_combined _ q

/-- **An incomplete companion fold retains the questions actually made**: every question of every receipt —
an exhausted receipt's included — is in the executed transcript. -/
theorem node6Executed_mem_of_closed (h : (reconstructGamma R D).outcome = .closed) (rc : SiteReceipt)
    (hrc : rc ∈ foldSites R o (siteListOf R D) b) (q : Query) (hq : q ∈ rc.result.transcript) :
    q ∈ node6Executed R D o b :=
  (node6Executed_mem_iff R D o b h q).mpr ⟨rc, hrc, hq⟩

/-- **The replay adds no question**: a replayed output's executed transcript is its receipts' transcript,
whatever the replay result. -/
theorem node6Executed_replayed (l : List StoredArc) (rs : List SiteReceipt) (r : ReplayResult)
    (h : node6 R D o b = .replayed l rs r) : node6Executed R D o b = SiteReceipt.combined rs := by
  unfold node6Executed
  rw [h]
  rfl

/-- **Lawful rotor-only access** of the executed transcript. -/
theorem node6Executed_rotorOutside : ∀ q ∈ node6Executed R D o b, q.RotorOutside R := by
  by_cases h : (reconstructGamma R D).outcome = .closed
  · rw [node6Executed_of_closed R D o b h]
    exact foldSites_rotorOutside R o _ b
  · rw [node6Executed_of_not_closed R D o b h]
    intro q hq
    cases hq

theorem node6Executed_lawful : ∀ q ∈ node6Executed R D o b, q.Lawful R :=
  fun q hq => Query.lawful_of_rotorOutside R q (node6Executed_rotorOutside R D o b q hq)

/-- **Event bound**: at most the companion budgets plus one normalisation event per site; zero on a prefix
failure. -/
theorem node6Executed_length : (node6Executed R D o b).length ≤ budgetTotal (siteListOf R D) b := by
  by_cases h : (reconstructGamma R D).outcome = .closed
  · rw [node6Executed_of_closed R D o b h]
    exact foldSites_combined_length R o _ b
  · rw [node6Executed_of_not_closed R D o b h]
    exact Nat.zero_le _

end Branches

/-! ## Determinism from the executed footprint -/

section Determinism
variable (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat)

/-- On a closed prefix the receipts are determined by the recorded companion questions. -/
theorem receipts_det_executed (hc : (reconstructGamma R D).outcome = .closed)
    (h : ∀ q ∈ node6Executed R D o b, q.AgreesRotor R o') :
    foldSites R o' (siteListOf R D) b = foldSites R o (siteListOf R D) b := by
  rw [node6Executed_of_closed R D o b hc] at h
  exact foldSites_det R o o' (siteListOf R D) b h

theorem bundle_det_executed (hc : (reconstructGamma R D).outcome = .closed)
    (h : ∀ q ∈ node6Executed R D o b, q.AgreesRotor R o') :
    gamma3Bundle R D (foldSites R o' (siteListOf R D) b) = gamma3Bundle R D (foldSites R o (siteListOf R D) b) := by
  rw [receipts_det_executed R D o o' b hc h]

theorem carrier_det_executed (hc : (reconstructGamma R D).outcome = .closed)
    (h : ∀ q ∈ node6Executed R D o b, q.AgreesRotor R o') :
    carrier (gamma3Bundle R D (foldSites R o' (siteListOf R D) b)) =
      carrier (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) := by
  rw [bundle_det_executed R D o o' b hc h]

theorem budget_det_executed (hc : (reconstructGamma R D).outcome = .closed)
    (h : ∀ q ∈ node6Executed R D o b, q.AgreesRotor R o') :
    gamma3Budget (gamma3Bundle R D (foldSites R o' (siteListOf R D) b)) =
      gamma3Budget (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) := by
  unfold gamma3Budget
  rw [carrier_det_executed R D o o' b hc h]

theorem replay_det_executed (hc : (reconstructGamma R D).outcome = .closed)
    (h : ∀ q ∈ node6Executed R D o b, q.AgreesRotor R o') :
    replayGamma3 R D (foldSites R o' (siteListOf R D) b) = replayGamma3 R D (foldSites R o (siteListOf R D) b) := by
  unfold replayGamma3
  rw [bundle_det_executed R D o o' b hc h]

/-- **Determinism from the executed footprint.** A second oracle agreeing on the first execution's executed
transcript gives the same node-(6) output and the same executed transcript: a prefix failure needs no
agreement (the branch is oracle-independent); on a closed prefix the receipts are derived equal from the
recorded companion questions and carried through the bundle, carrier, budget, replay and output. -/
theorem node6_det_executed (h : ∀ q ∈ node6Executed R D o b, q.AgreesRotor R o') :
    node6 R D o' b = node6 R D o b ∧ node6Executed R D o' b = node6Executed R D o b := by
  by_cases hc : (reconstructGamma R D).outcome = .closed
  · have hrs := receipts_det_executed R D o o' b hc h
    have hout : node6 R D o' b = node6 R D o b := by
      unfold node6
      rw [hrs]
    refine ⟨hout, ?_⟩
    unfold node6Executed
    rw [hout]
  · exact node6_of_not_closed_indep R D o b o' b hc

/-- The same through the instrumented wrapper. -/
theorem node6Q_det (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesRotor R o') : node6Q R D o' b = node6Q R D o b := by
  obtain ⟨h1, h2⟩ := node6_det_executed R D o o' b h
  unfold node6Q
  rw [h1]

end Determinism

/-! ## Actual returns -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- At an actual return of a realising block-aligned start with a presentation, the prefix reconstruction
closes. -/
theorem node6_prefix_closes (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) :
    (reconstructGamma R D).outcome = .closed :=
  reconstruct_closed hR hb hD

/-- The executed transcript is the companion fold's footprint at an actual return (closed prefix). -/
theorem node6Executed_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (b : Fin (siteListOf R D).length → Nat) :
    node6Executed R D o b = SiteReceipt.combined (foldSites R o (siteListOf R D) b) ∧
      node6Executed R D o b = node6Transcript R D o b :=
  ⟨node6Executed_of_closed R D o b (node6_prefix_closes hR hb hD),
    node6Executed_eq_legacy R D o b (node6_prefix_closes hR hb hD)⟩

/-- The pipeline through the wrapper at an actual return with the node-(5) execution complete. -/
theorem node6Q_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) :
    node6Q R D o b = (.replayed (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) (foldSites R o (siteListOf R D) b)
      (replayGamma3 R D (foldSites R o (siteListOf R D) b)), SiteReceipt.combined (foldSites R o (siteListOf R D) b)) := by
  unfold node6Q
  rw [node6_actual hR hb hD o hall]
  rfl

/-- **The actual-history correspondence through the wrapper's projection**: the first component is the
replayed output whose arcs are the registered arcs of Γ_{i+3} and whose counts are its visit counts; the
second is the executed transcript, the companion fold's footprint. The `AllClosed`, oracle-correctness and
propagated-H1 requirements are those of `Gamma3Coverage.lean`, unchanged. -/
theorem node6Q_outputs_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) :
    (node6Q R D o b).1 = .replayed (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) (foldSites R o (siteListOf R D) b)
      (replayGamma3 R D (foldSites R o (siteListOf R D) b)) ∧
    (∀ a, a ∈ replayArcs (replayGamma3 R D (foldSites R o (siteListOf R D) b)) ↔
      arcsOf (tiling (lapIter (i + 3) σ₀)) (OnGamma (lapIter (i + 3) σ₀)) a) ∧
    (∀ x, passCount3 (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x = visitCount (lapIter (i + 3) σ₀) x) ∧
    (node6Q R D o b).2 = SiteReceipt.combined (foldSites R o (siteListOf R D) b) := by
  refine ⟨?_, replayArcs_iff hR hb hD o ho b hall, passCount3_eq hR hb hD o ho b hall, ?_⟩
  · rw [node6Q_fst]
    exact node6_actual hR hb hD o hall
  · rw [node6Q_snd]
    exact (node6Executed_actual hR hb hD o b).1

end Actual

end TurmiteLean.Parity
