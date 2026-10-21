import TurmiteLean.Parity.Tracing

/-!
# Semantic closure certificates

`trace_closed_certifies` says every probe on the traced curve returns `none`: a statement about RECOGNITION
by the probe with the supplied visitedness oracle, whose correctness it does not assume. This module makes
the semantic content explicit. `anchorValue_eq_none_iff` characterises a negative anchor value in observable
terms (the cell is off the stored cells(Γ_i), cells(Γ_{i+1}) and Π, its stored N bit — when it has one — is
`true`, and off dom(N) the observation is not `some false`); `probe_eq_none_iff` is the same for the probe
(off dom(N): the visitedness oracle answered `true`). Under the realisation of the refined record and the
correctness of BOTH oracles, `trace_closed_semantic` derives, for every cell of the traced curve of a closed
trace at an actual block-aligned return, that it lies outside cells(Γ_i), cells(Γ_{i+1}) and cells(Φ_i) and
is visited at T_i — from the probe and coverage results, not from any well-formedness assumption. Closure
says nothing about the (D)/(E) anchors until their rules are incorporated (E: `TracingE.lean`; D: outside
this milestone).
-/

namespace TurmiteLean.Parity
open Classical

/-- A negative anchor value, in observable terms. -/
theorem anchorValue_eq_none_iff (S : ObservableState) (w : Cell) (k : Side) (obs : Option Bool) :
    anchorValue S w k obs = none ↔
      ¬ S.Gamma0Cell w ∧ ¬ S.Gamma1Cell w ∧ ¬ S.PiDom w ∧
        (∀ h : S.NDom w, S.N ⟨w, h⟩ = true) ∧ (¬ S.NDom w → obs ≠ some false) := by
  constructor
  · intro h
    unfold anchorValue at h
    split at h
    case isTrue h0 => cases h
    case isFalse h0 =>
      split at h
      case isTrue h1 => cases h
      case isFalse h1 =>
        split at h
        case isTrue hp => cases h
        case isFalse hp =>
          refine ⟨h0, h1, hp, ?_, ?_⟩
          · intro hn
            split at h
            case isTrue hn' =>
              cases hN : S.N ⟨w, hn'⟩
              · rw [hN] at h
                simp [cStored] at h
              · rfl
            case isFalse hn' => exact absurd hn hn'
          · intro hn hobs
            split at h
            case isTrue hn' => exact absurd hn' hn
            case isFalse hn' =>
              rw [hobs] at h
              simp [cObserved] at h
  · rintro ⟨h0, h1, hp, hN, hobs⟩
    unfold anchorValue
    simp only [h0, h1, hp, ↓reduceIte, ↓reduceDIte]
    by_cases hn : S.NDom w
    · simp only [hn, ↓reduceDIte]
      show cStored (S.N ⟨w, hn⟩) = none
      rw [hN hn]
      rfl
    · simp only [hn, ↓reduceDIte]
      cases obs with
      | none => rfl
      | some b =>
        cases b with
        | false => exact absurd rfl (hobs hn)
        | true => rfl

/-- A negative probe, in observable terms: the cell is off the stored cells(Γ_i), cells(Γ_{i+1}) and Π, its
stored N bit is `true` on dom(N), and off dom(N) the visitedness oracle answered `true`. -/
theorem probe_eq_none_iff (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (w : Cell)
    (k : Side) :
    probe R ov w k = none ↔
      ¬ R.erase.Gamma0Cell w ∧ ¬ R.erase.Gamma1Cell w ∧ ¬ R.erase.PiDom w ∧
        (∀ h : R.erase.NDom w, R.erase.N ⟨w, h⟩ = true) ∧ (∀ h : ¬ R.erase.NDom w, ov ⟨w, h⟩ = true) := by
  unfold probe
  rw [anchorValue_eq_none_iff]
  constructor
  · rintro ⟨h0, h1, hp, hN, hobs⟩
    refine ⟨h0, h1, hp, hN, ?_⟩
    intro h
    have := hobs h
    rw [obsOf_oracle R ov w h] at this
    cases hb : ov ⟨w, h⟩
    · exact absurd (by rw [hb]) this
    · rfl
  · rintro ⟨h0, h1, hp, hN, hov⟩
    refine ⟨h0, h1, hp, hN, ?_⟩
    intro h
    rw [obsOf_oracle R ov w h, hov h]
    intro e
    cases e

/-- **Semantic closure.** For a closed core trace at an actual block-aligned return, with a realising
refined record and BOTH oracles correct, every cell of the traced curve lies outside cells(Γ_i),
cells(Γ_{i+1}) and cells(Φ_i) and is visited at T_i. -/
theorem trace_closed_semantic {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (p₀ : LatticeHalfEdge) (fuel : Nat) (h : trace R o ov p₀ fuel = .closedWithoutCoreAnchor) (w : Cell)
    (s : Side) (hw : (tiling (lapIter i σ₀)).CurveConnected p₀ ⟨w, s⟩) :
    ¬ GammaCells σ₀ i w ∧ ¬ GammaCells σ₀ (i + 1) w ∧ ¬ AttachedCells σ₀ (i + 1) w ∧
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w = true := by
  have hp := trace_closed_certifies' hR hb o ho ov p₀ fuel h ⟨w, s⟩ hw
  obtain ⟨h0, h1, hpi, hN, hov'⟩ := (probe_eq_none_iff R ov w s).mp hp
  have hS := hR.erase_realises
  refine ⟨fun hg => h0 ((hS.gamma0_iff w).mpr hg), fun hg => h1 ((hS.gamma1_iff w).mpr hg), ?_, ?_⟩
  · intro hf
    exact hpi ⟨(hS.fosCell_iff w).mpr hf, h0, h1⟩
  · by_cases hn : R.erase.NDom w
    · rw [W_returnTime_visited σ₀ hb i, ← hS.N_eq w hn]
      exact hN hn
    · rw [← hov ⟨w, hn⟩]
      exact hov' hn

end TurmiteLean.Parity
