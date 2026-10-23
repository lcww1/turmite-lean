import TurmiteLean.Parity.Gamma3Coverage

/-!
# The instrumented T_{i+3} geometry lookup for the lap-(i+3) fossils

Node (9) of the frozen `M6_DEPENDENCY_GRAPH.md` traces curves of the T_{i+3} tiling — the tiling BEFORE lap
i+3 — from the canonical sites of the reviewed node-(8) pipeline. The geometry comes from three sources, in a
fixed precedence, with the restricted T_i rotor oracle as the one external input:

1. **the captured bundle** `l` (the reconstructed Γ_{i+2} arcs and the completed companion arcs of the reviewed
   node-(5)/(6) execution), read through the SAME T_{i+3} table the Γ_{i+3} replay used — `tile3 l (exchangeSet2
   R D)`, the captured T_{i+2} tile switched on the reconstructed F_{i+2}; a bundle cell is never queried;
2. **the stored record on the original material** `R.Material`: the recovered T_{i+2} rotor `materialRotor2`,
   reconciled to T_{i+3} by `reconcile2` — switched exactly on the reconstructed F_{i+2}, never on F_{i+3}
   (the wrong time); no question;
3. **the restricted T_i rotor oracle** outside the ORIGINAL material: one rotor question whose answer is taken
   as the T_{i+3} rotor — for genuine data by the existing no-flip fact `rotor_offMaterial` (a cell off the
   material is untouched by laps i, i+1 and i+2; `tile_offMaterial` restates it for tiles); the captured
   geometry enlarges no oracle domain.

Proved for arbitrary records, bundles and oracle functions: exact projection and the branch equations
(`lookupTile3Q_fst`, `lookupTile3Q_captured`, `lookupTile3Q_material`, `lookupTile3Q_oracle`), no question
where the captured or the stored geometry supplies the tile (`lookupTile3Q_noQuery`), every question a rotor
question outside the original material and off the carrier (`lookupTile3Q_rotorOnly`,
`lookupTile3Q_rotorOutside`, `lookupTile3Q_lawful`), the local event bound (`lookupTile3Q_length`) and
finite-footprint determinism (`lookupTile3Q_det`, `lookupTile3Q_noQuery_ext`). No visitedness or parity
question, no blank, axis or residual input occurs.

For genuine pipeline data — the bundle of the reviewed execution at an actual return of a block-aligned start
realising the record, with a presentation and a correct T_i oracle — the three sources are compatible and carry
the right timestamps: the captured table is the actual T_{i+3} tile on the carrier (`tile3_bundle`), a material
cell off the carrier is off Γ_{i+2} so its stored tile needs no switch (`off_carrier_not_exchanged`,
`reconcile2_off_carrier`), every emitted answer is both the T_i and the T_{i+3} rotor of its cell
(`lookupTile3Q_answer_timestamps`), and the lookup tiling is the actual T_{i+3} tiling (`lookupTile3Q_tile_eq`,
`lookupTiling3_eq`).
-/

namespace TurmiteLean.Parity
open Classical

section Lookup
variable (R : StoredArcState) (D : List Cell) (l : List StoredArc) (o : {c : Cell // ¬ R.Material c} → Rotor)

/-- Reconciliation of a stored T_{i+2} tile to T_{i+3}: switched exactly on the reconstructed F_{i+2}. -/
noncomputable def reconcile2 (x : Cell) (t : Tile) : Tile := if exchangeSet2 R D x then t.switch else t

theorem reconcile2_of (x : Cell) (t : Tile) (h : exchangeSet2 R D x) : reconcile2 R D x t = t.switch := by
  simp only [reconcile2, h, ↓reduceIte]

theorem reconcile2_of_not (x : Cell) (t : Tile) (h : ¬ exchangeSet2 R D x) : reconcile2 R D x t = t := by
  simp only [reconcile2, h, ↓reduceIte]

/-- The instrumented T_{i+3} tile lookup with deterministic precedence: the captured bundle at its cells, then
the reconciled stored record on the material, then the restricted T_i oracle (one rotor question). -/
noncomputable def lookupTile3Q (x : Cell) : Tile × List Query :=
  match tile3 l (exchangeSet2 R D) x with
  | some t => (t, [])
  | none =>
    if h : R.Material x then (reconcile2 R D x (Tile.ofRotor (oddColour x) (R.materialRotor2 x h)), [])
    else (Tile.ofRotor (oddColour x) (o ⟨x, h⟩), [.rotor x (o ⟨x, h⟩)])

/-- The T_{i+3} tiling as the lookups see it. -/
noncomputable def lookupTiling3 : Configuration := fun x => (lookupTile3Q R D l o x).1

/-- **Exact projection**: the looked-up tile is the tile of the lookup tiling. -/
theorem lookupTile3Q_fst (x : Cell) : (lookupTile3Q R D l o x).1 = lookupTiling3 R D l o x := rfl

/-! ### Branch equations -/

theorem lookupTile3Q_captured (x : Cell) (t : Tile) (h : tile3 l (exchangeSet2 R D) x = some t) :
    lookupTile3Q R D l o x = (t, []) := by
  simp only [lookupTile3Q, h]

theorem lookupTile3Q_material (x : Cell) (hc : tile3 l (exchangeSet2 R D) x = none) (hm : R.Material x) :
    lookupTile3Q R D l o x = (reconcile2 R D x (Tile.ofRotor (oddColour x) (R.materialRotor2 x hm)), []) := by
  simp only [lookupTile3Q, hc, hm, ↓reduceDIte]

theorem lookupTile3Q_oracle (x : Cell) (hc : tile3 l (exchangeSet2 R D) x = none) (hm : ¬ R.Material x) :
    lookupTile3Q R D l o x = (Tile.ofRotor (oddColour x) (o ⟨x, hm⟩), [.rotor x (o ⟨x, hm⟩)]) := by
  simp only [lookupTile3Q, hc, hm, ↓reduceDIte]

/-- The captured table is defined exactly on the carrier. -/
theorem tile3_of_mem_carrier (x : Cell) (h : x ∈ carrier l) : ∃ t, tile3 l (exchangeSet2 R D) x = some t := by
  cases hc : tile3 l (exchangeSet2 R D) x with
  | none => exact absurd h ((tile3_none_iff l _ x).mp hc)
  | some t => exact ⟨t, rfl⟩

theorem lookupTile3Q_snd_captured (x : Cell) (h : x ∈ carrier l) : (lookupTile3Q R D l o x).2 = [] := by
  obtain ⟨t, ht⟩ := tile3_of_mem_carrier R D l x h
  rw [lookupTile3Q_captured R D l o x t ht]

theorem lookupTile3Q_snd_material (x : Cell) (hm : R.Material x) : (lookupTile3Q R D l o x).2 = [] := by
  cases hc : tile3 l (exchangeSet2 R D) x with
  | some t => rw [lookupTile3Q_captured R D l o x t hc]
  | none => rw [lookupTile3Q_material R D l o x hc hm]

theorem lookupTile3Q_snd_oracle (x : Cell) (hc : x ∉ carrier l) (hm : ¬ R.Material x) :
    (lookupTile3Q R D l o x).2 = [.rotor x (o ⟨x, hm⟩)] := by
  rw [lookupTile3Q_oracle R D l o x ((tile3_none_iff l _ x).mpr hc) hm]

/-- **No question where the captured or the stored geometry supplies the tile.** -/
theorem lookupTile3Q_noQuery (x : Cell) (h : x ∈ carrier l ∨ R.Material x) : (lookupTile3Q R D l o x).2 = [] := by
  rcases h with h | h
  · exact lookupTile3Q_snd_captured R D l o x h
  · exact lookupTile3Q_snd_material R D l o x h

/-- **Every question is a rotor question at a cell outside the original material and off the carrier**, with
the oracle's own answer. -/
theorem lookupTile3Q_rotorOnly (x : Cell) :
    ∀ q ∈ (lookupTile3Q R D l o x).2, ∃ hm : ¬ R.Material x, x ∉ carrier l ∧ q = .rotor x (o ⟨x, hm⟩) := by
  intro q hq
  by_cases hc : x ∈ carrier l
  · rw [lookupTile3Q_snd_captured R D l o x hc] at hq
    cases hq
  · by_cases hm : R.Material x
    · rw [lookupTile3Q_snd_material R D l o x hm] at hq
      cases hq
    · rw [lookupTile3Q_snd_oracle R D l o x hc hm, List.mem_singleton] at hq
      exact ⟨hm, hc, hq⟩

theorem lookupTile3Q_rotorOutside (x : Cell) : ∀ q ∈ (lookupTile3Q R D l o x).2, q.RotorOutside R := by
  intro q hq
  obtain ⟨hm, _, rfl⟩ := lookupTile3Q_rotorOnly R D l o x q hq
  exact hm

theorem lookupTile3Q_lawful (x : Cell) : ∀ q ∈ (lookupTile3Q R D l o x).2, q.Lawful R :=
  fun q hq => Query.lawful_of_rotorOutside R q (lookupTile3Q_rotorOutside R D l o x q hq)

/-- **Local event bound**: at most one query event per lookup. -/
theorem lookupTile3Q_length (x : Cell) : (lookupTile3Q R D l o x).2.length ≤ 1 := by
  by_cases hc : x ∈ carrier l
  · rw [lookupTile3Q_snd_captured R D l o x hc]
    exact Nat.zero_le 1
  · by_cases hm : R.Material x
    · rw [lookupTile3Q_snd_material R D l o x hm]
      exact Nat.zero_le 1
    · rw [lookupTile3Q_snd_oracle R D l o x hc hm]
      exact Nat.le_refl 1

/-- A cell whose tile the captured or the stored geometry supplies is independent of the oracle. -/
theorem lookupTile3Q_noQuery_ext (o' : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (h : x ∈ carrier l ∨ R.Material x) : lookupTile3Q R D l o x = lookupTile3Q R D l o' x := by
  rcases h with h | h
  · obtain ⟨t, ht⟩ := tile3_of_mem_carrier R D l x h
    rw [lookupTile3Q_captured R D l o x t ht, lookupTile3Q_captured R D l o' x t ht]
  · cases hc : tile3 l (exchangeSet2 R D) x with
    | some t => rw [lookupTile3Q_captured R D l o x t hc, lookupTile3Q_captured R D l o' x t hc]
    | none => rw [lookupTile3Q_material R D l o x hc h, lookupTile3Q_material R D l o' x hc h]

/-- **Finite-footprint determinism**: an oracle returning the recorded answer on the recorded question gives
the same tile and the same transcript. -/
theorem lookupTile3Q_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (h : ∀ q ∈ (lookupTile3Q R D l o x).2, q.AgreesRotor R o') : lookupTile3Q R D l o' x = lookupTile3Q R D l o x := by
  by_cases hc : x ∈ carrier l
  · exact (lookupTile3Q_noQuery_ext R D l o o' x (Or.inl hc)).symm
  · by_cases hm : R.Material x
    · exact (lookupTile3Q_noQuery_ext R D l o o' x (Or.inr hm)).symm
    · rw [lookupTile3Q_snd_oracle R D l o x hc hm] at h
      have hq : (Query.rotor x (o ⟨x, hm⟩)).AgreesRotor R o' := h _ (List.mem_singleton.mpr rfl)
      have he : o' ⟨x, hm⟩ = o ⟨x, hm⟩ := hq hm
      have hn : tile3 l (exchangeSet2 R D) x = none := (tile3_none_iff l _ x).mpr hc
      rw [lookupTile3Q_oracle R D l o x hn hm, lookupTile3Q_oracle R D l o' x hn hm, he]

/-- The local T_{i+3} step through the looked-up tile — exit through the tile mate, then cross — is the
`curveGraph.Q` of the lookup tiling. -/
theorem lookupTile3Q_step (e : LatticeHalfEdge) :
    cross ⟨e.cell, (lookupTile3Q R D l o e.cell).1.mate e.side⟩ = (lookupTiling3 R D l o).curveGraph.Q e := rfl

end Lookup

/-! ## Genuine pipeline data: compatibility and timestamps -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Derived untouchedness outside the old material**: the T_{i+3} tile of a cell off the material is its T_i
tile (`rotor_offMaterial`: untouched by laps i, i+1 and i+2). -/
theorem tile_offMaterial (hR : RealisesArcs R σ₀ i) (x : Cell) (hx : ¬ R.Material x) :
    tiling (lapIter (i + 3) σ₀) x = tiling (lapIter i σ₀) x := by
  rw [tiling_apply, tiling_apply, (hR.rotor_offMaterial x hx).2.2]

/-- A cell of Γ_{i+2} lies in the carrier of every bundle of the pipeline: the reconstructed arcs are always
part of it. -/
theorem gamma2_cell_carrier (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (rs : List SiteReceipt) (x : Cell) (hx : GammaCell (lapIter (i + 2) σ₀) x) :
    x ∈ carrier (gamma3Bundle R D rs) := by
  obtain ⟨s, hs⟩ := hx
  refine (mem_carrier _ x).mpr ⟨⟨x, (tiling (lapIter (i + 2) σ₀) x).corner s⟩, ?_, rfl⟩
  unfold gamma3Bundle
  exact List.mem_append.mpr (Or.inl ((arcs_iff hR hb hD _).mpr ⟨s, hs, rfl⟩))

/-- A cell off the carrier is not exchanged by lap i+2 (the reconstructed set, exactly). -/
theorem off_carrier_not_exchanged (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (rs : List SiteReceipt) (x : Cell) (hx : x ∉ carrier (gamma3Bundle R D rs)) : ¬ exchangeSet2 R D x := by
  intro hF
  have hex : Exchanged (lapIter (i + 2) σ₀) x := (exchanged_iff' hR hb hD x).mp hF
  have hg : GammaCell (lapIter (i + 2) σ₀) x := (gammaCell_iff _ x).mpr (by
    rcases (exchanged_iff _ x).mp hex with ⟨h1, _⟩ | h2 <;> omega)
  exact hx (gamma2_cell_carrier hR hb hD rs x hg)

/-- **Compatibility with the record**: a material cell off the carrier is off Γ_{i+2}, so its stored T_{i+2}
tile needs no switch — the reconciliation is the identity there. -/
theorem reconcile2_off_carrier (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (rs : List SiteReceipt) (x : Cell) (hx : x ∉ carrier (gamma3Bundle R D rs)) (t : Tile) :
    reconcile2 R D x t = t :=
  reconcile2_of_not R D x t (off_carrier_not_exchanged hR hb hD rs x hx)

/-- A cell off the carrier is untouched by lap i+2: its T_{i+3} tile is its T_{i+2} tile. -/
theorem tile3_off_carrier (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (rs : List SiteReceipt) (x : Cell) (hx : x ∉ carrier (gamma3Bundle R D rs)) :
    tiling (lapIter (i + 3) σ₀) x = tiling (lapIter (i + 2) σ₀) x := by
  have e3 : lapIter (i + 3) σ₀ = lapSymbols (lapIter (i + 2) σ₀) := lapIter_succ' (i + 2) σ₀
  rw [e3]
  exact tiling_lap_of_not _ x
    (fun hex => off_carrier_not_exchanged hR hb hD rs x hx ((exchanged_iff' hR hb hD x).mpr hex))

/-- **The looked-up tile is the actual T_{i+3} tile** for the bundle of the reviewed execution, under a correct
T_i oracle: the captured table on the carrier, the reconciled record on the material, the untouched T_i answer
elsewhere. -/
theorem lookupTile3Q_tile_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (x : Cell) :
    (lookupTile3Q R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o x).1 = tiling (lapIter (i + 3) σ₀) x := by
  by_cases hc : x ∈ carrier (gamma3Bundle R D (foldSites R o (siteListOf R D) b))
  · rw [lookupTile3Q_captured R D _ o x _ (tile3_bundle hR hb hD o ho b x hc)]
  · have hn : tile3 (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) (exchangeSet2 R D) x = none :=
      (tile3_none_iff _ _ x).mpr hc
    by_cases hm : R.Material x
    · rw [lookupTile3Q_material R D _ o x hn hm]
      show reconcile2 R D x (Tile.ofRotor (oddColour x) (R.materialRotor2 x hm)) = _
      rw [reconcile2_off_carrier hR hb hD _ x hc, hR.materialRotor2_eq x hm, ← tiling_apply,
        tile3_off_carrier hR hb hD _ x hc]
    · rw [lookupTile3Q_oracle R D _ o x hn hm]
      show Tile.ofRotor (oddColour x) (o ⟨x, hm⟩) = _
      have hi : o ⟨x, hm⟩ = rotorOf (lapIter i σ₀ x) := by
        rw [ho ⟨x, hm⟩, W_returnTime_symbols σ₀ hb i]
      rw [hi, ← (hR.rotor_offMaterial x hm).2.2, ← tiling_apply]

/-- The lookup tiling is the actual T_{i+3} tiling. -/
theorem lookupTiling3_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) :
    lookupTiling3 R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o = tiling (lapIter (i + 3) σ₀) := by
  funext x
  exact lookupTile3Q_tile_eq hR hb hD o ho b x

/-- **Timestamps.** Every emitted answer is the T_i rotor of its cell (the oracle's contract) and the T_{i+3}
rotor of that cell — the cell is outside the material, hence untouched by laps i, i+1 and i+2 — for ANY
bundle: the external answers never depend on the captured geometry's genuineness. -/
theorem lookupTile3Q_answer_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (D : List Cell)
    (l : List StoredArc) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (x : Cell) :
    ∀ q ∈ (lookupTile3Q R D l o x).2, ∃ r, q = .rotor x r ∧ ¬ R.Material x ∧ x ∉ carrier l ∧
      r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 3) σ₀ x) := by
  intro q hq
  obtain ⟨hm, hc, rfl⟩ := lookupTile3Q_rotorOnly R D l o x q hq
  have hi : o ⟨x, hm⟩ = rotorOf (lapIter i σ₀ x) := by
    rw [ho ⟨x, hm⟩, W_returnTime_symbols σ₀ hb i]
  exact ⟨o ⟨x, hm⟩, rfl, hm, hc, hi, hi.trans (hR.rotor_offMaterial x hm).2.2.symm⟩

end Actual

end TurmiteLean.Parity
