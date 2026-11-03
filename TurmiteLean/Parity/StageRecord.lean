import TurmiteLean.Parity.StoredArcs

/-!
# The stored record of a stage state, and the bridge from the actual return

`stageRecord σ V` is the stored record of a stage state — a symbol field σ with a visited set V — built from the
existing fields of `observeArcs` (`StoredArcs.lean`) with `lapIter i σ₀` replaced by σ, `lapIter (i + 1) σ₀` by
`lapSymbols σ` and the visited set by V. Neither `observeArcs` nor `StoredArcState` is changed. Timestamps, as in the
reviewed record: arcs0, c0, F0 and arcsAtt describe the stage σ (the T_i tiling at a return); arcs1, c1, F1 and
arcsFos describe the stage `lapSymbols σ` (T_{i+1}); N is V and π is the symbol parity of σ, each restricted to the
domain derived from the record's own arc fields.

`StoredArcState.mk_congr` is the congruence of stored-record literals: equal arc fields, equal counts and exchange
predicates, and N, π agreeing at every cell of their domains give equal records. The dependent domains are handled
as in the reviewed `RealisesArcs.eq_observeArcs`: the arc fields arcs0, arcs1 and arcsFos (on which the domains of N
and π depend) are substituted first, then the other fields, and only then are N and π compared as functions.

**The bridge** (`observeArcs_eq_stageRecord`): `observeArcs σ₀ i = stageRecord (lapIter i σ₀) (visitedIter i σ₀
emptyVisited)`. The four T_i fields and N, π agree definitionally. The four T_{i+1} fields of `observeArcs` are
stated at `lapIter (i + 1) σ₀`, which equals `lapSymbols (lapIter i σ₀)` by the reviewed `lapIter_succ'` (an
equation proved by induction, not a definitional unfolding, since `lapIter` recurses on its start). N and π, whose
domains are derived from the arc fields, are then compared through the congruence on those domains.
`stageRecord_piDom`: every cell of the record's Π domain carries a half-edge of a companion attached by the lap of
`lapSymbols σ`.

Not claimed: anything about runs, reachability or the operational layer; `stageRecord` is a semantic projection of
a stage state, not a constructor from stored data.
-/

namespace TurmiteLean.Parity

/-- **The stored record of a stage state** (σ, V): `observeArcs` with `lapIter i σ₀` replaced by σ,
`lapIter (i + 1) σ₀` by `lapSymbols σ` and the visited set by V. arcs0, c0, F0, arcsAtt describe σ; arcs1, c1, F1,
arcsFos describe `lapSymbols σ`; N and π are V and the symbol parity of σ on the record's derived domains. -/
noncomputable def stageRecord (σ : SymbolField) (V : Cell → Bool) : StoredArcState where
  arcs0 := arcsOf (tiling σ) (OnGamma σ)
  c0 := visitCount σ
  F0 := Exchanged σ
  arcsAtt := arcsOf (tiling σ) (OnCompanion σ)
  arcs1 := arcsOf (tiling (lapSymbols σ)) (OnGamma (lapSymbols σ))
  c1 := visitCount (lapSymbols σ)
  F1 := Exchanged (lapSymbols σ)
  arcsFos := arcsOf (tiling (lapSymbols σ)) (OnCompanion (lapSymbols σ))
  N := fun x => V x.val
  π := fun x => parity (σ x.val)

/-- **Congruence of stored-record literals.** Equal arc fields, counts and exchange predicates, with N and π equal
at every cell of their domains (each membership proof taken in its own record), give equal records. The arc fields
arcs0, arcs1, arcsFos are substituted first — the domains of N and π depend on them — then the other fields; N and
π are then functions on one domain and are compared by `funext`. -/
theorem StoredArcState.mk_congr {A0 A0' Aatt Aatt' A1 A1' Afos Afos' : ArcSet} {c0 c0' c1 c1' : Cell → Nat}
    {F0 F0' F1 F1' : Cell → Prop}
    {N : {x : Cell // ObsN (arcHalfEdges A0) (arcHalfEdges A1) (arcHalfEdges Afos) x} → Bool}
    {N' : {x : Cell // ObsN (arcHalfEdges A0') (arcHalfEdges A1') (arcHalfEdges Afos') x} → Bool}
    {π : {x : Cell // ObsPi (arcHalfEdges A0) (arcHalfEdges A1) (arcHalfEdges Afos) x} → Parity}
    {π' : {x : Cell // ObsPi (arcHalfEdges A0') (arcHalfEdges A1') (arcHalfEdges Afos') x} → Parity}
    (h0 : A0 = A0') (hA : Aatt = Aatt') (h1 : A1 = A1') (hF : Afos = Afos')
    (hc0 : c0 = c0') (hF0 : F0 = F0') (hc1 : c1 = c1') (hF1 : F1 = F1')
    (hN : ∀ (x : Cell) (hx : ObsN (arcHalfEdges A0) (arcHalfEdges A1) (arcHalfEdges Afos) x)
      (hx' : ObsN (arcHalfEdges A0') (arcHalfEdges A1') (arcHalfEdges Afos') x), N ⟨x, hx⟩ = N' ⟨x, hx'⟩)
    (hπ : ∀ (x : Cell) (hx : ObsPi (arcHalfEdges A0) (arcHalfEdges A1) (arcHalfEdges Afos) x)
      (hx' : ObsPi (arcHalfEdges A0') (arcHalfEdges A1') (arcHalfEdges Afos') x), π ⟨x, hx⟩ = π' ⟨x, hx'⟩) :
    StoredArcState.mk A0 c0 F0 Aatt A1 c1 F1 Afos N π =
      StoredArcState.mk A0' c0' F0' Aatt' A1' c1' F1' Afos' N' π' := by
  subst h0 h1 hF
  subst hA hc0 hF0 hc1 hF1
  have eN : N = N' := funext fun x => hN x.val x.property x.property
  have eπ : π = π' := funext fun x => hπ x.val x.property x.property
  subst eN eπ
  rfl

/-- **The bridge: the actual return's record is the stage record of the actual stage state.**
`observeArcs σ₀ i = stageRecord (lapIter i σ₀) (visitedIter i σ₀ emptyVisited)`. The T_i fields (arcs0, c0, F0,
arcsAtt) agree definitionally; the T_{i+1} fields (arcs1, c1, F1, arcsFos) are stated by `observeArcs` at
`lapIter (i + 1) σ₀` and by `stageRecord` at `lapSymbols (lapIter i σ₀)`, equal by the reviewed `lapIter_succ'`
(the i+1 timestamp); N and π are the visited set and the symbol parity at T_i on the domains derived from the arc
fields, compared through `StoredArcState.mk_congr` after the arc fields are identified (the dependent domains). -/
theorem observeArcs_eq_stageRecord (σ₀ : SymbolField) (i : Nat) :
    observeArcs σ₀ i = stageRecord (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) := by
  refine StoredArcState.mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rw [lapIter_succ' i σ₀]
  · rw [lapIter_succ' i σ₀]
  · rfl
  · rfl
  · rw [lapIter_succ' i σ₀]
  · rw [lapIter_succ' i σ₀]
  · intro _ _ _
    rfl
  · intro _ _ _
    rfl

/-- **The Π domain of a stage record lies on the fossils.** Every cell of the record's Π domain (the stored
fossil cells off both origin curves) carries a half-edge of a companion attached by the lap of `lapSymbols σ`
(through the reviewed `arcHalfEdges_arcsOf` with `onCompanion_mateClosed`). -/
theorem stageRecord_piDom (σ : SymbolField) (V : Cell → Bool) (x : Cell) (hx : (stageRecord σ V).erase.PiDom x) :
    CompanionCell (lapSymbols σ) x := by
  obtain ⟨⟨s, hs⟩, _, _⟩ := hx
  exact ⟨s, (arcHalfEdges_arcsOf (tiling (lapSymbols σ)) (OnCompanion (lapSymbols σ))
    (onCompanion_mateClosed (lapSymbols σ)) ⟨x, s⟩).mp hs⟩

end TurmiteLean.Parity
