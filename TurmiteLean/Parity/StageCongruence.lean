import TurmiteLean.Parity.ChangeClassification
import TurmiteLean.Parity.StageRecord

/-!
# Stage-record congruence (L7′ of Appendix C of `docs/m6_finite_reduction_audit_report.md`)

For ARBITRARY symbol fields σ and σ′ and one common visited field V, `stageRecord_congr` proves
`stageRecord σ' V = stageRecord σ V` from four equalities only: the current tilings (`tiling σ' = tiling σ`), the
current exchange sets (`Exchanged σ' = Exchanged σ`), the exchange sets after one lap
(`Exchanged (lapSymbols σ') = Exchanged (lapSymbols σ)`) and the symbol parities on the Π-domain of
`stageRecord σ V`. Its statement is the Appendix C statement L7′ verbatim; no hypothesis is strengthened.

Derived, not assumed, by the reviewed extraction lemmas of `ChangeClassification.lean`: the four arc fields — arcs0
and arcsAtt in the current tiling (`onGamma_eq_of_tiling`, `onCompanion_eq_of`), arcs1 and arcsFos in the lapped
tiling, which is equal because the tilings and the current exchange sets are (`tiling_lap_eq_of`), through
`onGamma_eq_of_tiling` and `onCompanion_eq_of` at the lapped fields — and the visit counts c0 and c1
(`visitCount_eq_of_tiling` at both stages). The assembly is the reviewed `StoredArcState.mk_congr`, by the pattern of
`stageRecord_toggleOn` (`ComponentToggle.lean`): the arc fields are substituted BEFORE N and π are compared, and π is
compared at each cell of the dependent domain with each membership proof taken in its own record; N needs nothing
(both records read the same V). Equality of the records, or of their dependent domains, is never assumed:
`stageRecord_congr_piDom` derives the equality of the two Π-domains from the arc-field equalities alone, with no
parity hypothesis.

No actual-return, blankness, oddness, certificate or reflection hypothesis is used; σ and σ′ are arbitrary.
-/

namespace TurmiteLean.Parity

/-- **The Π-domains of two stage records coincide** when the current tilings, the current exchange sets and the
exchange sets after one lap agree. The Π-domain is derived from the arc fields arcs0, arcs1 and arcsFos; arcs0 is
equal by `onGamma_eq_of_tiling`, and arcs1 and arcsFos live in the lapped tiling, equal by `tiling_lap_eq_of`, through
`onGamma_eq_of_tiling` and `onCompanion_eq_of` at the lapped fields. No parity hypothesis, no visited-set hypothesis
(the Π-domain does not read V). -/
theorem stageRecord_congr_piDom (σ σ' : SymbolField) (V : Cell → Bool) (h : tiling σ' = tiling σ)
    (hE : Exchanged σ' = Exchanged σ) (hE1 : Exchanged (lapSymbols σ') = Exchanged (lapSymbols σ)) (x : Cell) :
    (stageRecord σ' V).erase.PiDom x ↔ (stageRecord σ V).erase.PiDom x := by
  have h1 : tiling (lapSymbols σ') = tiling (lapSymbols σ) := tiling_lap_eq_of h hE
  have e0 : arcsOf (tiling σ') (OnGamma σ') = arcsOf (tiling σ) (OnGamma σ) := by
    rw [h, onGamma_eq_of_tiling h]
  have e1 : arcsOf (tiling (lapSymbols σ')) (OnGamma (lapSymbols σ')) =
      arcsOf (tiling (lapSymbols σ)) (OnGamma (lapSymbols σ)) := by
    rw [h1, onGamma_eq_of_tiling h1]
  have eF : arcsOf (tiling (lapSymbols σ')) (OnCompanion (lapSymbols σ')) =
      arcsOf (tiling (lapSymbols σ)) (OnCompanion (lapSymbols σ)) := by
    rw [onCompanion_eq_of h1 hE1, h1]
  show ObsPi (arcHalfEdges (arcsOf (tiling σ') (OnGamma σ')))
      (arcHalfEdges (arcsOf (tiling (lapSymbols σ')) (OnGamma (lapSymbols σ'))))
      (arcHalfEdges (arcsOf (tiling (lapSymbols σ')) (OnCompanion (lapSymbols σ')))) x ↔
    ObsPi (arcHalfEdges (arcsOf (tiling σ) (OnGamma σ)))
      (arcHalfEdges (arcsOf (tiling (lapSymbols σ)) (OnGamma (lapSymbols σ))))
      (arcHalfEdges (arcsOf (tiling (lapSymbols σ)) (OnCompanion (lapSymbols σ)))) x
  rw [e0, e1, eF]

/-- **L7′ — congruence of stage records** (Appendix C, verbatim). For arbitrary σ, σ′ and a common V: equal current
tilings, equal current exchange sets, equal exchange sets after one lap and equal symbol parities on the Π-domain of
`stageRecord σ V` give equal stage records, all ten fields included. Through `StoredArcState.mk_congr`, in its order:
arcs0 (`onGamma_eq_of_tiling`), arcsAtt (`onCompanion_eq_of`), arcs1 and arcsFos (the lapped tilings equal by
`tiling_lap_eq_of`, then `onGamma_eq_of_tiling` and `onCompanion_eq_of` with the second exchange sets) — the arc fields
first — then c0 and c1 (`visitCount_eq_of_tiling` at both stages), F0 and F1 (the exchange-set hypotheses), N
(the common V) and π (the parity hypothesis at each cell of the σ-side Π-domain, the σ′-side membership carried by
the congruence itself). No actual-return, blankness, oddness, certificate or reflection hypothesis. -/
theorem stageRecord_congr (σ σ' : SymbolField) (V : Cell → Bool) (h : tiling σ' = tiling σ)
    (hE : Exchanged σ' = Exchanged σ) (hE1 : Exchanged (lapSymbols σ') = Exchanged (lapSymbols σ))
    (hπ : ∀ x : Cell, (stageRecord σ V).erase.PiDom x → parity (σ' x) = parity (σ x)) :
    stageRecord σ' V = stageRecord σ V := by
  have h1 : tiling (lapSymbols σ') = tiling (lapSymbols σ) := tiling_lap_eq_of h hE
  refine StoredArcState.mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show arcsOf (tiling σ') (OnGamma σ') = arcsOf (tiling σ) (OnGamma σ)
    rw [h, onGamma_eq_of_tiling h]
  · show arcsOf (tiling σ') (OnCompanion σ') = arcsOf (tiling σ) (OnCompanion σ)
    rw [onCompanion_eq_of h hE, h]
  · show arcsOf (tiling (lapSymbols σ')) (OnGamma (lapSymbols σ')) =
      arcsOf (tiling (lapSymbols σ)) (OnGamma (lapSymbols σ))
    rw [h1, onGamma_eq_of_tiling h1]
  · show arcsOf (tiling (lapSymbols σ')) (OnCompanion (lapSymbols σ')) =
      arcsOf (tiling (lapSymbols σ)) (OnCompanion (lapSymbols σ))
    rw [onCompanion_eq_of h1 hE1, h1]
  · exact visitCount_eq_of_tiling h
  · exact hE
  · exact visitCount_eq_of_tiling h1
  · exact hE1
  · intro _ _ _
    rfl
  · intro x _ hx'
    show parity (σ' x) = parity (σ x)
    exact hπ x hx'

end TurmiteLean.Parity
