# Phase II closure — reconciliation issues and manuscript proposals

This is a new coverage assessment after accepted D4b. Earlier closure documents and D0–D4b reports remain historical, byte-identical records. Every wording change below is **PROPOSAL — NOT APPLIED**. Exact manuscript ranges, Lean names and kernel types are in [the correspondence](phase2_closure_manuscript_correspondence.md); claim IDs C01–C33 refer to its register.

## R1 — Highest priority: distinguish full-Q orbit pairs from native interval orbits

MECHANISM §12gm P1, lines 17851–17864, correctly states two full-Q orbits per S/R component. P4, lines 17900–17911, still calls Q_D orbits pieces/companions and uses full-Q restricted cycles as reconstructed curves without identifying pairs or restricting to entries. D1/D2 now prove the canonical 2M carrier, and D4b proves its current-U counterpart. The old I3 implementation gap is resolved; the manuscript notation still needs repair. Claims C04–C06.

**Proposal:** use Qhat-orbits for pieces and reconstructed curves. Alternatively say “unordered pairs of full-Q orbits” throughout the full-port formulation, or explicitly restrict to entries. A parallel S/R edge gives two full-Q fixed points and one native fixed interval; fixed points must be counted as orbits. No hypergraph restriction theorem has yet been formalised.

## R2 — High priority: state termination, full-F agreement and the population boundary

The general construction fixes T,F,h once. Physical interpretation of the current U quotient additionally requires `AgreeOutside T U F`; the algebra itself does not. C2 transports termination and the segment matching, so no new termination assumption is needed. MECHANISM P2's corrected full-F reading and referee4 §2.2 are supported by D4b. Claims C02,C11,C20–C23,C31,C33; previous I1,I2,I6 remain relevant.

**Proposal:** every intermediate quotient counts all U-curves meeting the fixed F, including untouched curves avoiding the switched subset. Do not shrink the carrier to F′. Before applying a minus-one origin correction or substituting #attached/#Born, separately establish the Lost/Born/origin and eligibility bridges on the proper nonempty LLRR lap branch. F empty has zero affected/native classes. Lean does not prove finite rotor support or the actual LLRR process implies h.

## R3 — High priority: entry end, exit start and the two composition sides

D1/D4b use the unique entry endpoint as the interval end and the S-partner exit as its start. Forward entry traversal is Q; forward exit traversal is Q inverse. D4b independently defines end/right and start/left factors. The actual adjacent example has right (AB) and left (BD), and proves unequal relatives, wrong left/end update, and wrong end-conjugation update. Claims C07–C10,C13–C18.

**Proposal:** keep four typed objects separate: full-port κ, entry restriction t, exit restriction u, and their end/start interval transports. Write π_toggle=π τ_end=λ_start π and λ_start=π τ_end π inverse. The latter is factor conjugacy; it is not successor conjugacy. Do not descend κ or Q through arbitrary S-edge representatives. The κ obstruction is kernel proved; the Q-specific obstruction is a separately labelled paper derivation here.

## R4 — High priority: commute only within a specified label family

Each fixed endpoint family commutes at distinct cells by disjoint support through one fixed endpoint bijection. D4b proves list-permutation invariance of the ordered products, beyond equality of final tilings. Mixed end/start factors fail to commute in the actual adjacent example. Current curve-class counts can change, even though interval labels stay fixed. Claims C17–C19.

**Proposal:** define the chronological right product and reverse chronological left product explicitly. A common relabelling preserves commutation; unrelated relabellings require their own maps. Do not call changing curve-orbit classes the fixed 2M label carrier. Repeated-toggle parity refinements and partial-F degree-two contraction remain separate from the duplicate-free Order implementation.

## R5 — High priority: boxes, diameter and bins are different claims

D3 verifies exact integer extrema of arc-supporting cells and their component-specific exchanged-cell contributions, transferred from C1. It does not define inclusive diameter or power-of-two bins. S5′'s loose box-extension phrase and P5's header still risk implying any strict box growth changes a bin; corrected P5 body and referee4 §2.5 require a threshold crossing. Claims C24–C27,C29,C31; previous I5 is narrowed, not erased.

**Proposal:** specify raw interval boxes plus associated exchanged-cell points. Empty raw support has an empty optional box. Strict box enlargement can preserve diameter, and a larger inclusive diameter can stay in the same bin. The paper arithmetic examples in C27 illustrate both distinctions and are not claimed as newly verified legal-companion counterexamples. The literal endpoint-bundled beta-hat API and either-full-Q-orbit decoration presentation are related paper consequences, not separately named kernel declarations.

S-normalisation can move to another exchanged cell across an empty interval. D3's same-cell witness correctly uses the physical R-pair. Do not use S-normalisation alone to infer unchanged cell coordinates. D3 boxes are for the final quotient; a current-U orbit-box theorem is unformalised.

## R6 — Medium priority: the referee4 blind local-arrow typo

The blind derivation P2(a), lines 124–139, defines R_old={ab,cd}, R={ad,bc}, but its parenthetical arrows at line 134 use the wrong intermediate partners. Correct chains are a→R d→R_old c and b→R c→R_old d. The double-transposition result is correct, and the corrected MECHANISM P2 calculation agrees with the kernel tile table. Claim C32. **Proposal:** fix only those arrows after manuscript review; no reference file is changed here.

## R7 — Medium priority: superseded midpoint wording and shared cells

MECHANISM §§12gj/12gm headings still say version 1 while corrected bodies specify v2. The corrected graph vertices are 4M tagged cell-side ports; empty S-edges retain components entirely in F. The expanded midpoint graph must be separately defined if kept. Referee3's midpoint blind convention is superseded. Claims C01,C04,C12.

**Proposal:** use the corrected half-edge model consistently. Do not drop empty intervals or merge distinct arc/interval identities because their cell coordinates coincide. The corrected P4 statement separates interval/half-edge partitions from possibly shared F-cell coordinates; D1–D4b verify the general identity distinction, not the hypergraph interpretation.

## R8 — Scope: what Phase II closes and what it does not

The old I8 list is partly superseded: canonical Qhat, native orbit reconstruction, interval support/boxes and physical end/start factorisation are now kernel verified. Their exact assumptions are in C01–C25. General local routing is verified, but Γ/companion/site indexing is not. Claims C28–C33 remain outside the formal core.

**Proposal:** publication claims should say “finite Truchet interval-permutation, exact cell-box and physical-switch programme under eventual return,” followed by an explicit list of unformalised interfaces: Lost/Born/origin, Γ/companion visit labels, whole-companion retention, legal-realisation minimality, attachment hypergraphs, Jordan/chord arguments, flanking/bin criteria, current boxes, probability laws and scaling exponents. Referee derivations and numerical validations do not fill these kernel gaps. D5 has not begun.

## Disposition and provenance

No new Lean defect or need for a stronger hypothesis was identified in the accepted interfaces. This is a source-level mathematical reconciliation, not a second independent proof checker or a verification of research simulation results. The new closure audit reruns the existing Lean kernel against frozen exact types/dependencies. Its provenance is recorded separately from the accepted historical D1–D4b audits.

An initial **new closure manifest** captured a truncated tool response, causing a preservation guard to reject its malformed digest before any build. The mathematical source still matched its committed blob and accepted D4b digest. Only the new manifest was regenerated directly on disk; [the capture incident](phase2_closure_evidence/preflight_capture_incident.json) records the failure and resolution. Historical evidence and every pre-existing file remain unchanged.
