# Phase III closure — reconciliation issues and wording proposals

**BLOCKED — final protected-reference preservation failed.** `vant-hunts/MECHANISM.md` changed during this closure run: approved SHA-256 `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c`, observed SHA-256 `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995`. Its original 17,975-line prefix remains byte-identical to the approved file; 75 lines were appended (18,050 total), with observed modification time 2026-10-15 21:23:04 UTC. The agent did not write that tree. The other five designated reference hashes, all 3,404 accepted project files, HEAD, index and old tags remain unchanged. Fresh mathematical audits passed, but archival preparation must stop pending human reconciliation of the new whole-file reference version. The new hash is not adopted as an approved baseline. No staging, commit, tag or push is authorised or performed.

Every proposal below is **NOT APPLIED; requires human review**. Locations refer to the hash-frozen manuscript/referee files listed in the verification log. Historical specifications, reports and prior reconciliation documents remain unchanged. The exact new coverage and all kernel types are in the correspondence/catalogue.

No defect in the accepted Lean statements, changed foundation or need for a stronger mathematical hypothesis was found. Genuine source-wording mismatches are recorded separately from clarifications and unformalised bridges. Archive preparation does not approve these edits.

## R1 — Full-Q orbits versus native interval orbits

**Location:** MECHANISM §12gm P1, lines 17851–17864; P4(i)–(ii), lines 17900–17911; referee4 report verdict table/P4 and blind P4(d).

**Status:** mathematical notation correction needed in P4 if Q retains its defined 4M-port meaning. P1's factor-of-two statement is correct. P4's companions/pieces are single native entry/interval orbits, not single unrestricted Q-orbits; its displayed disjoint union of `cycles(Q|κ)` must count unordered orbit pairs or use the native restriction. Fixed points are included.

**Proposed wording:** “Let δ be the restriction of the Self-only interval successor to Γ labels. Its native orbits are the Γ pieces; the other native Self-only orbits are the untouched companions. The affected final curves are in bijection with the disjoint union, over attachment components κ, of native orbit classes of the restricted interval permutation.” Alternatively retain full Q and say “unordered pairs of Q-orbits” in every such formula.

**Evidence:** archived `componentOrbitPairBijection`; Phase II native interval reconstruction; `gammaPieceFullOrbitBijection`, `pieceOrbitDecomposition`, `pieceAffectedCurveDecomposition`, `gammaReturnOrbitBijection`. The P4 population reading still needs the separate origin/Born bridge in R10.

## R2 — Entry ends, exit starts and full-F intermediate carriers

**Location:** MECHANISM §12gm §0/P2/P3 and final answer, lines 17841–17849, 17866–17877, 17880–17898, 17946–17949; referee4 §§2.2,3.1–3.2.

**Status:** clarification supported by the kernel library, not a replacement orientation. The corrected full-F reading is already right. A general current U has a formal native permutation without agreement; its geometric reconstruction additionally requires `AgreeOutside T U F`.

**Proposed wording:** “Identify each surviving S-edge with its unique geometric entry endpoint e(I), its end; its start is the S-partner exit. The successor is edge_S(R_U(e(I))). Forward entry labels follow S∘R_U; forward exit-start labels follow R_U∘S. Keep the fixed full-F segment carrier through every partial switch; its curves meet F, including untouched curves avoiding the selected subset.”

Do not assert Q or a local port factor descends through arbitrary S-edge representatives. No new arbitrary-current box theorem follows from this clarification. The final-current/D3 quotient is an explicitly proved identity-on-intervals bijection, not a definitional equality of quotient types.

## R3 — Physical first return and factor order

**Location:** MECHANISM §12gm P3/P4, lines 17880–17917; the compression extension is made explicit by accepted D5b.4c-a/b rather than a separately named manuscript Ψ theorem.

**Status:** clarification/new explicit formulation. Define the first-positive return from physical final steps before stating its factorisation.

**Proposed wording:** “On Γ interval labels let Ψ be actual first-positive final return, of time 1 or 2. Let δ be the actual Self-only restricted successor and Θ the product of forward companion-site rotations transported to occupied Γ slots, identity elsewhere. Then Ψ=δ∘Θ and Ψ inverse=Θ inverse∘δ inverse.”

Repository `e.trans d` applies e first, then d. Companion factors commute with each other on disjoint slot carriers; commutation with δ is not asserted. Neither Θ nor Ψ generally induces a permutation of Γ pieces. The three-site inverse-direction and two-piece reverse-order/non-descent controls are kernel certificates; equal orbit counts do not certify pointwise order.

## R4 — One site versus the two ends of a companion interval

**Location:** MECHANISM §12gm answer, line 17949; referee4 report §3.3, lines 245–250, and §5 attack 4, lines 364–368.

**Status:** clarification, not refutation of the correctly qualified same-site theorem. `single_site_flanks_same_piece` proves the Γ incoming/outgoing intervals at one Single site lie in the same Self-only piece. It does not compare the two ends of one K interval.

**Proposed wording:** “At each singly passed site, its Γ incoming and outgoing intervals belong to one Self-only piece. The Γ predecessor at the start of a companion interval and the Γ successor at its other end may belong to different pieces.”

**Evidence:** two-piece I5 has L=I3, R=I1 on different Γ pieces but one final curve; its start/end cells are (0,1),(0,2). `two_piece_flank_pieces_distinct`, `two_piece_different_pieces_one_curve` and the S3 box certificates are exact physical Lean results.

## R5 — Attachment blocks are not individual final curves

**Location:** MECHANISM §12gm P4 and answer, lines 17903–17911,17939–17950; referee4 P4/locality claims.

**Status:** clarification and rejection of any stronger one-component/one-curve reading. A block carries a restricted permutation with possibly several native orbits. C1 proves two actual final curves in one block, including in the marked STAR model and after compression.

**Proposed wording:** “Final native classes map surjectively to attachment components. Each fibre is the native orbit quotient of a restricted permutation; no injectivity is asserted.”

The corrected manuscript's partition is of interval/half-edge identities, not F-cell coordinates. Distinct physical arcs at the same cell must remain distinct. D-first block locality applies after the complete Self-only stage; it does not assert preservation at every arbitrary chronological prefix of Self switches.

## R6 — P5 header and S5′ loose box-growth equivalence

**Location:** MECHANISM §12gm section heading, line 17839; §12gj S5′ reading, line 17696. Compare corrected §12gm P5 body, lines 17923–17932, and referee4 §2.5.

**Status:** mathematical correction. The header omits the raw companion interval and both site points from β⁺ and omits the threshold qualification. S5′'s sentence that a bin rises exactly when material extends outside the old box is false without a threshold test.

**Proposed header:** “The exact local comparator β⁺ includes the companion interval, its two actual Γ neighbours and both attachment-site cells; the final box contains β⁺. If β⁺ is in dyadic bin k, equality of bins holds exactly when the final inclusive diameter is below 2^(k+1).”

**Proposed S5′ reading:** “Whole retention supplies box containment. Strict box enlargement need not increase inclusive diameter or bin. For a nonempty contained comparator in bin k, promotion occurs exactly when final inclusive diameter reaches 2^(k+1).”

**Evidence:** `full_final_flanking_box`, `gamma_return_flanking_box`, `bin_equal_iff_threshold`, `dyadic_promotion_iff`; C1 strict box growth with D=4 unchanged, blank D=2→3 in bin 1, two-piece D=4→5 in bin 2. C3 shows physical attachment/additional support with no box growth at all.

## R7 — Exactly one bin needs both thresholds

**Location:** MECHANISM §12gm P5 reading, lines 17934–17935, “one bin above … exactly when … crosses the next power of two”.

**Status:** mathematical correction. Crossing the next threshold proves at least one-bin promotion, not exactly one. Retention alone supplies no upper bound.

**Proposed wording:** “For a nonempty contained comparator in bin k, promotion means D(final)≥2^(k+1); exactly one-bin promotion means 2^(k+1)≤D(final)<2^(k+2). Two or more bins means D(final)≥2^(k+2).”

**Evidence:** `dyadic_promotion_iff`, `dyadic_one_bin_iff`, `dyadic_multiple_bins_iff`. The empirical one-octave observation remains empirical; no typical-growth distribution is proved.

## R8 — Positioned boxes are not the maximum of constituent bins

**Location:** referee4 report §3.3, lines 258–261; MECHANISM §12gm answer, lines 17949–17950, unrestricted “no finer additivity” reading.

**Status:** mathematical correction of the report's literal “bin is a max over the cyclic word” if it means the maximum of individual interval bins; scope clarification of maximal irreducibility.

**Proposed wording:** “Take coordinate minima/maxima of the positioned supporting-cell boxes over the cyclic word, then compute its inclusive diameter and bin. This is a box join, not the maximum or sum of constituent bins. The attachment partition is the finest equivalence invariant under the specified base permutation and every individual selected factor.”

**Evidence:** `hull_not_max_constituent_bin` has two constituent point boxes in bin 0 but their hull in bin 3. `interaction_finest_common_invariant` states the actual minimal/common-invariance property. It is not an information-theoretic assertion against every possible encoding or data-dependent statistic.

## R9 — Referee blind local-arrow typo and version labels

**Location:** referee4 blind P2(a), line 134. With R_old={ab,cd}, R={ad,bc}, the written intermediate arrows do not use those pairings. MECHANISM P2's calculation is correct.

**Status:** local mathematical transcription correction. Replace by “a→R d→R_old c; b→R c→R_old d.” The double-transposition result is unchanged. Prior Phase II R6 already recorded this; it is still unapplied.

MECHANISM headings §§12gj/12gm, lines 17611/17839, say version 1 while their corrected bodies adopt v2. Label the bodies as corrected v2, with v1 retained only as history. Referee3's midpoint blind convention is superseded by the later half-edge repair; do not import its omissions of empty intervals into current formal claims.

## R10 — Explicit dynamical and geometric boundary

**Location:** MECHANISM §§12gj–12gn throughout, especially S1/S2/P1/P4 population equations; referee scope labels α/γ.

**Status:** coverage boundary, not an assertion that the paper's conditional claims are false. The library is about arbitrary finite Truchet exchange frames under eventual return; marking and STAR are supplied mathematical data. It does not identify these with a real LLRR lap.

**Suggested publication qualification:** “Lean verifies the stated finite reconstruction, attachment-block, return-compression and cell-box/threshold results under their explicit hypotheses. Identifying the selected Γ and exchange set of LLRR, proving STAR/termination from dynamics, locating origin and Born/Lost populations, defining E_k/A_k, deriving Jordan-side/chord claims, full old/intermediate support geometry and a scaling law require further bridges.”

Same-side noncrossing, the q=1+s2−2j_D chord interpretation and optional two-Self physical example remain paper/finite or deferred. Old-owner/whole-piece box comparators require proved retention and their own physical support bridges. C3 is a concrete newly certified support-retention example, not a universal whole-companion theorem.

## Verification and review disposition

The accepted 801-theorem/3,657-record mathematical environment passes the fresh current verifier. Historical failed audit attempts are preserved. The first new cold-copy trial exposed only a missing explicit Phase II aggregate build in the new reproduction protocol, not a rejected Lean theorem or changed baseline. Its corrected protocol and independent fresh copy are recorded in the verification log.

No frozen file is corrected, no whitelist is weakened, and no integrity exception is silently adopted. Prospective whitespace on all 2,533 accepted additions relative to HEAD passes. Final preparation status and the full allowlist are reported separately. All proposals above require review; none authorises a source/manuscript edit or commit.

## R11 — Final integrity blocker: append-only reference drift

The whole-file MECHANISM hash no longer equals the accepted/preflight hash. Read-only diagnosis confirms its original 17,975 lines are exactly the old bytes, followed by 75 new lines; the relevant previously assessed sections retain their original bytes/line positions. This does not invalidate the completed kernel proofs, but the user expressly required unchanged protected-reference preservation before release preparation. Work stops rather than silently updating the hash or assessing the newly appended material. Human review must reconcile/approve the new reference version before any fresh release verification or commit-ready manifest. No protected byte is reverted or edited.
