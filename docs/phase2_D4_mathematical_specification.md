# Phase II D4a — Local switching permutations: mathematical specification

2026-10-13 (work began 2026-10-12). **Specification for mathematical review. D4a introduces no Lean definitions or theorems.** D3 was approved without modification; D4b and D5 are not authorised. New results below are paper proofs and proposed formal obligations, distinguished from the preserved kernel-verified library.

## 1. Principal result and fixed-carrier convention

Fix T, finite duplicate-free F and `h : SegmentExtraction.Terminates T F`. On the same D1 interval carrier throughout, a physical toggle at `x ∈ F` satisfies

$$\boxed{\widehat Q_{\operatorname{toggle}(U,x)}
=\widehat Q_U\circ\tau_x^{\rm end}
=\lambda_x^{\rm start}\circ\widehat Q_U.}$$

Here τ swaps the two intervals **ending** at x, and λ swaps the two intervals **starting** at x. Both are independent of the current configuration U, once T,F,h and the fixed S are fixed. They are generally different:

$$\boxed{\widehat Q_U^{-1}\circ\widehat Q_{U'}=\tau_x^{\rm end},\qquad
\widehat Q_{U'}\circ\widehat Q_U^{-1}=\lambda_x^{\rm start}
=\widehat Q_U\circ\tau_x^{\rm end}\circ\widehat Q_U^{-1}.}$$

Distinct-cell end factors commute with one another. Distinct-cell start factors also commute with one another. A start factor and an end factor need not commute. The actual archived adjacent configuration provides both counterexamples in §8.

The canonical update is right composition by the local end factor. Left composition is equally valid with its explicitly transported start factor. **The update of the successor itself is not conjugation.** Conjugation relates the two relative factors.

## 2. Baseline, inspection and verification boundary

Before writing either deliverable, read-only checks confirmed:

| Item | Observed value |
|---|---|
| Working directory / branch | `/Users/liamwelsh/Claude/turmite-lean/`, `phase2-interval-permutation` |
| HEAD | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| Annotated archival tag | `truchet-lean-v1.0-A-C2` |
| Tag object / resolved target | `42d2726b4febe495af69462284d8ece9ef070c57` / HEAD above |
| Index SHA-256 | `6ec57ad2ade62fcdf1964b8b31aab46512ddedd70da3c34aaff88f786fafa79b` |
| Archived files | All 106 identical to their committed blobs and preservation hashes |
| Approved D0–D3 files | Mathematical sources, documents, scripts and all historical evidence preserved |
| Existing D3 evidence | PASS; 73 D3 theorems; 238 combined Phase II named declarations, including 173 theorems |
| Kernel inventories | 1,830 combined records; 278 additions beyond the original 1,552 |
| Original signatures | All 738 preserved |
| Project files before D4a | 251 tracked/non-ignored untracked files; their hashes retained in memory for final comparison |

Initial `git status --short` was exactly:

```text
?? TurmiteLean/Phase2/
?? docs/phase2_D0_implementation_plan.md
?? docs/phase2_D0_mathematical_specification.md
?? docs/phase2_D1_evidence/
?? docs/phase2_D1_report.md
?? docs/phase2_D2_evidence/
?? docs/phase2_D2_report.md
?? docs/phase2_D3_evidence/
?? docs/phase2_D3_report.md
?? scripts/phase2/
?? scripts/verify_phase2.py
?? scripts/verify_phase2.sh
```

These are intentionally untracked approved work. Both tracked-file and staged diffs were empty.

Fresh `lake build` and `lake build TurmiteLean.Phase2.All` passed, with 35 and 43 jobs respectively. **The wrapper commands `sh scripts/verify.sh` and `sh scripts/verify_phase2.sh` were not rerun during D4a.** The former regenerates archived `scripts/TheoremStatements.lean`, `docs/theorem_statements.txt` and `docs/kernel_axiom_audit.txt`; the latter overwrites `docs/phase2_D3_evidence/`. Redirecting their terminal output would not prevent these internal writes. D4a authorises neither script changes nor extra evidence deliverables, and explicitly allows explaining why a wrapper cannot safely be rerun.

Instead, existing read-only probes were executed with output captured in memory, without new files: `ArchiveStatementChecks.lean` (738 types), `Phase2StatementChecks.lean` (238 types), and `Phase2AllConstantChecks.lean` (278 additional constant types), under `.lake/phase2_D3_verification/generated/`, and `scripts/phase2/KernelAudit.lean` (1,830 records). Every output matched the existing D3 evidence byte-for-byte. The nested Lean-source scan, permitted-foundation check and preservation checks also passed. These are fresh checks of the **existing** programme, not new D4 formal verification or a claim that the full wrappers were rerun.

Historical evidence: [D3 summary](phase2_D3_evidence/verification_summary.json), [source hashes](phase2_D3_evidence/verified_source_sha256.json), [D3 final integrity check](phase2_D3_evidence/final_integrity_check.json). Only the two D4a Markdown documents are new deliverables; no new evidence directory is created.

## 3. References and precedence

The relevant references were consulted by reading/searching, with neither protected tree used as a command working directory:

| Exact reference | Relevant passage and use |
|---|---|
| `/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md` | §12gj **v2**, §0 and S1/S1′: 4M cell-side ports, empty segments and 2M S-edges |
| Same path | §12gl: full-port orbit pairs and the factor of two |
| Same path | §12gm **v2 annotations**, §0, P2/P2′, P3, and “The answer to §12gl's question”: entry/exit classes, right factorisation, physical successor and 2M interval representation |
| Same path | §12gn: corrections to partial exchange and the P2′ proof |
| `/Users/liamwelsh/Claude/vant-hunts/THEOREM.md` | Step 2, “the class; one-way edges; the tiling and its curves”: parity and the physical two-tile table |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_report_2026-10-11.md` | §2, “The single correction: ports are half-edges, and empty segments are segments” |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_blind_derivation_2026-10-11.md` | §1 Objects: the superseded midpoint carrier, read for comparison only |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_report_2026-10-11.md` | §§2.2–2.3 and §§3.1–3.2: full-F intermediate skeleton, corrected ±1 proof, unified routing, interval-end convention |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_blind_derivation_2026-10-11.md` | Lemma 0, P2(a)–(c), P2′ and P3: independent derivation and its partial-exchange correction; arrow typo noted in §11 below |
| `/Users/liamwelsh/Claude/Turmites/SPEC.md` | §5.2 View modes: parity-based H/V cell class and rotor-dependent Truchet arcs; application context only |
| `/Users/liamwelsh/Claude/Turmites/QUESTIONS.md` | Q26, numbered item 6: checkerboard parity and even-sided torus restriction; no torus assumptions imported here |

No D4-specific interval-factorisation manuscript was found in the searched Markdown reference material in `Turmites`; its application documentation supplies no additional permutation theorem. The pertinent mathematical D4 claims are in `vant-hunts` at the exact sections above. Corrected half-edge formulations take precedence over the superseded midpoint derivation. Manuscript lap-specific readings of Lost/Born, origin and companion labels are not premises of this general specification.

The existing [D0 specification](phase2_D0_mathematical_specification.md), [D0 plan](phase2_D0_implementation_plan.md), and [D1](phase2_D1_report.md), [D2](phase2_D2_report.md), [D3](phase2_D3_report.md) reports and corresponding Lean declarations were reviewed. The primary new formalisation plan is [phase2_D4_implementation_plan.md](phase2_D4_implementation_plan.md).

## 4. Types, unchanged carriers and current permutations

Let

$$P=F.\mathrm{Port},\quad S=\mathrm{SegmentExtraction.matching}(T,F,h),\quad
\mathcal I=S.\mathrm{Edge}=\mathrm{Interval}(T,F,h).$$

The Boolean colouring is exactly `entryFlag F p = TruchetOrientation.isEntry (F.global p)`. Set E = `EntryPort F`, X = `ExitPort F`. D1 provides the fixed bijections

$$e:\mathcal I\to E,\quad j=e^{-1}:E\to\mathcal I,\quad
\sigma=S|_E:E\to X,\quad\sigma^{-1}=S|_X:X\to E,\quad
s=\sigma\circ e:\mathcal I\to X.$$

Thus e(I) is its entry **end**, s(I) its exit **start**. Every interval has one of each, including zero-length segments; both endpoints are distinct. The carriers E, X and 𝓘 each have 2M labels and do not change during the switches.

For any current configuration U define

$$R_U=\mathrm{SequentialRepairing.localMatching}(U,F),\qquad
G_U=\mathrm{SequentialRepairing.fixedSkeleton}(T,F,h,U)=(S,R_U).$$

`R_U` reads U's **current** tile at each cell of all F. It is not `GeometricSkeleton.repairingMatching U F`, which instead reads the tiles after flipping **all** of F. The latter would apply an unintended extra full-F switch.

The already verified D1 `old_pairing_flip U F` proves that R_U reverses the colouring. Consequently its restricted maps are inverse bijections

$$r_U=R_U|_E:E\to X,\qquad r_U^{-1}=R_U|_X:X\to E.$$

Use Q_U for the full product `S ∘ R_U : P → P`, and q_U for its entry restriction. The proposed current interval permutation and its inverse are

$$q_U=\sigma^{-1}\circ r_U:E\to E,\qquad q_U^{-1}=r_U^{-1}\circ\sigma:E\to E,$$
$$\boxed{\widehat Q_U=j\circ q_U\circ e:\mathcal I\to\mathcal I,\qquad
\widehat Q_U^{-1}=j\circ q_U^{-1}\circ e.}$$

**Paper proof of bijectivity:** S and R_U each interchange E/X and are involutions. Their restricted maps are inverse bijections in the displayed types; composing with e and j proves both inverse laws. No orbit or reconstructed component is used to define the permutation.

The same derivation as D1 gives

$$\widehat Q_U(I)=\operatorname{edge}_S(R_U(e(I).val)),\quad
e\widehat Q_U=q_U e,\quad
s\widehat Q_U=(R_U S)|_X\,s.$$

The exit-start forward map is **Q_U⁻¹ restricted to X**. Q_U restricted to exits traverses the interval cycles backward. This fixes the physical successor direction before any switch formula is asserted.

These algebraic definitions need only arbitrary U: colour reversal holds for every physical tile. For an interpretation as the actual U-curves, require exactly `AgreeOutside T U F`. This is a condition on an intermediate U, not an extra assumption on T,F,h. At the final U = `F.switchConfiguration T`, `final_local_matching` identifies R_U with D1's final R, so the proposed current permutation specialises to the preserved `segmentPermutation T F h`. At U = T it is the **old** successor, generally different from that D1 final permutation.

## 5. Local four-port derivation

Sides below name cell boundaries, not arrival headings. THEOREM Step 2's arrival heading N reaches the south boundary; this must not be confused with `Side.north`. All four physical cases are:

| Cell parity | Current tile / rotor at that parity | Entry ports a,c | Current exits b=R_U(a), d=R_U(c) | Before switch | After switch |
|---|---|---|---|---|---|
| even | `neSw` / L | N,S | E,W | N→E; S→W | N→W; S→E |
| even | `nwSe` / R | N,S | W,E | N→W; S→E | N→E; S→W |
| odd | `neSw` / R | E,W | N,S | E→N; W→S | E→S; W→N |
| odd | `nwSe` / L | E,W | S,N | E→S; W→N | E→N; W→S |

a,c are the fixed two opposite entry sides of x; b,d are named using the current pairing. Their unordered exit pair is independent of U. The row follows directly from `Tile.mate`, `Tile.switch` and `Tile.ofRotor`; no third matching is allowed by the two-value `Tile` type. The abstract crossing pairing joins opposite entry sides to each other and violates the colouring.

Let κ_x : P→P fix ports outside x and apply `Side.opposite` at x. It preserves the flag and is an involution. Its restrictions are

$$t_x=\kappa_x|_E=(a\ c),\qquad u_x=\kappa_x|_X=(b\ d).$$

κ_x is a double transposition on the four-port cell, but t_x is one transposition on E. κ_x is **not** a perfect matching of all P when there are ports outside x: those are fixed. It should be packaged as a `Bijection`, not supplied with a false global fixed-point-free law.

For U′ = `toggle U x`, the table gives on the four cell ports

$$R_U R_{U'}=R_{U'}R_U=\kappa_x,\qquad
R_{U'}=R_U\kappa_x=\kappa_x R_U.$$

Outside x, the two R maps agree and square to identity. Inside x the two complementary matchings commute: applying both sends each side to its opposite. This proves the displayed global identities and κ_x's independence of U by exhaustive physical tile cases. In typed form,

$$\boxed{r_{U'}=r_U t_x=u_x r_U:E\to X.}$$

The assertion uses the actual toggle and current tile pairings. Defining t_x as a relative product and assuming that it is local would conceal this required computation; D4b must define it independently from the opposite entry pair and prove the relative identity afterward.

## 6. Single-switch formulas, supports and counterconditions

Define the two transported involutions independently:

$$\tau_x^{\rm end}=j t_x e,\qquad
\lambda_x^{\rm start}=s^{-1}u_xs=j\sigma^{-1}u_x\sigma e.$$

Their precise supports are

$$\operatorname{supp}(\tau_x^{\rm end})=
\{I:\operatorname{end}(I).val.cell.val=x\},$$
$$\operatorname{supp}(\lambda_x^{\rm start})=
\{I:\operatorname{start}(I).val.cell.val=x\}.$$

Each support contains exactly two **distinct** interval labels. For the end factor this follows from e's bijectivity and the two distinct entries at x, and for the start factor from s's bijectivity and the distinct exits. Their raw supports or boxes may overlap; that does not identify interval labels.

**Paper proof of the update:** substitute `r_{U'}=r_U t_x` into `q_{U'}=σ⁻¹r_{U'}` to obtain `q_{U'}=q_U t_x`. Substitute `r_{U'}=u_x r_U` instead to obtain `q_{U'}=(σ⁻¹u_xσ)q_U`. Transport both identities through e,j. Cancelling the bijections gives the two relative products in §1 and

$$\widehat Q_{U'}^{-1}=\tau_x^{\rm end}\widehat Q_U^{-1}
=\widehat Q_U^{-1}\lambda_x^{\rm start}.$$

On full ports the corresponding relatives are

$$Q_U^{-1}Q_{U'}=\kappa_x,\qquad
Q_{U'}Q_U^{-1}=S\kappa_xS.$$

The latter is independent of U because κ_x commutes with every current R_U. On entries it swaps S(b),S(d); on intervals it swaps the intervals starting at b,d. This establishes the static nature of the left factor, rather than inferring it from commuting physical toggles.

The two interval relative products coincide **iff** the unordered pair of intervals ending at x equals the pair starting there; equivalently `Q̂_U` preserves the end pair as a set. Proof: conjugation of `(A C)` is `(Q̂_U(A) Q̂_U(C))`; two nontrivial transpositions are equal exactly when their supports agree. In the physical construction the image pair is the start pair, independent of U. Singleton-F examples satisfy this condition, but general adjacent examples do not.

Neither κ_x nor full Q should be naively descended through the S-edge quotient. In the adjacent example, I_A has representatives xN and yN. κ_x sends xN to xS, giving I_B, but fixes yN, giving I_A. Thus `[p]_S ↦ [κ_x(p)]_S` is ill-defined there. The correct interval end factor uses the unique entry representative via e, not an arbitrary endpoint.

## 7. Commutation and ordered multi-switch factorisation

For x≠y, t_x and t_y have disjoint entry-port supports. To prove commutation, consider an entry at x, at y, or outside both; each swap stays in its own cell, so the other fixes both its input and image. The same proof applies to u_x,u_y on exits and κ_x,κ_y on all ports. Transport through a **single fixed** bijection yields

$$\tau_x^{\rm end}\tau_y^{\rm end}=\tau_y^{\rm end}\tau_x^{\rm end},\qquad
\lambda_x^{\rm start}\lambda_y^{\rm start}=\lambda_y^{\rm start}\lambda_x^{\rm start}.$$

The disjointness on intervals is proved, not presumed from physical-cell separation: e assigns one end cell to each label, and s assigns one start cell. An empty segment between adjacent cells can belong simultaneously to the start support at one cell and the end support at the other, so a mixed pair need not commute.

For the specific apparently “moving” factor `Q̂_U τ_x^end Q̂_U⁻¹`, the preceding derivation proves it equals the fixed λ_x^start for every U. These factors **do** commute at distinct cells. A blanket claim that the left factors must be noncommuting because the current permutation changes would be incorrect.

More general current-coordinate claims require their coordinate map. If a single bijection b_U relabels **all** interval labels at one state, it preserves commutation under common conjugation. Different uncoordinated relabellings need not: on four abstract labels, `(1 2)` and `(3 4)` commute, but transporting only the second by `(2 3)` makes it `(2 4)`, which does not commute with `(1 2)`. This is a finite relabelling counterexample, not an asserted new Truchet configuration.

Current **curve-orbit classes** are not the same carrier as the 2M interval labels. Their number changes at a join/split, so they cannot in general be related by a bijective relabelling across a switch. The archived shared-adjacent traces in §8 give actual 3-versus-1 intermediate class counts.

Let x₁,…,x_n be a sequence in F, U₀ a current configuration, and `U_k=toggle U_{k-1} x_k`. Successive substitution proves by induction

$$\boxed{\widehat Q_{U_n}=\widehat Q_{U_0}
\tau_{x_1}^{\rm end}\cdots\tau_{x_n}^{\rm end}
=\lambda_{x_n}^{\rm start}\cdots\lambda_{x_1}^{\rm start}\widehat Q_{U_0}.}$$

Function composition acts right to left. The increasing-index right product records chronological multiplication on the right; the left product has reverse chronological order. Because each same-family pair commutes and each factor squares to identity, the outcome depends only on each cell's toggle parity. In particular, distinct orders of the same subset give the same result. The minimal D4b scope should use duplicate-free `SequentialRepairing.Order` and its prefix lists; that avoids confusing repeated toggles with the existing membership-based `partialConfiguration`, which switches a listed cell only once regardless of duplicates.

For an order of all F, with U₀=T, `stage_step`, `stage_final` and `final_local_matching` identify the endpoint with D1's preserved final permutation. For a subset F′⊆F, the same fixed S and 2M carrier represent the intermediate tiling at **all** F-ports. They describe its curves meeting F, not only those meeting F′. Re-extracting a 2|F′| carrier would change the problem and can omit untouched curves, exactly as corrected in referee4 §2.2.

## 8. Explicit small checks and provenance

These calculations were done on paper and independently checked in memory using the displayed `Tile.mate`, `cross` and first-return rules. All four parity/tile rows and all four current states of the adjacent two-cell example were checked, including both switch orders, both relative products and exit-start direction. No calculator file, Lean source or evidence file was created. This arithmetic check is not a Lean proof of any new D4 declaration.

### 8.1 Singleton, both directions and the parallel case

For archived `GeometricExamples.single`, T=`blank`, let A end at (0,0)N and B at (0,0)S. The extracted S pairs N–E and S–W. The current old successor is `(A)(B)`; toggling the cell gives `(A B)`. Both relatives are `(A B)` because start and end supports are the same two-label set.

For T=`sharedOld` on the same singleton, S is still N–E/S–W outside the exchanged cell. The old successor is `(A B)`; toggling to blank gives `(A)(B)`, with S/R parallel edges. This includes the two singleton interval orbits and the two distinct singleton full-Q orbits above each, already verified at the final state in D1/D2. In either update the factor is a genuine transposition; an adjacent pair or a fixed point is never deleted from the carrier.

Existing kernel evidence: `GeometricExamples.shared_extracted_edge`; `Phase2.parallel_interval_fixed`; `Phase2.OrbitExamples.shared_native_orbit_singleton` and `shared_two_distinct_singleton_full_orbits`; `JoinSplitExamples.single_trace=[2,1]` and `single_shared_trace=[1,2]`. The current-permutation transport and its computed switch factors remain proposed D4b obligations.

### 8.2 Adjacent cells: left/right difference, empty interval and both orders

Take the actual archived `adjacent = {(0,0),(1,0)}`, T=`blank`, h=`blank_terminates adjacent`. Write x=(0,0), y=(1,0) and label the fixed intervals by their entry ends:

| Label | Entry end e(I) | Exit start s(I) | First-return length from the entry representative |
|---|---|---|---:|
| A | xN | yN | 2 |
| B | xS | xW | 3 |
| C | yE | yS | 3 |
| D | yW | xE | 0 |

For example, A's return crosses into (0,1)S, follows that cell's arc to E, crosses to (1,1)W, follows its arc to S, then crosses into yN. D crosses directly between the two exchanged cells and is the archived empty segment. These traces establish the displayed S pairs using the old first-return convention; `ReconstructionExamples.computed_matches_extraction` is the archived general bridge needed for their eventual Lean checks.

The four states have successors

| Switched cells relative to blank | Current interval successor | Cycle count |
|---|---|---:|
| none | `(A D)(B)(C)` | 3 |
| x | `(A B D)(C)` | 2 |
| y | `(A D C)(B)` | 2 |
| x,y | `(A B D C)` | 1 |

The fixed factors are

$$\tau_x^{\rm end}=(A B),\quad\tau_y^{\rm end}=(C D),\quad
\lambda_x^{\rm start}=(B D),\quad\lambda_y^{\rm start}=(A C).$$

Consequently the relative products for the x-switch are `(A B)` on the right and `(B D)` on the left. The incorrect left update `(A B) Q̂_0` sends A to D; the correct new successor sends A to B. The two relatives are not identical. Nor is the update conjugation: the old successor has three cycles and the new one two, which conjugation cannot change.

Both chronological switch orders give `(A B D C)` because the two end factors are disjoint. The two start factors are also disjoint. However `τ_x^end λ_y^start` sends A to C and `λ_y^start τ_x^end` sends A to B: a concrete mixed-family noncommutation example at distinct physical cells.

At the x-only state, forward traversal in exit-start labels is `(A B D)(C)`, produced by `Q_U⁻¹|_X`. Using `Q_U|_X` instead produces `(A D B)(C)`, reversing that three-cycle. Singleton examples would fail to expose this direction error, so this check is indispensable.

Existing kernel evidence: `GeometricExamples.adjacent_empty_segment`, `adjacent_extracted_empty`; D1's empty entry-end/exit-start examples; `JoinSplitExamples.adjacent_trace=[3,2,1]`, `adjacent_stages_retain_empty_segment`; D2's final adjacent native count 1. The labelled permutation tables and relative/mixed-factor identities are D4a paper calculations, with explicit new D4b test obligations.

### 8.3 Same-curve switches and different intermediate curves

Use the archived `sharedOld` with the full adjacent F. `shared_agrees` and segment-matching transport give the same fixed S table. The initial current permutation is `(A B D)(C)`. Toggling x then y gives

$$ (A B D)(C)\ \longrightarrow\ (A D)(B)(C)\ \longrightarrow\ (A D C)(B),$$

while toggling y then x gives

$$ (A B D)(C)\ \longrightarrow\ (A B D C)\ \longrightarrow\ (A D C)(B).$$

x's two end labels initially belong to one current curve, and its transposition splits that cycle. In the other order all labels lie on one intermediate curve before the last split. The fixed supports and endpoint do not depend on these changing curve groupings.

`JoinSplitExamples.two_orders` already kernel verifies the corresponding physical traces `[2,3,2]` and `[2,1,2]` and the equality of total join/split counts. The displayed current interval permutations and their correspondence with those traces require the proposed current-state orbit bridge; they are not silently promoted to existing D2 theorem instances.

### 8.4 Empty carrier and separated supports

For F empty there is no x:F, no interval and no native orbit; the unique empty permutation has identity empty products. The existing D1 empty-label/orbit and C2 `empty_counts_and_events` facts are kernel verified. No origin class or identity interval is inserted.

The archived separated-cell example has four intervals, two end labels per cell. Each same-family factor acts on its own two labels. This illustrates the disjoint-support proof without needing physical intervals to share a current curve. Their raw geometric supports or boxes do not define the factor support.

## 9. Current curves, cycle surgery and existing C2 results

The future native current relation must be defined independently by iterates of Q̂_U:

$$I\sim_U J\iff\exists m,n\in\mathbb N:\widehat Q_U^m(I)=\widehat Q_U^n(J).$$

Its quotient 𝒪_U varies with U; the underlying 𝓘 does not. D1/D2's existing `IntervalOrbitClass T F h` is the quotient for the **final** repairing matching, and must not be reused as if it already denoted 𝒪_U for every intermediate U.

**Paper proof of the current physical bridge.** Iterate conjugacy through e identifies the native relation with the Q_U port-orbit relation on entries. S and R_U both reverse the colouring, so the same archived `connected_iff_two_orbits` proof as D2 eliminates the exit alternative. Normalize a port along its S-edge to get an entry in the same G_U component. Quotient lifting and e/j inverse laws give `𝒪_U ≅ G_U.Component`. Compose with the already kernel-verified `SequentialRepairing.intermediateBijection T U F h agree` to get

$$\boxed{\mathcal O_U\cong F.\operatorname{AffectedComponents}(U).}$$

No fresh termination hypothesis is required. `termination_transport` derives termination for U from `AgreeOutside`. `segment_matching_transport` proves its full-F S is unchanged. Alternatively, `fixedSkeleton_unswitch` identifies G_U with the archived final skeleton of V=`F.switchConfiguration U`, whose termination is transported from h, and whose final switched configuration is U. These are existing kernel results. A D4b current-orbit quotient lift or dependent transport is nevertheless new work; D2's final-specific bijection cannot simply be applied to the wrong R.

**Paper proof of finite cycle surgery.** Let A≠C be the two end labels, π=Q̂_U and π′=π(A C). The outgoing successors of A,C are swapped. If their old cycles are `(A u₁…u_r)` and `(C v₁…v_s)`, the new cycle is `(A v₁…v_s C u₁…u_r)`. If the old cycle is `(A u₁…u_r C v₁…v_s)`, the two new cycles are `(A v₁…v_s)` and `(C u₁…u_r)`. Empty strings are allowed, giving fixed points. All other successors and cycles are unchanged. Since 𝓘 is a proved finite carrier, this exhausts the cases: exactly one merge or one split, hence cycle-count change −1 or +1.

The physical split criterion is precisely that a,c lie in the same native current orbit. To connect this with existing `LocalSurgery.Split U x`, use `TruchetOrientation.singleton_termination T U F h agree x hit` to **derive**, not assume, the singleton termination needed by `LocalSurgery.split_iff_entry_sides_connected`. The current orbit/connectivity bridge then identifies that condition with `A ∼_U C`. The complementary case is a join.

Already kernel verified, with exactly T,U,F,h, `AgreeOutside T U F` and `F.Contains x`: `AffectedPartition.local_surgery`, `split_iff_count_increases`, `join_iff_count_decreases`, `no_neutral`. C2's `JoinSplitIdentity.stage_local_surgery`, `endpoint_identity_nat`, `endpoint_identity_int`, `event_total` and `individual_counts_order_independent` provide the stage and global ledger. D4b's new obligation is compatibility with native current interval cycles, not re-proving C2 geometry.

For n distinct switches, if c₀,c_n are the current native orbit counts and J,L the join and split totals, the paper transfer of C2 gives `c_n + J = c₀ + L`, `J + L = n`. For a full order this recovers order-independent totals. It does not say the intermediate states or each named cell's event classification are order-independent.

D3's raw interval support and raw boxes belong to the fixed outside-F segments. Changing U changes their orbit grouping and the associated internal arcs. The preserved D3 `orbitBox` theorem is final-specific; using it on 𝒪_U would require a correctly typed current support transfer. C2 already supplies `intermediate_support_finite`. No new current-box theorem, box-growth conclusion, diameter threshold or bin claim is part of D4b's proposed core.

## 10. Edge cases and claim status

Empty segments remain distinct S-edge labels with canonical ends/starts; the update uses no lengths. Adjacent cells do not invalidate same-family disjointness, but can cause mixed-family overlap. A parallel S/R edge is a fixed interval, whose participation in a nontrivial local transposition can join it to another interval cycle. One parallel edge alone does not force the entire cell's start/end pairs to coincide: B is fixed at x in the adjacent old state, although its end and start factors differ. Same-curve status affects join versus split, not the factor definition or its cell support. Distinct arcs or intervals sharing a physical cell remain distinct identities. No nonempty F premise is needed for definitions; existence of a toggle cell already supplies membership in F.

| Claim | Status | Basis / remaining formal obligation |
|---|---|---|
| Fixed S, entry/end and exit/start bijections, final interval successor and directional conjugacies | Already kernel verified | D1, including empty and parallel cases |
| Final native-orbit/curve bijection and factor-of-two fibre | Already kernel verified | D2 |
| Exact final interval/orbit support and boxes | Already kernel verified | D3 |
| Current local pairing flips the flag; fixed-F physical intermediate component bridge | Already kernel verified | D1 `old_pairing_flip U F`; C2 SequentialRepairing |
| Definition and bijectivity of Q̂_U on the fixed 𝓘; final specialisation | Paper proved in D4a | New current-permutation declarations required |
| κ_x=(a c)(b d), entry t_x, exit u_x; actual toggle identity | Paper proved in D4a | Four-row physical table, extended by identity outside x |
| Right/end and left/start update formulas and relative products | Paper proved in D4a | Typed composition and cancellation in §§5–6 |
| Left relative factor is independent of U in this physical construction | Paper proved in D4a | R_U commutes with κ_x; left factor is S-transport of u_x |
| Each fixed same-family factor pair commutes at distinct cells | Paper proved in D4a | Disjoint entry/start supports and one fixed transport |
| Ordered factorisation and parity/order independence | Paper proved in D4a | Induction, commuting involutions; minimal Lean scope is duplicate-free orders |
| Current native-orbit/affected-U-curve bijection; split criterion | Paper proved in D4a | D2 argument adapted to G_U, then existing C2 bridge |
| Abstract finite-permutation transposition cuts/joins exactly one cycle | Paper proved in D4a | Explicit cyclic words in §9; generic Lean theorem optional |
| Physical ±1 surgery and total J,L order independence | Already kernel verified | C2 AffectedPartition / JoinSplitIdentity |
| Left and right relative products are always identical; end factor works unchanged on the left | Disproved | Actual adjacent example, §8.2 |
| Toggle changes Q̂_U by conjugation | Disproved | Actual adjacent cycle counts 3→2 |
| Full-port κ_x descends through S-edge representatives automatically | Disproved | Two endpoints of I_A yield I_B versus I_A |
| Mixed start/end factors at distinct cells always commute | Disproved | Actual `(A B)` versus `(A C)`, §8.2 |
| Independently relabelled local factors must commute; current curve labels have a fixed permutation carrier | Disproved | Four-label relabelling calculation / actual differing intermediate curve counts |
| An unspecified Γ/companion/current-orbit coordinate factorisation | Conjectural / not formulated | No coordinate maps or domain supplied; excluded from the core and not used as a premise |

All central D4a statements have paper proofs or counterexamples. New paper-proved rows are **not** claimed as kernel verified; their formal obligations remain behind the D4b review gate.

## 11. Manuscript clarification list and review boundary

1. Keep the corrected §12gm P2 **right** factorisation. On intervals the full-port double transposition becomes a single entry-transported transposition. Its left counterpart is a different start-transported transposition.
2. Separate full-port κ_x, entry t_x, exit u_x, interval τ_x^end and interval λ_x^start. An untyped “τ_x” is insufficient to choose the composition side or justify support disjointness.
3. Do not quotient κ_x or Q directly by S. Both require an invariant quotient operation or the canonical endpoint bijection; the latter is the construction used here.
4. Referee4's blind derivation, **Theorem P2(a), parenthetical computation**, writes `a ↦_R b ↦_{R_old} c`, inconsistent with its own preceding `R_old={ab,cd}`, `R={ad,bc}`. The correct chain is `a ↦_R d ↦_{R_old} c`, and `b ↦_R c ↦_{R_old} d`, as in MECHANISM §12gm P2. The stated double transposition is correct; the arrow notation is a textual error. No reference file is edited.
5. Preserve referee4's full-F partial-exchange correction. The current quotient counts all curves meeting F, including those not meeting F′.
6. “Moving labels” needs an explicit common relabelling map. Current-Q conjugation yields fixed start factors here, whereas changing curve-class carriers or mixing start/end factors does not give the same commutation claim.
7. No general Born°/origin identification or hypergraph/bin theorem follows merely from the switch algebra. Those require their own later hypotheses and review.

The specification is ready for mathematical review. Only this file and [the implementation plan](phase2_D4_implementation_plan.md) are created. Final checks confirmed all 251 prior project-file hashes and the consulted protected reference hashes unchanged, verified unchanged HEAD/tag/index, and found no staged or modified prior file. D4a adds zero named Lean declarations and zero kernel records. **D4b must not begin until the user approves this specification; D5 remains out of scope.**
