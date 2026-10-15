# D5b.4c-a — Γ return implementation plan

2026-10-14. **Plan for mathematical review only.** The companion [specification](phase3_D5b4c_gamma_return_specification.md) supplies definitions, paper proofs, exact schematic interfaces, physical controls and evidence boundaries. D5b.4b is accepted unchanged. No proposed Lean module, declaration, import or verifier change below has been made.

## 1. Recommendation and mandatory review checkpoint

Formalise compression before D5b.5 geometry, in **four separate gates**: slot rotations; independent physical return bijection; factorisation; native orbit compression and physical/block interpretation. Keep these gates separate because they detect different failures. A single successful build would not distinguish a circular return definition, an inverse-direction mistake or a quotient that loses multiple curves in one block.

Before any implementation, review and explicitly approve:

1. The image slot carrier and its globally injective physical-site map, including identity rotations with nonempty occupied carriers.
2. The direct one/two-step final successor/predecessor definitions and both inverse proofs, independent of slot factors.
3. The **forward** σ_K and equality `Ψ = δ ∘ Θ`, with the repository `Bijection.trans` order checked explicitly.
4. The common-iterate Ψ relation defined before any orbit/component correspondence, the normalisation-based quotient inverse and the commuting block map.
5. The exact future file/import/verifier permissions and preservation baseline.

Approval of this document alone should not be treated as permission to edit mathematical files. D5b.4c-b needs separate authorisation. No gate in this plan starts during D5b.4c-a; D5b.5 and all topology/LLRR work remain outside scope.

## 2. Proposed minimal module structure

All future declarations should remain in `TurmiteLean.Phase3`, using Lean 4.34.1 and existing standard-library/project tools. No Mathlib or new Lake dependency is justified.

| Proposed new file | Purpose and minimum imports |
|---|---|
| `TurmiteLean/Phase3/GammaSlots.lean` | Physical slot injection, typed companion slot carriers, transported rotations with identity complement, disjoint-support commutation, canonical deduplicated companion product; import accepted `CompanionIncidence` |
| `TurmiteLean/Phase3/GammaReturn.lean` | Derived non-γ neighbourhood property, direct forward/backward first-positive return, both inverses and return times; import accepted `CompanionIncidence`, **not GammaSlots or CompanionHypergraph** |
| `TurmiteLean/Phase3/GammaReturnFactorisation.lean` | Exhaustive Self/Single end cases, factorisation and inverse order; import the two preceding new modules and the accepted actual selected-configuration bridge |
| `TurmiteLean/Phase3/GammaReturnOrbits.lean` | Independent native Ψ powers/relation/quotient, elapsed-time expansion, forward normalisation and contraction, full/native/physical bijections, component commuting diagram; import `GammaReturn` and accepted `CompanionHypergraph`; no factorisation dependency needed for core compression |
| `TurmiteLean/Phase3/GammaReturnExamples.lean` | New kernel checks of Ψ and θ on accepted physical frames, both mutation controls and preservation of distinct slot/companion identities; imports grow only with authorised gates |
| Optional small gate-specific example modules | Use if aggregate example dependencies obscure the independence of R2 from R1/R3; no new physical extraction framework is needed |

This separates the physical definition of Ψ from the algebraic factorisation and from hypergraph connectivity. It revises the older suggestion of one large `CompanionRotation.lean` to make the independence requirements inspectable. The accepted sources and reports are not rewritten.

```mermaid
flowchart TD
  CI[Accepted physical ownership and companion incidence] --> S[R1 GammaSlots]
  CI --> R[R2 GammaReturn from actual final routing]
  S --> F[R3 GammaReturnFactorisation]
  R --> F
  SC[Accepted full configuration and end factors] --> F
  R --> O[R4 GammaReturnOrbits]
  CP[Accepted full native and physical reconstruction] --> O
  HB[Accepted independent PieceComponent blocks] --> B[R4 block transfer]
  O --> B
  F --> E[Physical factorisation controls]
  O --> E
  REV[External mathematical review and separate implementation authorisation] --> S
  REV --> R
  B -. later separately authorised .-> GEO[D5b.5 geometric programme]
```

Solid arrows denote proof dependencies. The dashed arrow is a later scope boundary, not a mathematical hypothesis. In particular R2 and the core R4 quotient proof can be developed without the R3 factorisation.

## 3. R1 — Actual slots, extensions and product

First prove `gamma_slot_end` and `gammaIncoming_injective` on **all** Single sites. They require T,F,h,γ and typed sites, with no global STAR. Use the actual incoming interval's entry end, the physical γ visit's cell and subtype extensionality. Do not identify slots by their Γ piece or cell-support projection.

Define `CompanionSlot K` by the image predicate in the specification. Construct `companionSlotBijection K` with a uniquely determined site inverse. Prove disjointness for distinct companions. Record the sharper local slot/end-cell iff and local Self/Single exhaustiveness on Γ labels without global STAR; the label itself supplies local coverage.

With explicit STAR, transport the accepted **forward** `companionSiteRotation star K` to that slot carrier and extend by identity on its complement. Define its inverse by the actual `invFun`. Prove complement preservation and both inverse laws before using it anywhere else. `canonicalBijection` may package a unique slot preimage; it may not choose a component neighbour or direction.

Use a canonical deduplicated list of `companionOf` labels from the existing all-Single selection. Prove Nodup and full coverage using `companion_site_nonempty`. Keep companion IDs even when their piece incidence sets coincide. The first-occurrence order is just a concrete list presentation; product independence must be proved.

Define the finite product recursively with `Θ(K::L)=θ_K ∘ Θ(L)`. In `Bijection.trans` terms, the recursive implementation is `Θ(L).trans θ_K`. The inverse composition has the reverse list order. Prove disjoint-carrier commutation, list-permutation invariance, complete enumeration independence, the on-slot formula and identity off all slots. Do not iterate a factor once per site.

Standard `List` and the repository finite/quotient APIs are sufficient. If pinned Lean APIs lack convenient duplicate-removal lemmas, implement a small proved first-occurrence list helper inside the new declaration family. Do not unfold an archived definition merely to generate a missing equation lemma in a frozen family.

R1 controls: blank unary identity with nonempty slot; C1's two actual sites on one piece give two different slots; adjacent different companions with identical piece supports give disjoint occupied carriers; three-site forward slot cycle; two-piece rotation across piece vertices; shared-old empty companion product. These tests use accepted physical input certificates. New θ-specific claims must have new kernel declarations before being called formally verified.

**R1 gate:** actual slot injectivity, two inverse fields, on/off-carrier rules, canonical coverage and product order independence audited. Stop if site identity is lost or a piece permutation is substituted.

## 4. R2 — Independent physical return and inverse

Prove `final_non_gamma_neighbours` from accepted `star_non_gamma_flanks` and actual final routing. Derive the immediate predecessor using `currentPredecessor` and the existing full inverse law. This proves the one-step Γ predecessor/successor property of every non-γ label, rather than assuming it as return data.

The numerical forward/backward time tests can be defined with just T,F,h,γ: test ownership of the actual successor/predecessor and return 1 or 2. STAR is required to prove membership of the two-step branch and package the maps as functions on G. Keep the public `gammaReturnPermutation` parameter STAR explicit.

Define `gammaReturnForward` and `gammaReturnBackward` from these independent physical tests. Their code must not mention θ, Θ, δ, `PieceComponent`, final native classes or curve representatives. Verify the first **positive** return property, subtype membership, both inverse laws and fixed points at time one. Proof irrelevance handles subtype proof terms; it does not supply a missing mathematical inverse.

The abstract proof needs only a bijection, predicate and the derived non-Γ neighbourhood property, not finite periodicity. Prefer a short direct case proof. A private abstract helper is acceptable if the public geometric instance proves all its inputs from STAR; avoid a new generic return-map library or an unproved structure field.

R2 controls: blank singleton returns in two steps; Self-only split/parallel fixed intervals return in one; adjacent empty interval remains represented; C1 gives two fixed Ψ labels; three-site gives three; two-piece gives the exact one/two-step mixture. Every full final native class meets Γ by immediate normalisation, so no phantom pure-companion orbit is discarded.

**R2 gate:** compile and audit R2 independently of new slot/factorisation modules, then aggregate/root builds. Check both actual physical directions and every branch. Stop if an extra termination hypothesis, arbitrary first-hit selector or assumed first-return bijection is needed.

## 5. R3 — Derive the reviewed factorisation

On a Γ label outside Single slots, prove its end cell is Self using the local slot characterisation. Every remaining Single end factor fixes that label. Apply accepted `selected_successor_factorisation` and `self_then_single_configuration` to prove fI=δI, γ-owned, hence a one-step return.

On a slot a_x, use accepted companion routing to identify f(a_x)=out(k_x), its non-γ owner, and f²(a_x)=b_(σ_K x). Apply `single_site_successor` at σ_K x to obtain Ψ(a_x)=δ(a_(σ_K x)). Canonical product R1 gives the same right-hand side. These two physical cases prove the equality, rather than being assumed by the definition.

Target the full bijection equality

```text
gammaReturnPermutation T F h γ star =
  (companionSlotProduct T F h γ star).trans (gammaRestriction T F h γ)
```

Use existing bijection extensionality and independently verified inverses. Derive Ψ⁻¹=Θ⁻¹∘δ⁻¹, with δ⁻¹ applied first. Do not assume same-family commutation extends to δ.

Mandatory adversarial tests:

- Three-site σ⁻¹ mutation gives one Ψ orbit instead of three. A two-site test alone is insufficient.
- Two-piece reverse-factor-order mutation sends I₀ to I₄ instead of the physical I₃, even though both mutation and correct map have one orbit.
- The same two-piece inputs I₀,I₃ share a Γ piece but their θ and Ψ images need not. Reject descent to the Γ-piece quotient.
- Adjacent factors must remain indexed by different companion IDs even when supports on pieces coincide.

**R3 gate:** exact composition direction, full map equality, inverse formula and all mutations audited. Stop on a mismatch; changing a sign, using an inverse rotation or coarsening the carrier requires review rather than a silent correction to the target.

## 6. R4 — Independent native quotient, compression and curves

Define `gammaReturnPower`, zero/successor/addition identities, `GammaReturnOrbit := ∃m n, Ψ^m I=Ψ^n J`, its equivalence proof and quotient. Complete these before exposing the full-orbit bridge. The relation cannot refer to final native classes, graph walks or reconstructed curves.

Prove physical power expansion with accumulated time λ(n,I), bounded n≤λ≤2n. Define forward `gammaNormalize J` as J if γ-owned, otherwise fJ. Prove its step identity and the arbitrary-start contraction lemma. Pay particular attention to a common full-iterate meeting point that is non-γ: normalise that endpoint, rather than assuming it lies in G. No finite period or chosen orbit representative is needed.

Prove native equivalence on Γ representatives using expansion and contraction. Construct inclusion and normalisation quotient lifts with explicit representative formulas. Prove CΦ=id and ΦC=id by quotient induction; for the latter, J and fJ have the same full native class. Package `gammaReturnOrbitBijection` only after these laws are checked.

Compose with the accepted final affected-curve reconstruction using the **derived** `F.unchanged_off_set T`. Record the actual entry-end physical representative equation. Do not reprove geometric reconstruction, collapse same-cell arcs or add a designated Γ_i/Born/origin label.

For block interpretation, transfer the accepted final power and inverse invariants to Γ material. State and prove `gammaReturnToPieceComponent = finalToPieceComponent ∘ Φ` and surjectivity. C1 must explicitly refute injectivity with its two actual curves. If useful, restrict the compression maps to one block and compare independent restricted Ψ native classes with accepted `PieceRestrictedOrbitClass`; this is a small fibre transfer, not a theorem of one orbit per component or new Sigma machinery.

R4 physical controls must derive the new Ψ orbit counts from the new native definitions, not encode the expected count as a classifier assumption. Existing finite classification helpers may be reused only after their actual Ψ successor premises and coverage are proved. Two-piece full final table/count, currently a finite calculation, needs a new kernel theorem using accepted S and actual physical pairings before a new kernel count is claimed. The optional two-Self-site frame is not required and remains paper/finite unless separately certified.

**R4 gate and final stop:** audit native independence, power expansion/contraction, both quotient inverse laws, physical correspondence and component commuting diagram. Run the complete fresh final audit and preservation checks, report all four gate outcomes and return for external review. Do not begin D5b.5.

## 7. Difficulty and principal risks

| Work | Mathematical / formal difficulty | Required safeguard |
|---|---|---|
| Slot injection and carriers | Low / low–moderate | Use actual entry ends; retain empty intervals and repeated-piece sites |
| Slot extension and product | Low–moderate / moderate | Unique witnesses, complement closure, classical equality, list Nodup/coverage; distinguish occupied from moved support |
| Physical return inverses | Low–moderate / moderate | Derive both non-γ neighbours and check forward/backward tests; no circular factorisation |
| Factorisation | Low after routing / moderate | δ after Θ; incoming end-factor support only; forward σ |
| Independent native quotient | Low / moderate | Prove iterate addition and equivalence without using final quotient |
| Expansion/contraction and quotient lifts | Moderate / moderate–high | Handle non-γ common meeting points and dependent subtype equality; canonical normalisation rather than representative choice |
| Physical/block transfers | Low mathematically / moderate dependent typing | Compose accepted bijections and representative formulas; distinguish classes from components and cells |
| Physical examples | Low–moderate / moderate | Audit new Ψ proofs against actual accepted extraction; certify the new two-piece final table rather than cite Python as a kernel proof |

No open mathematical obstruction blocks this narrow plan. Unknown implementation details are proof-engineering issues within the pinned standard library, not licences to strengthen assumptions. If implementation exposes a genuine mathematical failure, preserve diagnostics and stop for review.

## 8. Future audit and immutable-file policy

Future implementation must explicitly authorise a new versioned verifier, for example `scripts/phase3/verify_D5b4c.py`, plus narrow aggregate import/wrapper-selection changes. The current accepted verifier has a strict module whitelist and cannot audit newly added modules unchanged. **No such verifier/import change is authorised or made now.** Preserve `verify_D5b4.py` and all earlier versions and evidence byte-for-byte.

The future baseline includes all accepted D5b.4b files and these two D5b.4c-a documents. At every R gate:

1. Compile the new mathematical/example modules, aggregate and root project. Verify R2's direct import independence from R1/R3.
2. Record exact named and generated types, transitive kernel dependencies and source hashes. Scan every nested source and probe for proof escapes; reject custom axioms and unproved fields. Trust only `propext`, `Classical.choice`, `Quot.sound`.
3. Preserve **every existing record individually**: 747 Phase III named/490 theorem types, 977 Phase III records; 3,091 combined records; complete 2,114 non-Phase-III records; original 738 signatures and 1,552 records. New totals may increase only by approved Phase III declarations.
4. Reject additions under accepted declaration families and in frozen project namespaces, including lazy equation lemmas generated while unfolding archived definitions. Do not rewrite frozen inventories to accommodate them.
5. Run a separate archived read-only audit in a fresh destination; never run historical evidence-writing wrappers. Check all source/report/evidence hashes, 871 archive blobs, tags, HEAD/index and empty tracked/staged diffs.
6. Preserve earlier gate outputs and compare their types/dependencies individually. Use non-overwriting destinations for all logs, probes, inventories and failure diagnostics.
7. Run addition-equivalent whitespace checks without staging. Whitelist only approved new files and exact import/verifier-selection transformations.
8. Keep actual physical certificates separate from generic helpers and finite calculations. Existing certificates remain historical; new Ψ declarations require their own kernel evidence.

Use standard-library classical reasoning and the existing `Bijection` structure. No dependency expansion, source-formatting pass, archived theorem change or proof escape is proposed. Both protected reference trees remain strictly read-only, including metadata/caches; no command with potential write effects runs there.

## 9. Completed specification-checkpoint verification

The exact preflight, commands, hashes and output locations are recorded in specification §11. The unchanged verifier ran into `.lake/phase3_D5b4b/D5b4c_a_20261014T223135Z` and passed **24 main plus 59 archived read-only commands**. Full project and aggregate builds, exact type/generated-constant checks, transitive kernel audit, source scans and archive checks passed. Exact inventories are byte-identical to accepted D5b.4b final outputs.

| Preserved inventory | Result |
|---|---:|
| Phase III names / theorems / records | 747 / 490 / 977 |
| Combined records | 3,091 |
| A–C2 signatures / records | 738 / 1,552 |
| Frozen Phase II records | 2,114 |
| Committed archive blobs | 871 |
| New mathematical Lean declarations | 0 |

All 1,885 accepted non-ignored files were frozen and rechecked. The only new non-ignored files are the two requested Markdown documents; calculations, audit outputs and completion metadata stay under ignored `.lake/`. The completion record contains both deliverable hashes, the exact whitespace-check commands and final Git/preservation results. HEAD and annotated tags remain unchanged; the index hash remains `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4`.

The finite checks support the reviewed definitions and detect the specified adversarial mutations. They add no kernel evidence for Ψ itself. **Stop at D5b.4c-a for mathematical review. R1–R4 implementation, D5b.4c-b and D5b.5 have not begun. No staging, commit, tag, merge, rebase, cleanup or push occurs.**
