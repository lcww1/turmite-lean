# Instruction — the observable-state parity recovery and core M7 anchors milestone (verbatim)

Received 2026-10-21, 12:56 BST, in the Claude Code session on branch `lean/decision-domains-2026-10-21` (head bdef5b8). Recorded verbatim before any work began.

> Begin the Lean milestone for observable-state parity recovery and the core M7 anchors. Make the information dependencies explicit, then prove anchor soundness on actual crossing history.
> Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `bdef5b8`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
> All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including their Git metadata.
> Read M6_DEPENDENCY_GRAPH.md §0 and nodes (2), (7), (11); corrected M7_PARITY_REDUCTION.md v4 §3, Lemma P2 and Theorem M7.1; and the existing Lean correspondence reports. Inspect frozen validator source only where needed. Do not import or execute it.
>
> 1. Correct the explanatory wording.
>
> The current Companions.lean comment says a companion may pass an attachment site twice. Correct this: at a singly passed attachment site, its companion occupies the other arc and passes that site once. A companion may pass other cells twice and may have several attachment sites.
> Correct the current source comment without changing definitions or theorem meanings. Record an erratum to the completed decision-domain report in the new report; preserve the historical report itself.
>
> 2. Introduce an observable state independent of the hidden configuration.
>
> The existing `StoredProjection σ₀ i` and `recoveredParity σ₀ i` provide semantic correspondence. Their types and branch tests still refer to the underlying start.
> Add an observable-data record whose type and decoding functions do not take σ₀, the walker history or global crossing labels as hidden inputs. Retain only M6’s stored fields:
>
> * G0, c0, F0, att.
> * G1, c1, F1, fos.
> * Restricted visitedness N.
> * Restricted parity π.
>
> Derive the stored Π, K2 and N domains from these observable fields themselves. Π must remain the stored fossil-cell superset, excluding the two origin curves; do not narrow it to Γ_{i+2} or U_i.
> Restrict π and N to their proper domains, for example through partial functions with exact domains. Do not leave arbitrary off-domain payloads available to a decoder.
> Define a separate well-formedness or realisation relation connecting this record to the existing semantic projection at an actual return. Construct the record from actual block-aligned returns and prove that relation. It must identify the permitted stored fields, not assume decoder correctness or the desired anchor results.
>
> 3. Prove state-only parity recovery.
>
> Define recovery functions whose branch selection uses only the observable record. They must not consult `GammaCells σ₀ …`, `PiDomain σ₀ …`, actual symbols or certificate labels to choose a branch.
> Prove correctness on K2 for:
>
> * σ_i modulo 2.
> * σ_{i+2} modulo 2, completing the validator-facing form missing from the previous milestone.
>
> For the latter, reconcile the frozen priority and formulas:
>
> * On Γ_{i+1}: `[c1 = 1 ∧ x ∉ F1]`.
> * On Γ_i outside Γ_{i+1}: `[c0 = 1 ∧ x ∉ F0]`.
> * On Π_i outside both: stored π.
>
> Derive these from exact symbol increments and H1, with overlapping cases reconciled. Outside the supported domain, return an explicit unavailable result.
> Prove extensionality: two actual returns realising the same observable record receive the same decoded answers on its known domain. Correctness proofs may mention the underlying executions; the decoding functions may not.
>
> 4. Prove the core M7 anchor rules on actual history.
>
> For an odd return i and a T_i curve K distinct from Γ_i, prove the following when K contains the named anchor cell w. Use precise half-edge incidence and justify every change of tiling/time.
>
> * B1: w lies on Γ_i. Then τ_i(K) = `[w ∉ F_i]`.
> * B2: w lies on Γ_{i+1} outside Γ_i. The value is 0 if K’s arc at w is the stored Γ_{i+1} arc; otherwise it is `[w ∈ F_{i+1}]`.
> * B3: w lies in stored Π_i. The value is 1 if K’s arc is a stored fossil arc; otherwise it is π_i(w)+1 modulo 2.
> * C: w is unvisited at T_i. Then τ_i(K)=0.
>
> For C, distinguish unvisitedness supplied by stored N from an explicit local visitedness observation outside N’s domain. State the observation’s correctness premise. Do not provide the decoder with the whole visited set.
> Implement the anchor-value functions using only observable data, the named arc/cell context and the permitted local observation. Use `stageCertificate_eq_history` to prove that their outputs equal actual crossing parity.
> Allow both arcs of a cell to lie on one component and both arcs to be fossil arcs. Prove any needed distinction from the origin component rather than assuming it implicitly.
>
> 5. Connect anchors to the decision formulas.
>
> Combine anchor soundness with `node7_history` and `node11_history`:
>
> ```
> node (7′):  p′ = anchor curve label
> node (11′): π′ = 1 + anchor curve label.
> ```
>
> State exactly what data determines each answer. Prove consistency when several recognised anchors lie on the same curve.
> These are sufficient determination results. Failure to recognise an anchor must not be presented as necessity, irreducibility or a resolved residual on R.
> Keep this milestone to B1–B3 and C. Defer reflection/axis anchors, the decision-cell anchor, tracing/search, caches, oracle scheduling, the twin theorem and residual elimination. Do not claim the full M6 or M7 transducer is formalised.
>
> 6. Verification and preservation.
>
> Add new modules and minimal build integration. Preserve existing definitions and theorem meanings; bridge to them with new lemmas.
> Use the current toolchain and standard library. All completed theorem files must compile. Follow AGENTS.md’s build requirements and run the relevant preservation checks, statement probes and kernel dependency audit.
> No sorry, admit, project-specific unproved axioms, native_decide or equivalent proof bypasses.
> Use a genuinely fresh evidence destination. Protect `docs/decision_domain_evidence` alongside all earlier archives, including against aliases and descendants. Retest relevant refusals on scratch copies only. Preserve historical evidence byte-for-byte.
> Deliver exact definitions and theorem signatures, an information-dependency account for each decoder, manuscript correspondence, verification evidence and explicit remaining gaps. Keep the principal class claim to actual block-aligned returns unless a broader result is separately proved.
> Preserve every frozen M6 file, M7 manuscript, record and archive. Do not append to the protected research living record.
> No empirical execution is authorised: no sample trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, witness-statistic recomputation or token use. Generic Lean proofs, compilation and scratch path checks are authorised. Do not begin trajectory dilation or Addendum 4.
> Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash, state-only recovery and anchor theorems, verification results and remaining gaps. If an obstruction remains, report it precisely and preserve compiling partial results without silently strengthening assumptions. Stop there.
