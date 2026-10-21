# Instruction — the faithful stored-arc geometry, K1 rotor recovery and domain-restricted lookup milestone (verbatim)

Received 2026-10-21 (recorded at 13:43 BST, the clock time of the recording) in the Claude Code session on branch `lean/anchor-recovery-2026-10-21` (head fcd1b94). Recorded verbatim before any work began.

> Begin a bounded Lean milestone for faithful stored-arc geometry, M6 material rotor recovery (K1), and domain-restricted geometry and visitedness lookups.
> Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `fcd1b94`. Preserve intervening and pre-existing work. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
> All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata. Preserve every frozen M6 file, M7 manuscript, research record and archive. Do not append to the protected research living record.
> Read M6_DEPENDENCY_GRAPH.md §0, especially K1 and the material definition; M7_PARITY_REDUCTION.md v4 §4; and the existing Lean correspondence reports. Frozen validator source may be inspected statically where necessary, never imported or executed.
>
> 1. Clarify the existing representation and timing.
>
> ObservableState supports the parity-recovery and anchor theorems already proved. Its G0, G1, att and fos fields are half-edge membership predicates. Frozen M6 stores arcs identified by cell and corner.
> Half-edge membership alone does not explicitly specify local pairing when all four sides occur. Do not assume that the complete observable record is insufficient without proving it; equally, do not claim faithful geometry recovery before establishing it.
> Make comment-only clarifications in Observable.lean describing the current projection and its proved scope. Correct the B3 comment in Anchors.lean: the relevant fossil arcs satisfy `OnCompanion (lapSymbols σ)`, rather than `OnCompanion σ`.
> Record these clarifications in the new correspondence report. Preserve historical reports and evidence byte-for-byte. Change no existing definition or theorem meaning.
>
> 2. Represent the stored arc geometry faithfully.
>
> Introduce an unindexed representation of local stored arcs, using cell/corner data or an equivalent explicit unordered side pair. Use the existing checkerboard rotor convention.
> Add a refinement carrying the four registered stored arc collections alongside the existing observable projection, with a proved erasure/correspondence between them. If the existing record can already be proved sufficient, an equivalent bridge is acceptable.
> The representation and its decoding functions must take no hidden σ₀, return index, walker history, full tiling or global crossing labels as inputs. Do not introduce an extra rotor field under another name. Do not reintroduce gate-only T0, T1 or G1_tiling payloads.
> Define realisation separately by correspondence with the permitted stored arcs:
>
> * G0 and att belong to the T_i tiling.
> * G1 and fos belong to the T_{i+1} tiling.
>
> Construct a realising record from actual block-aligned returns. Prove its erasure realises the existing ObservableState, so all completed parity and anchor results remain available.
> The realisation relation must identify stored data; it must not assume rotor-decoder correctness or the desired geometry conclusions.
>
> 3. Prove K1 from the stored arcs.
>
> Derive the material domain from the record itself:
> M = cells(G0) ∪ cells(att) ∪ cells(G1) ∪ cells(fos).
> Define state-only partial tile and rotor recovery, returning an explicit unavailable result outside M.
> Follow the manuscript’s precedence: use current-tiling G0/att arcs where available; use G1/fos arcs with the required time reconciliation. Off Γ_i, justify the latter by untouchedness. If comparing next-time candidates on Γ_i, account explicitly for F0.
> Prove that a valid stored local arc determines its tile and, with the checkerboard colour, its rotor. Prove that overlapping candidates give consistent recovered answers. Include cells carrying both arcs and overlaps between the four stored collections.
> For every realising actual block-aligned return, prove recovery equals the rotor at T_i throughout M. Then recover the rotors at T_{i+1} and T_{i+2} using F0 and F1, and prove agreement with the actual return states.
> Prove extensionality: two actual returns realising the same refined record have equal recovered rotors on M at the corresponding three stages.
> Keep M, K2 and dom(N) distinct.
>
> 4. Add lawful lookup functions.
>
> Define geometry lookup from the refined record and a rotor oracle whose argument type is restricted to cells outside M. Define visitedness lookup from stored N and a visitedness oracle restricted to cells outside dom(N).
> The functions must select their branches using observable data only. Oracle correctness belongs in separate proof premises.
> Prove the branch equations, correctness against the actual T_i configuration, and extensionality under equal stored data and equal relevant oracle answers. Establish that stored cells require no off-domain oracle argument.
> Prove the no-flip facts needed to use the T_i rotor oracle outside M through the first two lap updates. Derive required containments from existing results.
> This milestone establishes lookup correctness and permitted domains. Do not claim a finite adaptive-query implementation, a query bound or trace termination from these functions alone. State any use of classical decisions.
>
> 5. Keep the scope bounded.
>
> Defer curve traversal, anchor search, caches, residual-bit scheduling, D/E anchors, reflection, the twin theorem and the full M6/M7 transducer.
> Keep principal history claims to actual block-aligned returns unless broader results are separately proved. Do not infer parity elimination, closure or necessity on R.
> No empirical execution is authorised: no trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, statistic recomputation or token use. Generic Lean proofs, compilation and scratch path checks are authorised. Do not begin trajectory dilation or Addendum 4.
>
> 6. Verify, preserve and report.
>
> Add new modules and minimal integration. Use the current toolchain and standard library. Preserve existing definitions and theorem statements.
> No sorry, admit, project-specific unproved axioms, native_decide or equivalent proof bypasses.
> Use a genuinely fresh evidence destination. Protect docs/anchor_recovery_evidence alongside every earlier archive, including aliases and descendants. Rehearse refusals on scratch copies only.
> Run required builds, preservation checks, statement probes and kernel dependency audits. Use a scratch copy for checks that would regenerate preserved evidence.
> Deliver exact definitions and theorem signatures, an information-dependency account, manuscript correspondence, verification evidence and explicit remaining gaps. Distinguish mathematical state-only functions from executable finite-query code.
> Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash, proved recovery and lookup results, verification results and remaining bridge to finite anchor tracing. If an obstruction remains, preserve compiling partial results and report it precisely without silently strengthening assumptions. Stop there.
