# Instruction — reflection symmetry at actual returns and equality of mirrored crossing counts (verbatim)

Received 2026-10-21 (recorded at 2026-10-21 23:18 BST, the clock time of the recording) in the Claude Code session on branch `lean/request-schedule-2026-10-21` (head ceb9960). Recorded verbatim before any work began; the dedicated branch `lean/reflection-symmetry-2026-10-21` was created from the reviewed baseline immediately before this record.

> Begin a bounded Lean milestone proving reflection symmetry at actual returns and equality of mirrored crossing counts, preparing the symmetry-dependent part of M7.
> Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `ceb9960f5989f02e1680abdb47cd44ca91846dd8`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
> All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata. Preserve frozen M6 files, M7 manuscripts, research records and historical evidence. Do not append to the protected research living record.
> Read the completed correspondence reports through `docs/request_schedule_report.md`, THEOREM.md Step 9, THEOREM-ADDENDUM-3-DRAFT.md §§3.1–3.2 and 3.5, and the existing lap, return, history and finite-vector proofs.
> The immediate target is the symmetry of actual return fields and crossing history. Prove this from a block-aligned reflection-invariant initial symbol field. Do not assume symmetry of later returns or introduce a certificate containing the desired history conclusions.
>
> 1. Establish the reflection conventions.
>
> Use the manuscript’s reflection on cells:
> ρ(x, y) = (x, −1 − y).
> Define the corresponding reflection of sides and half-edges: north and south interchange; east and west remain fixed. Prove involutivity, neighbour and cross compatibility, and the induced checkerboard-colour change.
> Respect the existing doubled midpoint coordinates. Reflection there is (u, v) ↦ (u, −2 − v), fixing the line v = −1.
> Distinguish raw half-edge reflection from a representative of a physical edge and from an entry representative of a local arc. In particular, raw reflection sends `axisEdge` to `cross axisEdge`; it does not fix that half-edge.
> Prove all representative conversions and orientation identities from the existing definitions. Document which map preserves entry status and which reverses traversal order.
>
> 2. Prove frozen-tiling equivariance.
>
> For a reflection-invariant symbol field, prove the tile-pairing and curve-connectivity correspondence under reflection.
> Derive invariance of the distinguished origin component, accounting explicitly for the axis edge’s two half-edge representatives.
> State the correct identities for the frozen step and any entry-preserving reflected representation. Do not silently identify spatial reflection with reversal of every directed representation.
> Keep these statements in the existing tiling and connectivity model. Do not replace manuscript definitions or assume a geometric reflection theorem as an opaque premise.
>
> 3. Prove one-lap preservation and iterate it.
>
> Derive the reflection correspondence for visit counts and exchange sets, then prove that the exact lap update preserves symbol-field symmetry.
> Use the completed lap definitions and realisation results. Supply finiteness and H1 through the existing proved chain wherever required.
> Starting from a block-aligned reflection-invariant σ₀, prove symmetry at every `lapIter i σ₀`. Transfer it to the actual symbol field at `returnTime i` using `W_returnTime`.
> Prove symmetry of the actual visited set at those returns through the existing visited-set updates.
> State symmetry field by field. The marked head is governed by its return convention; do not claim that the entire WalkerState is fixed by raw spatial reflection.
> Do not assert one-step equivariance of the genuine walker under spatial reflection with unchanged rotor values. The target concerns completed laps and returns.
>
> 4. Prove mirrored history counts and parity.
>
> Using the existing counters, lap crossing updates and actual-return correspondence, prove equality of natural-number crossing counts on reflected physical edges at every return.
> Derive equality of their crossing parities and the corresponding equality of labels on mirror-image curve components.
> The counts must be the counters of actual moves already formalised. Do not introduce replacement counters defined to satisfy symmetry, assume equality of mirrored histories, or infer history symmetry from the final tiling alone.
> Identify the exact hypotheses of each theorem. Aim for every return, including even returns; retain oddness only where an existing decision theorem actually requires it.
> Give the blank-start corollaries.
>
> 5. Connect this result to the finite-vector interface.
>
> Derive a compatibility corollary: if two scheduled requests represent mirror-image components at the same actual return, their coordinates in a correct answer vector are equal.
> Use `VecCorrect`, the proved history symmetry and curve-label constancy. Component membership may appear in this semantic theorem, not as a new runtime oracle.
> Do not assume that an arbitrary supplied context list contains every reflected partner. Do not claim that the current schedule length is halved.
> Leave the existing tracing, caches, requests, schedule and vector interface unchanged. Operational mirror caching and a compressed vector interface are later milestones.
>
> 6. Keep the remaining boundary explicit.
>
> Defer the axis-zero theorem, anchor D’s integration, the exactly-two-axis-crossings theorem, operational mirror-pair caching, automatic context production, automatic budget selection and the complete M6/M7 transducer.
> Mirror equality gives no value for a self-mirror curve. Do not derive anchor D merely from that equality.
> Do not extend these history conclusions to arbitrary class-𝒜 certificates or to nonsymmetric starts. Infer no parity elimination, necessity, state closure, scaling law or asymptotic conclusion on R.
>
> 7. Verify and preserve scope.
>
> Preserve all completed definitions and theorem statements. Use the current toolchain and standard library, with new modules and minimal integration.
> No `sorry`, `admit`, project-specific unproved axioms, `native_decide` or equivalent proof bypasses.
> Add `docs/request_schedule_evidence` to the protected historical archives before new verification writes. Preserve all fourteen existing evidence archives byte for byte, including aliases and descendants. Use genuinely fresh evidence and rehearse refusals on scratch copies only.
> Run required builds, statement probes, kernel dependency audits and preservation checks. Use scratch copies for checks that regenerate preserved evidence.
> No empirical execution is authorised: no trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, statistic recomputation or token use. Generic Lean proofs, compilation and scratch path checks are authorised. Do not begin trajectory dilation or Addendum 4.
> Deliver exact theorem signatures, reflection and orientation conventions, the lap-preservation argument, actual-return correspondence, natural-counter symmetry, mirror-label equality, the finite-vector compatibility corollary, verification evidence and remaining gaps.
> Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash and distinguish proved history results from the still-missing axis-exclusion argument. If blocked, preserve compiling partial results and report the precise obstruction without silently strengthening assumptions. Stop there.
