# Instruction — the general axis-zero theorem: every non-origin frozen curve meeting the mirror line has crossing parity zero (verbatim)

Received 2026-10-22 (recorded at 2026-10-22 18:54 BST, the clock time of the recording) in the Claude Code session on branch `lean/axis-exclusion-2026-10-22` (head 1a3655c). Recorded verbatim before any work began; the dedicated branch `lean/axis-zero-2026-10-22` was created from the reviewed baseline immediately before this record.

> Begin a bounded Lean milestone proving the general axis-zero theorem: at an actual return of a block-aligned reflection-invariant start, every non-origin frozen curve meeting the mirror line has crossing parity zero.
> Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `1a3655c0a0e7ebf5ffd70b435353918fe014e02b`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
> All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata. Preserve frozen M6 files, M7 manuscripts, research records and historical evidence. Do not append to the protected research living record.
> Read the completed reports through `docs/axis_exclusion_report.md`, THEOREM-ADDENDUM-3-DRAFT.md §3.1, especially Steps 1, 3 and 4, and the existing arbitrary-curve period, axis-edge, exclusion and history proofs.
> The exclusion and zero-count results are completed. Prove the remaining geometric bridge, then derive the general theorem from actual history.
>
> 1. State axis incidence precisely.
>
> Define or use a component-level midpoint-incidence predicate, for example:
> A component represented by p meets the mirror line when some half-edge q is curve-connected to p and satisfies `OnMirrorLine q`.
> Keep this predicate independent of history and parity. Prove the necessary independence from the chosen component representative.
> Explain its correspondence with the manuscript in the existing discrete tiling model. Merely lying in a cell of row −1 or 0 is insufficient: the relevant arc must have an endpoint on the mirror line.
> Preserve the distinction between half-edge representatives, physical edges, local arcs and entry representatives. When normalising an axis edge, use its physical-edge entry representative; do not silently replace it by a different endpoint of its local arc.
>
> 2. Prove the finite-curve crossing lemma.
>
> For an arbitrary configuration and a finite directed curve period with an entry base, prove that if its component meets the mirror line, it contains a northward axis crossing.
> Derive this from the existing neighbour-step and side-of-line lemmas. A finite closed traversal meeting the line must return to its starting side, so a southward crossing cannot occur without a northward crossing.
> Construct the required witness using the directed period and its coverage. Handle the case where the supplied axis half-edge is an exit representative.
> Prove that the northward crossing is represented by `axisHalfEdge k` with k even.
> Do not assume a northward-crossing witness, an alternation certificate, or a planar/Jordan theorem containing the desired conclusion. A discrete finite-period proof is sufficient.
> This lemma needs a northward crossing, not an exactly-two-crossings theorem for an arbitrary component. Avoid importing stronger unnecessary assumptions.
>
> 3. Exclude column zero for a non-origin component.
>
> For a component represented by p with `¬ OnGamma σ p`, prove that any northward axis-edge witness on that component has nonzero column.
> Use `axisHalfEdge 0 = axisEdge` and the existing connectivity relation: sharing the distinguished physical edge would put p on the origin component.
> Combine the results into the bridge:
> A finite non-origin component meeting the mirror line contains `axisHalfEdge k` for some even k ≠ 0.
> Distinguish this static geometric bridge from the subsequent actual-history theorem.
>
> 4. Prove the general axis-zero theorem.
>
> At a return of a block-aligned reflection-invariant σ₀, derive finiteness of the relevant component through `component_finite_at_return` or `exists_curvePeriod_at_return`. Finiteness of the origin component alone is insufficient.
> For any half-edge p off the current origin component whose component meets the mirror line, prove:
> `historyParity σ₀ hb i p = 0`.
> Use the bridge and `axis_curve_parity_zero`, or the zero actual counter on the witness edge followed by curve-label constancy.
> Do not introduce a replacement parity label or assume the desired zero value in a certificate.
> Cover odd and even returns. If the proof naturally includes i = 0, state that extension explicitly. Keep the origin-component exception explicit: at odd returns its label is 1.
> Give the blank-start corollary.
>
> 5. Derive semantic anchor-D soundness without changing the algorithm.
>
> Provide a corollary for an arc on a non-origin component when either endpoint of that arc satisfies `OnMirrorLine`.
> Where useful, specialise it to a recorded trace path using the existing path-on-curve theorem and a valid context’s `start_off_gamma`. Derive the required premises from those existing results.
> This is a semantic soundness corollary only. Leave all tracers, caches, requests, schedules and vector interfaces unchanged.
> Keep the curve label τ distinct from the decision bit. Any decision corollary must use the receiving context’s `NodeKind.bitOf`, with the existing validity and odd-return premises.
>
> 6. Preserve the remaining boundary.
>
> Defer operational anchor-D integration, operational mirror caching, compressed vector inputs, unit-loop classification, the full reflection/axis classification of arbitrary components, automatic context production, automatic budget selection and the complete M6/M7 transducer.
> Do not infer zero from mirror equality alone. Do not extend the actual-history theorem to arbitrary class-𝒜 certificates or to nonsymmetric starts.
> Infer no parity elimination, necessity, state closure, scaling law or asymptotic conclusion on R.
>
> 7. Verify and preserve scope.
>
> Preserve every completed definition and theorem statement. Use the current toolchain and standard library, adding new modules with minimal integration.
> No `sorry`, `admit`, project-specific unproved axioms, `native_decide` or equivalent proof bypasses.
> Add `docs/axis_exclusion_evidence` to the protected historical archives before new verification writes. Preserve all sixteen existing evidence archives byte for byte, including aliases and descendants. Use genuinely fresh evidence and rehearse refusals on scratch copies only.
> Run required builds, statement probes, kernel dependency audits and preservation checks. Use scratch copies for checks that regenerate preserved evidence.
> No empirical execution is authorised: no trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, statistic recomputation or token use. Generic Lean proofs, compilation and scratch path checks are authorised. Do not begin trajectory dilation or Addendum 4.
> Deliver exact theorem signatures, axis-incidence conventions, the finite-period crossing witness, exclusion of column zero, the actual-history proof, semantic anchor-D corollaries, verification evidence and remaining gaps.
> Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash and distinguish the proved general axis-zero theorem from its deferred operational integration. If blocked, preserve compiling partial results and report the obstruction without silently strengthening assumptions. Stop there.
