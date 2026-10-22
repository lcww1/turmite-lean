# Instruction — axis exclusion: every lap crosses the mirror line northward only through the distinguished axis edge (verbatim)

Received 2026-10-22 (recorded at 2026-10-22 18:32 BST, the clock time of the recording) in the Claude Code session on branch `lean/reflection-symmetry-2026-10-21` (head beef8b1). Recorded verbatim before any work began; the dedicated branch `lean/axis-exclusion-2026-10-22` was created from the reviewed baseline immediately before this record.

> Begin a bounded Lean milestone proving axis exclusion: every lap crosses the mirror line northward only through the distinguished axis edge, so nonzero even-column axis edges are never crossed.
> Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `beef8b17702e574fa46dd068906a6d8cc12a3993`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
> All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata. Preserve frozen M6 files, M7 manuscripts, research records and historical evidence. Do not append to the protected research living record.
> Read the completed reports through `docs/reflection_symmetry_report.md`, THEOREM.md Step 9, and THEOREM-ADDENDUM-3-DRAFT.md §3.1, especially Steps 2, 5 and 6, and §3.5’s axis family. Review the existing itinerary, reflection, return and actual-counter proofs.
> The target is the axis-exclusion argument itself. Do not assume exactly two crossings, the positions of the two half-arcs, or the desired exclusion as a geometric certificate.
>
> 1. Define the axis-edge conventions.
>
> For k : Int, represent e_k by the south half-edge of cell (k, 0), with its cross-partner representing the same physical edge. Prove e_0 = axisEdge.
> Use the existing doubled midpoint convention: the mirror line is midpoint second coordinate −1.
> Prove the correspondence between an axis midpoint, its two physical-edge representatives and the appropriate entry representative.
> Derive the one-way direction rule from checkerboard entry status:
>
> * even columns cross northward into row 0;
> * odd columns cross southward into row −1.
>
> Keep physical-edge absence distinct from absence of an impossible traversal direction.
>
> 2. Prove the finite origin itinerary has exactly two axis crossings.
>
> For a reflection-invariant symbol field and an existing `Lap σ`, derive positive even length L.
> Using the proved reflection identities and minimal-period injectivity, establish that within 0 ≤ n < L, the itinerary midpoint lies on the mirror line exactly when n = 0 or n = L/2.
> Prove the two physical crossing edges are distinct. Account for the two half-edge representatives; do not count them as separate crossings.
> A discrete proof through the existing itinerary, reflection fixed points, checkerboard structure and neighbour steps is appropriate. Prove every required correspondence in the current model; do not introduce an unproved planar or Jordan-curve assumption.
> State clearly which geometric results need only reflection invariance and a finite lap witness, and where the actual-history hypotheses enter later.
>
> 3. Determine crossing directions and half-plane positions.
>
> Prove that the crossing at index 0 is northward and the crossing at L/2 is southward.
> Derive the necessary half-plane or discrete cut argument from neighbour steps and the absence of intervening axis crossings. For example, prove that the cells carrying the first half’s arcs lie in rows ≥ 0 and those carrying the second half’s arcs lie in rows ≤ −1.
> Keep endpoints and index ranges explicit. The closing occurrence at index L is the same axis edge as index 0, not a third crossing.
> Conclude that the second crossing has an odd column. Infer nothing about whether that column is positive or negative.
>
> 4. Prove the exclusion lemma.
>
> For a reflection-invariant field with a finite origin lap, prove:
> If k % 2 = 0 and k ≠ 0, then e_k is not on the distinguished origin component.
> Prove the corresponding statement for its cross-partner. Derive exclusion from the itinerary coverage and crossing-direction results, not from an assumed zero parity.
> Apply this at every stage of a block-aligned reflection-invariant start using the proved stage symmetry, finite-support chain and stage lap existence. Do not assume exclusion independently at later stages.
>
> 5. Transfer exclusion to actual crossing history.
>
> Using the existing lap-counter updates and actual-return correspondence, prove that the actual natural-number crossing count of e_k is zero at every return for every nonzero even k.
> Derive that these physical edges are never crossed at any time, using counter monotonicity and the complete unbounded return sequence, or an equally explicit consequence of the existing realisation chain.
> These must remain the counters of actual moves. Prove any additional monotonicity lemma from the genuine step definition.
> Respect the counting convention: time zero contributes no crossing, and a completed lap’s final passage through the distinguished axis edge is counted once.
> Give blank-start corollaries and the resulting zero crossing-parity statement for this edge family. Curve-label constancy may transfer zero to a current curve containing one of these excluded-history edges.
>
> 6. Preserve the remaining boundary.
>
> Defer the general theorem that every non-origin frozen curve meeting the mirror line has parity zero. Its remaining bridge is proving that such a curve contains a nonzero even-column axis edge.
> Also defer anchor D’s operational integration, operational mirror caching, compressed vector inputs, automatic context production, automatic budget selection and the complete M6/M7 transducer.
> Leave existing tracers, caches, requests, schedules and vector interfaces unchanged.
> Do not infer zero parity from mirror equality alone. Do not extend the actual-history conclusion to arbitrary class-𝒜 certificates or nonsymmetric starts. Infer no parity elimination, necessity, state closure, scaling law or asymptotic conclusion on R.
>
> 7. Verify and preserve scope.
>
> Preserve every completed definition and theorem statement. Use the current toolchain and standard library, adding new modules with minimal integration.
> No `sorry`, `admit`, project-specific unproved axioms, `native_decide` or equivalent proof bypasses.
> Add `docs/reflection_symmetry_evidence` to the protected historical archives before new verification writes. Preserve all fifteen existing evidence archives byte for byte, including aliases and descendants. Use genuinely fresh evidence and rehearse refusals on scratch copies only.
> Run required builds, statement probes, kernel dependency audits and preservation checks. Use scratch copies for checks that regenerate preserved evidence.
> No empirical execution is authorised: no trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, statistic recomputation or token use. Generic Lean proofs, compilation and scratch path checks are authorised. Do not begin trajectory dilation or Addendum 4.
> Deliver exact theorem signatures, crossing and representative conventions, the finite-orbit proof, crossing directions, exclusion, actual-counter correspondence, verification evidence and the remaining bridge to the general axis-zero theorem.
> Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash and precise remaining gaps. If blocked, preserve compiling partial results and report the obstruction without silently strengthening assumptions. Stop there.
