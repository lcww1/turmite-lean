# D5b.4c-b — Γ first-positive-return compression

2026-10-15. Implementation of the approved four-gate specification, on
`phase3-D5-attachments-spec`. No D5b.5 work is included. No staging, commit,
tag, history operation or push is performed.

## Mathematical frame and direction

The general public frame is an arbitrary configuration `T`, finite exchanged
cells `F`, `h : SegmentExtraction.Terminates T F`, and a marked old native
interval orbit `γ : MarkedOldOrbit T F h`. `G = GammaInterval T F h γ` is the
subtype of the existing extracted intervals whose old owner is `γ`.
`star : Star T F h γ` is explicit wherever global STAR is needed. No stronger
termination, periodicity, planar, dynamical or designated-origin hypothesis is
introduced. Geometrically empty intervals remain ordinary interval identities.

Write `V = F.switchConfiguration T`, `f = currentSuccessor T F h V`,
`δ = gammaRestriction T F h γ`. Entry ends retain the accepted physical
forward direction. Composition acts right to left; `e.trans d` applies `e`
first and then `d`.

## R1: physical slots and companion factors

`GammaSlots.lean` imports only accepted `CompanionIncidence`. For an actual
Single site `x`, `gammaIncoming x = a_x` ends at the canonical Γ entry visit
of `x`. `gamma_slot_end`, `gamma_slot_cell` and `gammaIncoming_injective`
prove that different sites have different interval slots, without global STAR.

`CompanionSlotPredicate K I := ∃ x : CompanionSite K, gammaIncoming x.val = I`.
The typed image carrier and `companionSlotBijection` retain the actual site
identity. `companion_slot_disjoint` uses distinct companion identities, even
when their piece-incidence supports coincide. The local slot/end-cell iff and
Self/Single exhaustiveness require no global STAR: a Γ label supplies the
local Γ ownership witness itself.

Under STAR, `companionSlotCarrierRotation` transports the accepted **forward**
`companionSiteRotation`. `companionSlotRotation` extends it by identity off the
occupied slot carrier, with both inverse laws and support preservation proved.
A unary companion occupies a slot even though its rotation fixes that slot.

`companionEnumeration` enumerates Single sites canonically, maps to companion
identities and removes duplicates. It is duplicate-free; under STAR it contains
every companion. `companionSlotProductFor (K::L) = Θ(L).trans θ_K`.
Disjoint-support commutation proves list-permutation invariance, and
`companion_slot_product_complete` gives equality with every complete
duplicate-free enumeration. There is one factor per companion, not per site.

## R2: independent physical return

`GammaReturn.lean` imports exactly accepted `CompanionIncidence`; it imports
neither slots, factorisation nor hypergraph modules. From actual final flank
laws, `final_non_gamma_neighbours` derives that every non-Γ interval has both
its immediate final successor and predecessor in Γ.

`gammaReturnTime I` tests whether `f I.val` is Γ-owned and returns 1 or 2.
`gammaReturnForward` takes those actual steps. `gammaReturnBackwardTime` and
`gammaReturnBackward` test the actual predecessor independently. Their two
inverse proofs package `gammaReturnPermutation`. Both first-positive-return
properties are proved. The maps do not use δ, companion factors, piece
components, orbit quotients, segment lengths or a chosen first-hit origin.
`final_orbit_meets_gamma` gives a Γ representative of every full final class.

## R3: physical factorisation and adversarial controls

`GammaReturnFactorisation.lean` proves that every remaining Single end factor
fixes a Self-ended off-slot label. The accepted selected-configuration bridge
then gives `f I.val = (δ I).val`; its return is one step. At a slot `a_x`, the
accepted physical routing gives `f a_x = out(k_x)` with non-Γ owner and
`f² a_x = b_(σ_K x) = δ(a_(σ_K x))`. These cases derive, rather than define,
the factorisation:

```lean
gamma_return_factorisation :
  gammaReturnPermutation T F h γ star =
    (companionSlotProduct T F h γ star).trans (gammaRestriction T F h γ)
```

The equality includes both inverse fields. `gamma_return_inverse_factorisation`
proves `Ψ⁻¹ I = Θ⁻¹(δ⁻¹ I)`. No δ/Θ commutation is asserted.

The small R3 example-only `controlPower`/`controlSetoid` API counts the actual
and mutated common-iterate relations before the R4 public native API exists.
Its equivalence proof is independent of physical reconstruction or blocks.
The three-site Γ carrier is proved bijective with its three actual slots;
reversed direction gives one cycle, while physical Ψ fixes all three. The
two-piece physical return is a four-cycle; reversing the product is conjugate
and also has one orbit, yet its image of interval 0 is 4 rather than 3.
The same two-piece inputs 0 and 3 share a Γ piece, but their Θ and Ψ images
have different pieces. Thus neither map generally descends to piece labels.
Adjacent distinct companions with identical piece supports remain distinct.

## R4: independent native quotient, compression and curves

`GammaReturnOrbits.lean` imports `GammaReturn` and accepted
`CompanionHypergraph`; it has no factorisation or slot dependency. Before any
bridge is defined, `gammaReturnPower` is defined recursively, with zero,
successor and addition laws. `GammaReturnOrbit I J` is the common-forward-
iterate relation `∃ m n, Ψ^m I = Ψ^n J`. Reflexivity, symmetry and transitivity
use only this recursion and addition. `gammaReturnSetoid`,
`GammaReturnOrbitClass` and `gammaReturnClass` then form the native quotient.

`gammaReturnElapsed (n+1) I = gammaReturnElapsed n I + r(Ψ^n I)`.
`gamma_return_power_expansion` proves that the underlying label of `Ψ^n I`
is `f^(elapsed n I) I.val`, and `gamma_return_elapsed_bounds` proves
`n ≤ elapsed n I ≤ 2*n`.

`gammaNormalize J` is J when Γ-owned and its immediate actual final successor
otherwise. Its membership is derived from R2. `gamma_normalize_step` proves
that normalisation of `f J` equals `Ψ(c J)` for Γ-owned J and equals `c J`
otherwise. `gamma_full_power_contraction` proves
`∃ m ≤ n, Ψ^m(c J) = c(f^n J)` for **arbitrary** J. Hence common full meeting
points outside Γ are normalised explicitly; no Γ membership of the meeting
point is assumed.

`gamma_return_native_iff_final` proves the native equivalence on Γ inputs.
`gammaReturnToFinal` lifts inclusion; `finalToGammaReturn` lifts canonical
normalisation. Both representative equations and both quotient inverse laws
are explicit, yielding `gammaReturnOrbitBijection`. Composing with the accepted
physical reconstruction, using derived `F.unchanged_off_set T`, yields
`gammaReturnAffectedBijection`. Its representative theorem is

```text
reconstruct([I]Ψ).val =
  (F.switchConfiguration T).curveComponent
    (F.global (intervalEnd T F h I.val).val).
```

Thus there is exactly one compressed native orbit per affected final curve.
The physical proof is reused through the accepted bijection, not duplicated.

`gammaReturnBlock` transfers the accepted final block, with forward and backward
invariance. The native quotient map `gammaReturnToPieceComponent` satisfies
`gamma_return_piece_commutes` with the inclusion bijection and the accepted
`finalToPieceComponent`. `gamma_return_piece_surjective` proves surjectivity.
The new C1 certificate explicitly refutes injectivity. No component is defined
by the final orbit relation and no assertion of one curve per component is made.

The optional within-block restricted Ψ quotient transfer is not implemented.
The global native/physical bijection and the required block map are complete;
the optional two-Self-site split/rejoin frame remains uncertified as a new
kernel example. No geometry, Jordan/chord theory, LLRR dynamics, origin,
Born/Lost identification or scaling claims are added.

## Theorem/specification crosswalk and hypotheses

All names below have prefix `TurmiteLean.Phase3.`. The full exact elaborated
types, including generated constants, appear in the final machine-readable
inventories linked below. `W` means precisely T,F,h,γ above; it is notation for
this report, not a new Lean assumption. Typed sites/labels already carry their
stated membership proofs.

| Approved requirement | Exact principal declarations | Additional hypotheses beyond W |
|---|---|---|
| Actual slot injection | `gamma_slot_end`, `gamma_slot_cell`, `gammaIncoming_injective` | Typed Single site(s); equality premise for injectivity; no STAR |
| Image carrier and inverse | `companionSlotBijection`, `companion_slot_left_inv`, `companion_slot_right_inv` | Companion K and typed site/slot; no STAR |
| Distinct companion carriers | `companion_slot_disjoint` | K,L, K≠L, label and membership premise; no STAR |
| Local end classification | `gamma_single_slot_iff`, `gamma_end_self_or_single`, `gamma_off_slots_self` | Γ label; off-slot premise for the last; no STAR |
| Forward rotation and complement | `companionSlotRotation`, `companion_slot_rotation_on`, `companion_slot_rotation_inverse_on`, `companion_slot_rotation_off` | STAR, K, typed site or off-carrier label |
| Commutation | `companion_slot_rotations_commute`, `companion_slot_rotations_commute_all` | STAR; K≠L in the first; arbitrary K,L in the second |
| Deduplication and coverage | `companion_enumeration_nodup`, `companion_enumeration_mem` | No STAR for Nodup; STAR and K for full coverage |
| Product and order independence | `companionSlotProduct`, `companion_slot_product_order`, `companion_slot_product_complete` | STAR; list permutation, or complete Nodup list, respectively |
| Actual one/two-step routing | `final_non_gamma_neighbours`, `final_no_consecutive_non_gamma` | STAR, full interval J and old owner≠γ |
| Time bounds | `gamma_return_time_bounds`, `gamma_return_backward_time_bounds` | Γ label; no STAR |
| Physical first returns and inverses | `gammaReturnForward`, `gammaReturnBackward`, `gammaReturnPermutation`, `gamma_return_left_inv`, `gamma_return_right_inv` | STAR and Γ label; no extra geometric hypothesis |
| First positivity | `gamma_return_first_positive`, `gamma_return_backward_first_positive` | STAR and Γ label; quantified smaller positive time |
| Every final orbit meets Γ | `final_orbit_meets_gamma` | STAR and arbitrary full final native class |
| Off-slot factor support | `single_factor_off_self`, `single_product_off_self` | Single site or list of Single cells, full label with Self end; no STAR |
| Off-slot return | `final_successor_off_slots`, `gamma_return_off_slots` | STAR, Γ label outside all Single slots |
| On-slot return | `gamma_return_at_slot` | STAR, K and x:CompanionSite K |
| Exact factorisation | `gamma_return_factorisation_pointwise`, `gamma_return_inverse_factorisation`, `gamma_return_factorisation` | STAR, Γ label for pointwise/inverse formulas; no extra hypothesis |
| Independent native recursion/relation | `gamma_return_power_zero`, `gamma_return_power_succ`, `gamma_return_power_add`, `gamma_return_orbit_refl`, `gamma_return_orbit_symm`, `gamma_return_orbit_trans` | STAR; labels, natural powers or native premises as indicated |
| Quotient equality | `gamma_return_class_eq_iff` | STAR, two Γ labels |
| Physical expansion and bounds | `gamma_return_power_expansion`, `gamma_return_elapsed_bounds` | STAR, natural n, Γ label |
| Canonical normalisation | `gamma_normalize_gamma`, `gamma_normalize_non_gamma`, `gamma_normalize_entry`, `gamma_normalize_step` | STAR; Γ/non-Γ premise only for the corresponding branch theorem |
| Arbitrary-start contraction | `gamma_full_power_contraction`, `gamma_normalize_respects_final` | STAR; arbitrary full label/n, or actual full native relation |
| Native/full equivalence | `gamma_return_native_iff_final` | STAR, two Γ labels |
| Explicit quotient lifts | `gamma_return_to_final_class`, `final_to_gamma_return_class`, `gamma_return_quotient_left_inv`, `gamma_return_quotient_right_inv` | STAR, Γ representative/full representative/appropriate class |
| Native/full bijection | `gammaReturnOrbitBijection` | STAR only |
| Actual affected curves | `gammaReturnAffectedBijection`, `gamma_return_affected_representative` | STAR; Γ representative for the representative equation; outside-F agreement is derived |
| Block transfer | `gamma_return_block_forward`, `gamma_return_block_backward`, `gamma_return_block_native`, `gamma_return_piece_class`, `gamma_return_piece_commutes`, `gamma_return_piece_surjective` | STAR; Γ label, native premise, class or component; no injectivity hypothesis |

## Physical certificates and negative controls

Every row below is a new kernel theorem about the accepted physical frame;
finite computations use ordinary trusted `decide` only after physical extraction
and local-pairing premises have been proved. No expected routing table is an
assumption. All R2 forward/backward table proofs remain separately audited.
Example namespace suffixes are `GammaSlotExamples`, `GammaReturnExamples`,
`GammaReturnFactorisationExamples`, and `GammaReturnOrbitExamples`.

| Frame | Ψ on Γ interval labels | Positive forward times | Native orbit count | Principal new certificate(s) |
|---|---|---|---:|---|
| Blank singleton | fixes 0 | 2 | 1 | `blank_return_two_steps`, `blank_backward_two_steps`, `blank_native_count` |
| Shared-old singleton | fixes 0,1 separately | 1 each | 2 | `shared_return_one_step`, `shared_backward_table`, `shared_native_count` |
| Adjacent/empty | (0 3) | 2 each | 1 | `adjacent_return_table`, `adjacent_backward_table`, `adjacent_native_count`, `adjacent_empty_interval_retained` |
| C1 | fixes 0,2 separately | 2 each | 2 | `c1_return_fixed`, `c1_backward_table`, `c1_native_count`, `c1_compressed_to_piece_not_injective` |
| Three-site | fixes 0,2,4 separately | 2 each | 3 | `triple_return_fixed`, `triple_backward_table`, `triple_native_count` |
| Two-piece | (0 3 1 4) | 1 on 0,1; 2 on 3,4 | 1 | `two_piece_return_table`, `two_piece_backward_table`, `two_piece_native_count`, `two_piece_full_final_count` |

The new two-piece full final table is `(0 3 5 1 4 2)`, certified by
`GammaReturnExamples.two_piece_full_final_table` from the accepted physical
matching and actual local tile pairings. Its full final native and actual
curve counts are new kernel theorems, derived from that table, the Γ return
table and the independently proved compression bijection.

The three-site mutation has counts 3 versus 1, certified by
`triple_correct_control_count` and `triple_wrong_control_count`. The two-piece
wrong-order pointwise mismatch and equal counts are certified separately by
`two_piece_wrong_order` and `two_piece_correct_and_wrong_counts`.
`two_piece_not_descending` proves both failed descents to Γ pieces.
`adjacent_ids_retained` preserves distinct companion identities with identical
piece supports. `unary_occupied_slot` with `unary_slot_rotation_identity`
distinguishes occupancy from movement. The empty adjacent segment takes two
positive steps; its zero geometric length does not remove its label.

The R3 example-only common-iterate controls and R4 native relations are joined
by `GammaReturnOrbitExamples.native_control_power`, `native_control_iff` and
`nativeControlBijection`, proved from the actual recursive powers. Blank,
shared, adjacent, triple and two-piece native counts use these actual successor
and carrier proofs. C1's native count instead composes the new proved
native/affected bijection with its accepted physical two-curve certificate.
No orbit count is encoded in a new definition or accepted as an unproved field.

## Gate and final verification evidence

The unchanged accepted D5b.4b verifier first passed into a fresh ignored
preflight destination (24 main commands and the separate 59-command archive
audit). The new versioned verifier then ran each gate into its own fresh
non-overwriting evidence directory. Each gate compiled its mathematical and
example modules individually, the aggregate and root project; checked all
named and generated exact types; audited transitive kernel assumptions;
scanned nested sources/probes; and ran the separate 59-command archived
read-only audit. No historical evidence-writing wrapper was run.

| Checkpoint | Result | Main commands + archive commands | New names / theorems / kernel records (cumulative) |
|---|---|---|---|
| [R1](phase3_D5b4c_b_evidence/gates/R1_pass/verification_summary.json) | PASS | 26 + 59 | 69 / 57 / 80 |
| [R2](phase3_D5b4c_b_evidence/gates/R2/verification_summary.json) | PASS | 28 + 59 | 132 / 100 / 172 |
| [R3](phase3_D5b4c_b_evidence/gates/R3/verification_summary.json) | PASS | 30 + 59 | 173 / 131 / 226 |
| [R4](phase3_D5b4c_b_evidence/gates/R4/verification_summary.json) | PASS | 32 + 59 | 231 / 175 / 305 |
| [Fresh final audit](phase3_D5b4c_b_evidence/final/verification_summary.json) | PASS | 32 + 59 | 231 / 175 / 305 |

An initial R1 verifier-configuration attempt pointed to a nonexistent accepted
inventory directory; it failed before any audit command. The new verifier's
path was corrected to the actual accepted `final/` inventory, and the full R1
audit was rerun in `R1_pass/`. The original [diagnostic](phase3_D5b4c_b_evidence/gates/R1/verification_summary.json)
remains untouched. This was a new-verifier path error, not a changed inventory,
a mathematical obstruction or an integrity exception. Subsequent gates ran
only after the preceding full gate passed. Non-blocking standard linter and
deprecation warnings occur; all final compile/audit commands must exit zero.

Final evidence includes:

- [Exact new theorem statements](phase3_D5b4c_b_evidence/final/D5b4c_b_theorem_statements.txt),
  [named declarations](phase3_D5b4c_b_evidence/final/D5b4c_b_declarations.json),
  [all new constant types](phase3_D5b4c_b_evidence/final/D5b4c_b_all_constant_statements.txt)
  and [generated constant inventory](phase3_D5b4c_b_evidence/final/D5b4c_b_generated_constants.json).
- [New kernel records](phase3_D5b4c_b_evidence/final/D5b4c_b_kernel_audit.txt),
  [complete combined kernel audit](phase3_D5b4c_b_evidence/final/combined_kernel_audit.txt)
  and [physical certificate types](phase3_D5b4c_b_evidence/final/physical_example_results.json).
- [Separate archived audit](phase3_D5b4c_b_evidence/final/archive_readonly/verification_summary.json),
  [preservation manifest](phase3_D5b4c_b_evidence/preservation_manifest.json),
  [whitespace checks](phase3_D5b4c_b_evidence/final/whitespace_checks.json)
  and [output hashes](phase3_D5b4c_b_evidence/final/output_hashes.json).
- Per-gate source/verifier snapshots, source hashes, command logs, prior-gate
  type/dependency comparisons, exact aggregate/wrapper diffs, and before/after
  hashes. Earlier gate outputs are retained, not rewritten by the final audit.
- [Completion checks](phase3_D5b4c_b_evidence/completion_results.json), including
  final report hash, new-file scope, all prior output-manifest hashes and Git
  state.

To repeat the current final verification, select a **fresh** destination:

```sh
sh scripts/verify_phase3.sh --gate R4 \
  --out .lake/phase3_D5b4c_b/review_NEW_RUN \
  --prior docs/phase3_D5b4c_b_evidence/final
```

The verifier rejects an existing output directory. Historic gates retain their
own exact source/verifier snapshots; running an earlier gate against the final
eight-import aggregate intentionally fails its strict stage-scope check.

## Preservation and limitations

The full accepted implementation baseline contains 1,887 non-ignored files:
1,885 pre-specification accepted files plus the two approved D5b.4c-a Markdown
documents. All are checked individually. Exactly two existing accepted files
have the authorised changes: eight appended imports in `Phase3/All.lean`, and
the minimal audit version/selection change in `scripts/verify_phase3.sh`.
The other 1,885 accepted files remain byte-identical, including both approved
specification documents and all previous sources, inventories and evidence.

| Frozen baseline | Preservation requirement/result at each completed audit |
|---|---|
| Committed archive | All 871 committed blobs retained |
| A–C2 | All 738 named signatures and 1,552 kernel records retained individually |
| Phase II/non-Phase-III projection | All 2,114 records unchanged; 466 named Phase II types and 562 full Phase II constant-type checks reproduced byte-for-byte |
| Accepted Phase III through D5b.4b | All 747 names, 490 theorem types, 977 generated/named kernel records and exact types retained individually |
| Accepted combined records | All 3,091 original records retained individually |
| Final extended totals | 978 Phase III names, 665 theorems, 1,282 Phase III records; 3,396 combined records |
| Trusted foundations | Only `propext`, `Classical.choice`, `Quot.sound` permitted; no custom axioms, proof placeholders or proof escapes |
| Dependencies | Pinned Lean 4.34.1, no Lake packages/Mathlib added |
| Protected references | All six recorded reference hashes retained; neither protected tree was written or used as a command working directory |

The aggregate's final hash is
`30ef886d5956803ba9f97aed3614477bd145aaa8f8f9e70770b2352b291ac298`;
the wrapper's is
`378c9b720ccc44e8aa948239dbf4658160e326b5cb31e523df6866473a62dba3`.
Their accepted versions and exact authorised diffs are recorded separately.

Git remains on `phase3-D5-attachments-spec`, HEAD
`e6121550c13ce1729e5210407831416f4d57f4ba`. The index hash remains
`918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4`.
The v1 annotated object remains `42d2726b4febe495af69462284d8ece9ef070c57`,
pointing to `c47a5eae91281790758b73ae1269d6a3f1386300`. The v2 annotated object
remains `36fe0a1c5f4e92e0c307363fcce645b1bf868a97`, pointing to HEAD.
Tracked and staged diffs remain empty; accepted untracked Phase III work is
retained alongside the authorised new files. The working tree is intentionally
not clean: this milestone remains uncommitted for review.

No mathematical discrepancy or stronger hypothesis than the approved
specification was needed. The only organisational variations are small
per-gate example modules, the R3 example-only common-iterate count helpers,
and C1 count transfer via its already proved physical certificate. R2 and R4's
core compression remain independent of the slot factorisation. Stop at R4;
further implementation and archival actions require separate authorisation.
