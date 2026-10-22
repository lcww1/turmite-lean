# Certified mirror-orbit compression of the D-aware finite parity-input vector — correspondence report

Status: **COMPLETE within its bounded scope; the correctness of external coordinates remains conditional** (written 2026-10-22 23:09 BST). A compression adapter over the unchanged D tracer, completion, fold, provenance, schedule and vector interface: one supplied vector coordinate per represented mirror orbit of requested components. Three new modules: recognition of mirror relationships from the recorded request data (`MirrorRecognition`), a deterministic finite partition of the schedule positions with representatives by first schedule position and compressed coordinates (`MirrorPartition`), and compression/expansion with their round trips, the compatibility of actual-history-correct vectors, the integration with the unchanged D fold, and the preparation/fold footprint accounting (`MirrorCompression`). No tracer and no operational mirror cache is introduced; no new geometry, visitedness or parity oracle enters recognition or representative selection; actual history, component membership and symmetry appear only in theorem premises. No empirical execution occurred. Every proof is kernel-checked (§8).

Branch `lean/mirror-orbit-compression-2026-10-22` from the reviewed baseline `318ede3fd66524a7d6d31bdc3b9e544e602cde34` (confirmed as HEAD with a clean tree apart from the author's pre-existing untracked material before the branch was created). The commission is recorded verbatim in [mirror_orbit_compression_instruction_verbatim.md](mirror_orbit_compression_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed. No existing definition or theorem statement was changed (the only edit to an existing module is the three new imports in `All.lean`).

## 1. Sources and the boundary completed

The completed D-aware completion layer ([anchor_d_completion_report.md](anchor_d_completion_report.md): `scheduleD`, `foldDXFromEmpty`, `decode`/`encode`, `VecCorrect`, the D-aware provenance and soundness) and the reflection-symmetry results ([reflection_symmetry_report.md](reflection_symmetry_report.md): the entry-preserving reflection `reflectEntry p = cross (reflectHalfEdge p)`, `connected_reflectEntry`, `reflectEntry_involutive`, the stage symmetry `lapIter_reflect`, and the mirrored-history theorem `mirror_label_eq_entry`, which needs no odd return). The boundary completed here: the D-aware vector had one coordinate per scheduled request; mirror-image components were known to carry equal labels (`vector_mirror_coordinates_entry`) but nothing compressed the vector.

## 2. The recognition test (`TurmiteLean/Parity/MirrorRecognition.lean`)

```lean
theorem scheduleD_request_facts (hR) (hb) (o) (ho) (ov) (items) (req) (hreq : req ∈ scheduleD R o ov items) :
    isEntry req.entry = true ∧ req.entry ∈ req.path ∧ ∀ k, k ∈ req.path ↔ (isEntry k = true ∧ CurveConnected req.entry k)
theorem scheduleD_entry_isEntry / scheduleD_path_mem_iff
theorem scheduleD_connected_eq (hR hb o ho ov items) (r r') (hr) (hr') (h : CurveConnected r.entry r'.entry) : r = r'
theorem scheduleD_pos_distinct (hR hb o ho ov items) (a b) (ha) (hbn) (hab : a ≠ b) : ¬ CurveConnected (sched[a]).entry (sched[b]).entry
def MirrorTest (r r' : ParityRequest) : Prop := reflectEntry r.entry ∈ r'.path
def SameOrbit (T : Configuration) (e e' : LatticeHalfEdge) : Prop := T.CurveConnected e e' ∨ T.CurveConnected (reflectEntry e) e'
def OrbitRelated (r r' : ParityRequest) : Prop := r = r' ∨ MirrorTest r r' ∨ MirrorTest r' r
theorem scheduleD_mirrorTest_iff (hR hb o ho ov items) (r r') (hr) (hr') : MirrorTest r r' ↔ CurveConnected (reflectEntry r.entry) r'.entry
theorem scheduleD_raw_image_not_mem (hR hb o ho ov items) (r r') (hr) (hr') : reflectHalfEdge r.entry ∉ r'.path
theorem sameOrbit_refl (e) / sameOrbit_symm (hρ : ReflInvariant σ) / sameOrbit_trans (hρ)      -- an equivalence on a symmetric tiling
theorem scheduleD_orbitRelated_of_sameOrbit (hR hb o ho ov items) (r r') (hr) (hr') : SameOrbit … r.entry r'.entry → OrbitRelated r r'
theorem scheduleD_sameOrbit_of_orbitRelated (hR hb hρ o ho ov items) (r r') (hr) (hr') : OrbitRelated r r' → SameOrbit … r.entry r'.entry
theorem scheduleD_orbitRelated_iff (hR hb hρ o ho ov items) (r r') (hr) (hr') : OrbitRelated r r' ↔ SameOrbit (tiling (lapIter i σ₀)) r.entry r'.entry
```

**Schedule-level facts.** Every scheduled request's entry is an entry representative on its own recorded path, and the path is exactly the entry representatives of the entry's component (membership ⇔ entry status and connectedness — coverage and path-on-curve of the D tracer, through the receipt the request came from); two scheduled requests on one component are one request (from `foldDX_requests_distinct`, no answer correctness), so distinct positions are on distinct components (with `scheduleD_posInjective`).

**The test** reads two recorded fields — `reflectEntry req.entry` and another request's saved closed path — and asks no oracle. **Exact correspondence** (`scheduleD_mirrorTest_iff`): at an actual return with a correct rotor oracle, the test holds iff the entry-preserving image of r's entry lies on r'’s component; reflection invariance is NOT needed for this correspondence (the image is an entry by `isEntry_reflectEntry`, and the path is the component's entry representatives). The RAW image `reflectHalfEdge r.entry` is an exit half-edge (`isEntry_reflect`) and never lies on a saved path (`scheduleD_raw_image_not_mem`): raw reflection, entry-preserving reflection and the reflected local arc (`arcEntry_reflect`) are kept apart, and nothing assumes the directed paths are reflected in the same order (the entry-preserving representation reverses the traversal, `reflectEntry_Q`). **The semantic orbit relation** is an equivalence on a reflection-symmetric tiling (`connected_reflectEntry` and `reflectEntry_involutive`); on the schedule the operational relation coincides with it (`scheduleD_orbitRelated_iff`): the direction from the test to the semantics needs the stage symmetry — derived from the preservation theorem `lapIter_reflect` applied to the initial reflection invariance — for the reversed test; the direction from the semantics to the test needs the actual geometry only.

## 3. Partition and indexing (`TurmiteLean/Parity/MirrorPartition.lean`)

```lean
noncomputable def firstBelow (p : Nat → Prop) : Nat → Option Nat        -- the least k < i with p k; firstBelow_some / _none / _isSome
def natIndexOf : List Nat → Nat → Option Nat                             -- first index; natIndexOf_some / _of_mem / _getElem (strictly increasing lists)
def relatedPos (sched) (a b : Nat) : Prop := ∃ (ha : a < sched.length) (hb : b < sched.length), OrbitRelated (sched[a]'ha) (sched[b]'hb)
noncomputable def repFuel (sched) : Nat → Nat → Nat                      -- structural recursion on a fuel bound
noncomputable def rep (sched) (a : Nat) : Nat := repFuel sched a a      -- a, or the representative of the FIRST earlier related position
theorem rep_of_some (h : firstBelow (fun k => relatedPos sched a k) a = some j) : rep sched a = rep sched j;  rep_of_none (h : … = none) : rep sched a = a
theorem rep_le (sched a) : rep sched a ≤ a;  rep_idem (sched a) : rep sched (rep sched a) = rep sched a;  rep_lt_of_ne
theorem rep_min_aux (htrans) : ∀ m a, a < m → a < n → relatedPos sched a (rep sched a) ∧ ∀ k, relatedPos sched a k → rep sched a ≤ k
theorem rep_eq_iff (htrans) (a b) (ha) (hb) : rep sched a = rep sched b ↔ relatedPos sched a b
noncomputable def reps (sched) : List Nat := (List.range sched.length).filter (fun a => decide (rep sched a = a))
noncomputable def cdim (sched) : Nat := (reps sched).length
theorem mem_reps : a ∈ reps sched ↔ a < sched.length ∧ rep sched a = a;  cdim_le : cdim sched ≤ sched.length;  cdim_nil : cdim [] = 0;  reps_nil
theorem reps_strictMono (a b) (ha hb) (hab : a < b) : (reps sched)[a] < (reps sched)[b]
theorem rep_mem_reps (a) (ha) : rep sched a ∈ reps sched;  reps_lt (k) (hk) : (reps sched)[k] < sched.length;  reps_rep : rep sched ((reps sched)[k]) = (reps sched)[k]
noncomputable def coordNat (sched) (a) : Nat := (natIndexOf (reps sched) (rep sched a)).getD 0;  theorem coordNat_spec
noncomputable def coord (sched) (a : Fin sched.length) : Fin (cdim sched);  repFin (sched) (k : Fin (cdim sched)) : Fin sched.length;  repPos (sched) (a) : Fin sched.length
theorem reps_coord (a) : (reps sched)[(coord sched a).1] = rep sched a.1;  repFin_coord : repFin sched (coord sched a) = repPos sched a
theorem coord_repFin (k) : coord sched (repFin sched k) = k;  coord_surjective;  coord_eq_iff_rep : coord sched a = coord sched b ↔ rep sched a.1 = rep sched b.1;  coord_repPos
theorem partition_det (h : sched' = sched) : cdim sched' = cdim sched ∧ reps sched' = reps sched ∧ ∀ a, rep sched' a = rep sched a
theorem scheduleD_relatedPos_iff / scheduleD_relatedPos_trans / scheduleD_rep_sameOrbit / scheduleD_rep_eq_iff     (hR hb hρ o ho ov items)
theorem scheduleD_coord_eq_iff (hR hb hρ o ho ov items) (a b : Fin n) : coord sched a = coord sched b ↔ SameOrbit (tiling (lapIter i σ₀)) (sched[a.1]).entry (sched[b.1]).entry
theorem scheduleD_class_le_two (hR hb hρ o ho ov items) (a b b') (hab : coord a = coord b) (hab' : coord a = coord b') (hb₁ : b ≠ a) (hb₂ : b' ≠ a) : b = b'
```

**Definitions** use the recorded request list alone. The representative of a position is itself when no earlier position is related to it, else the representative of the first earlier related position — stable representatives by first schedule position; `firstBelow` is the generic least-index search and `repFuel` makes the recursion structural. Unconditionally: representatives precede their positions, are their own representatives (consistency), the representatives list is a strictly increasing filter of `List.range` (so its first-index search is injective), the compressed dimension is at most the schedule length and is zero on the empty schedule (handled explicitly: `cdim_nil`, `reps_nil`, and the coordinate maps on `Fin 0` are vacuous), every position's coordinate names its representative (complete coverage, `reps_coord`), every coordinate is the coordinate of its representative (`coord_repFin`, `coord_surjective`), and coordinates agree exactly when representatives do.

**Classification** on an actual D-aware schedule (a realising record at the return, block alignment, initial reflection invariance, a correct rotor oracle): `relatedPos` is reflexive and symmetric unconditionally and transitive by the coincidence theorem, so the representative is the least position of its class and `scheduleD_coord_eq_iff` holds — two positions share a compressed coordinate exactly when their components are equal or mirror images — derived from the recognition theorem, never assumed. **At most two members per class**: the members other than a given one all lie on the mirror image of its component (request-component uniqueness excludes its own component), hence on one component, hence coincide. Nothing assumes every reflected partner is scheduled — a represented orbit with one requested member is a singleton — and no halving or self-mirror classification is claimed.

## 4. Compression, expansion and the exact round-trip conditions (`TurmiteLean/Parity/MirrorCompression.lean`)

```lean
noncomputable def compress (sched) (vec : Fin sched.length → Parity) : Fin (cdim sched) → Parity := fun k => vec (repFin sched k)
noncomputable def expand (sched) (w : Fin (cdim sched) → Parity) : Fin sched.length → Parity := fun a => w (coord sched a)
def ClassConstant (sched) (vec) : Prop := ∀ a, vec a = vec (repPos sched a)
theorem compress_expand (sched w) : compress sched (expand sched w) = w                                   -- unconditional
theorem expand_compress (sched vec) (h : ClassConstant sched vec) : expand sched (compress sched vec) = vec
theorem classConstant_of_expand_compress (h : expand sched (compress sched vec) = vec) : ClassConstant sched vec   -- the exact condition
theorem classConstant_expand (sched w) : ClassConstant sched (expand sched w)
theorem historyParity_eq_of_connected (σ₀ hb i) (h : CurveConnected p q) : historyParity σ₀ hb i p = historyParity σ₀ hb i q    -- no odd return
theorem sameOrbit_label (σ₀ hb hρ i) (h : SameOrbit (tiling (lapIter i σ₀)) e e') : historyParity σ₀ hb i e' = historyParity σ₀ hb i e
def CompCorrect (σ₀ hb i) (sched) (w : Fin (cdim sched) → Parity) : Prop := ∀ k, historyParity σ₀ hb i (sched[(repFin sched k).1]).entry = w k
theorem classConstant_of_vecCorrect (hR hb hρ o ho ov items) (vec) (hvec : VecCorrect σ₀ hb i (scheduleD …) vec) : ClassConstant (scheduleD …) vec
theorem vecCorrect_of_compCorrect (hR hb hρ o ho ov items) (w) (hw : CompCorrect σ₀ hb i (scheduleD …) w) : VecCorrect σ₀ hb i (scheduleD …) (expand (scheduleD …) w)
theorem compCorrect_of_vecCorrect (hb sched vec) (hvec) : CompCorrect σ₀ hb i sched (compress sched vec)
theorem vecCorrect_expand_compress (hR hb hρ o ho ov items) (vec) (hvec) : expand (scheduleD …) (compress (scheduleD …) vec) = vec
```

**Round trips.** Compression after expansion recovers every compressed vector, unconditionally, from the proved indexing (`coord_repFin`). Expansion after compression recovers a full vector EXACTLY when it is constant on the recognised classes (`expand_compress` and its converse `classConstant_of_expand_compress`); the identity is not claimed for other full vectors. **Compatibility.** Half-edges in one orbit carry equal actual crossing parities at every return (equal components through `history_constant_on_curve`, mirror images through `mirror_label_eq_entry`), so every actual-history-correct D vector is constant on the classes. **The compressed correctness predicate** states that each coordinate is the actual parity at its representative's entry — actual history at representatives, not the desired decisions — and it suffices for the expanded vector's `VecCorrect` premise; compression of a correct vector is compressed-correct.

## 5. Integration with the unchanged D fold

```lean
noncomputable def compressedFold (R o ov items) (w : Fin (cdim (scheduleD R o ov items)) → Parity) := foldDXFromEmpty R o ov (decode (scheduleD …) (expand (scheduleD …) w)) items
theorem compressedFold_eq_full (vec) (h : ClassConstant (scheduleD …) vec) : compressedFold R o ov items (compress (scheduleD …) vec) = foldDXFromEmpty R o ov (decode (scheduleD …) vec) items
theorem compressed_requests (w) : ReceiptDX.requests (compressedFold …).1 = scheduleD R o ov items;  compressed_coordinates_le : cdim (scheduleD …) ≤ (requests).length
theorem compressed_exhaustion_explicit / compressed_axis_explicit (w) : … exhaustion and D outcomes as in the unchanged fold
theorem compressed_input_root_coordinate (w) (j rc) (hj) (req v) (hin) : ∃ a : Fin n, sched[a] = req ∧ v = w (coord sched a) ∧ (reps sched)[(coord sched a).1] = rep sched a.1
theorem compressed_decisions_correct (hR hb hi hρ o ho ov hov items hvalid w) (hw : CompCorrect …) : ∀ rc ∈ (compressedFold …).1, ∀ v, value = some v → decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v
theorem compressed_complete (hR hb o ho ov items w hbudget) / compressed_complete_correct (… hw hbudget) / compressed_prov_history (… hw)
theorem compressed_axis_history (hR hb hρ o ho ov items hvalid w) / compressed_axis_decision (+ hi)        -- D's zero, no compressed-vector correctness
theorem compressed_paired_inputs (hR hb hρ o ho ov items w rc rc' hrc hrc' req req' v v' hin hin' a a' ha ha') (hmirror : SameOrbit … (sched[a]).entry (sched[a']).entry) : v = v'
```

The expanded vector is fed into the unchanged vector interface; a compatible full vector and its compression produce exactly the same completed execution — receipts with their D witnesses, paths, supplied labels, cache and transcript — because the answer functions coincide (`expand_compress`). Decision correctness, conditional completeness under adequate budgets and explicit exhaustion lift through the D vector theorems; D's zero label and decision bit need no compressed-vector correctness. Each external-input provenance root is a scheduled request at a position whose supplied label is the coordinate of that position's orbit, with the representative named (`compressed_input_root_coordinate`); two inputs whose requests lie on equal or mirror-image components carry one label (`compressed_paired_inputs`). **Counting is explicit**: the request events of the compressed interface are the whole schedule (`compressed_requests`), the number of supplied coordinates is `cdim`, at most the number of request events; the unchanged fold may emit two request events carrying the same compressed coordinate, and nothing claims fewer requests, queries, trace steps or measured work.

## 6. Footprint accounting

```lean
theorem foldDX_input_value (R o ov a) (items c req v) : Event.input req v ∈ (foldDX R o ov a items c).2.2 → v = a req
noncomputable def prepFootprint (R o ov items) : List Event := (foldDXFromEmpty R o ov dummyAnswer items).2.2
theorem scheduleD_det (R o o' ov ov' items) (h : ∀ q, Event.query q ∈ prepFootprint R o ov items → q.AgreesWith R o' ov') : scheduleD R o' ov' items = scheduleD R o ov items
theorem layout_det (… h) : cdim (scheduleD R o' ov' items) = cdim (scheduleD R o ov items) ∧ reps … = reps … ∧ ∀ a, rep … a = rep … a
noncomputable def transportVec {S S'} (hS : S' = S) (w : Fin (cdim S) → Parity) : Fin (cdim S') → Parity := fun k => w (Fin.cast (congrArg cdim hS) k)
theorem transport_expand_decode (hS : S' = S) (w) : decode S' (expand S' (transportVec hS w)) = decode S (expand S w)
noncomputable def fixedFold (R o ov) (S) (w : Fin (cdim S) → Parity) (items) := foldDXFromEmpty R o ov (decode S (expand S w)) items
theorem fixedFold_det (R o o' ov ov' S w items) (h : ∀ ev ∈ (fixedFold R o ov S w items).2.2, ev.AgreesWith R o' ov' (decode S (expand S w))) : fixedFold R o' ov' S w items = fixedFold R o ov S w items
theorem compressedFold_eq_fixedFold : compressedFold R o ov items w = fixedFold R o ov (scheduleD R o ov items) w items
theorem compressedFold_footprint_det (hprep) (w) (hfold) : compressedFold R o' ov' items (transportVec (scheduleD_det … hprep) w) = compressedFold R o ov items w
```

The partition reads nothing beyond the request list (`partition_det`). The schedule itself is constructed by the empty-cache dummy fold, whose recorded events are the **preparation footprint**; its parity-input events carry the constant dummy answer and no information (`foldDX_input_value`), so agreement of a second oracle pair on its QUERY events gives the same schedule (`scheduleD_det`, from the unchanged `foldDX_det`) and the same layout (`layout_det`). Only then are dependent vector indices identified, by the explicit transport `transportVec` through `Fin.cast` along the schedule equality (`transport_expand_decode`, proved by substituting the equality). For a supplied fixed layout the interface's finite-footprint determinism is the unchanged D fold's (`fixedFold_det`); the preparation and completed-fold footprints are stated separately and combined in `compressedFold_footprint_det`. Layout stability is never inferred from the later fold's footprint alone, and the schedule's construction is not described as a free preliminary pass. These are arbitrary-oracle operational results, separate from the actual-history soundness of §5.

## 7. Assumptions by theorem

* **Operational, no semantic premise**: the definitions of §§3–4, `rep_le`, `rep_idem`, `rep_min_aux`/`rep_eq_iff` (transitivity as a hypothesis), `reps_strictMono`, `cdim_le`, `cdim_nil`, `coord_repFin`, `coord_surjective`, `coord_eq_iff_rep`, `partition_det`, `compress_expand`, `expand_compress`/`classConstant_of_expand_compress`, `compressedFold_eq_full`, `compressed_requests`, `compressed_coordinates_le`, `compressed_exhaustion_explicit`, `compressed_axis_explicit`, `compressed_input_root_coordinate`, `foldDX_input_value`, `scheduleD_det`, `layout_det`, `transport_expand_decode`, `fixedFold_det`, `compressedFold_footprint_det`.
* **Actual geometry only** (`hR : RealisesArcs R σ₀ i`, `hb : BlockAligned σ₀`, `ho : RotorOracleCorrect`): `scheduleD_request_facts`, `scheduleD_connected_eq`, `scheduleD_pos_distinct`, `scheduleD_mirrorTest_iff`, `scheduleD_raw_image_not_mem`, `scheduleD_orbitRelated_of_sameOrbit`, `compressed_complete`.
* **Actual geometry and initial reflection invariance** (`hρ : ReflInvariant σ₀`, the stage symmetry derived by `lapIter_reflect`; no odd return): `sameOrbit_symm`/`sameOrbit_trans` (on any symmetric field), `scheduleD_sameOrbit_of_orbitRelated`, `scheduleD_orbitRelated_iff`, `scheduleD_relatedPos_trans`, `scheduleD_rep_sameOrbit`, `scheduleD_rep_eq_iff`, `scheduleD_coord_eq_iff`, `scheduleD_class_le_two`, `sameOrbit_label` (hb, hρ), `classConstant_of_vecCorrect`, `vecCorrect_of_compCorrect`, `vecCorrect_expand_compress`, `compressed_paired_inputs`, and with valid contexts `compressed_axis_history`.
* **Full soundness** (`hR`, `hb`, `hi : i % 2 = 1` for the decision formulas and the parity-transfer lemmas of the D fold, `hρ`, `ho`, `hov : VisOracleCorrect`, valid supplied contexts, and `CompCorrect` on the D-aware schedule — the empty-cache specialisation of the fold): `compressed_decisions_correct`, `compressed_complete_correct`, `compressed_prov_history`, `compressed_axis_decision` (which needs `hi` and valid contexts but no `CompCorrect`).

Budgets and contexts remain externally supplied; the correctness of external coordinates remains conditional; no necessity or minimality result on the blank trajectory is supplied; nothing is extended to nonsymmetric starts or arbitrary class-𝒜 certificates.

## 8. Verification evidence (`docs/mirror_orbit_compression_evidence/`)

`docs/anchor_d_completion_evidence` was added to the verifier's protected archives (header, Python list; the three new modules in the compile loop), and the refusals rehearsed, BEFORE any verification write. **Two verifier runs were needed, and both are reported.** The first `EVIDENCE=docs/mirror_orbit_compression_evidence sh scripts/verify_parity.sh` into the absent destination failed at the statement probe: a docstring in `MirrorRecognition.lean` wrapped onto a line beginning with the word "theorem", and the generator's line-anchored declaration regex emitted `#check @TurmiteLean.Parity.of`, an unknown identifier (the kernel audit and every module compile had already passed). The failed run's partial output — the verifier-generated files and the two logs copied beside them — was removed (it was this session's own, uncommitted output, not an archive), the docstring line was rewrapped (a comment; no Lean declaration changed), and the second run into the again-absent destination PASSED ([verify_parity_output.txt](mirror_orbit_compression_evidence/verify_parity_output.txt)): the root build, the Parity root, each of the fifty-nine modules compiled with `lake env lean`, the statement probe ([theorem_statements.txt](mirror_orbit_compression_evidence/theorem_statements.txt), 1585 named declarations, 117 added by this milestone — 96 theorems and 22 definitions across the three modules), the kernel dependency audit over 3199 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](mirror_orbit_compression_evidence/kernel_axiom_audit.txt)), no placeholder token in the 61 Lean sources, and `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `scripts/verify.sh` was run on a scratch copy of the tree: PASS ([existing_verify_sh_output.txt](mirror_orbit_compression_evidence/existing_verify_sh_output.txt); its root audit covers 1552 declarations), the regenerated root statement files byte-identical to the repository's. The nineteen existing evidence archives are byte-identical to the baseline (`git diff --stat HEAD` and `git status --porcelain` over them are empty); the only changes to existing files are the three new imports in `All.lean`, the regenerated `TheoremStatements.lean` (117 added lines, none removed) and the verifier (its header, the protected list gaining `docs/anchor_d_completion_evidence`, the three new modules in the compile loop). Toolchain: Lean 4.34.1, Lake 5.0.0 ([toolchain.txt](mirror_orbit_compression_evidence/toolchain.txt)).

Refusal rehearsal on a scratch replica with a build shim ([refusal_rehearsal_log.txt](mirror_orbit_compression_evidence/refusal_rehearsal_log.txt)): a missing destination, the newly protected archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, all eighteen earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — thirty refusals with status 2, no build invoked, the replica's checksum unchanged.

## 9. Remaining gaps

* Deferred: operational mirror caching, automatic context and budget production, executable extraction, the complete M6/M7 transducer and further residual elimination.
* The recognition test is exact at an actual return; on an arbitrary request list the partition is still well defined and deterministic, but its classes carry no semantic meaning and the round trip `expand ∘ compress` holds only on class-constant vectors.
* No statement relates `cdim` to the number of mirror pairs actually present, to halving, or to self-mirror curves; `compressed_coordinates_le` is the only counting fact.
