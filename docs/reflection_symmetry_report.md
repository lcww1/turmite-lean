# Reflection symmetry at actual returns and equality of mirrored crossing counts — correspondence report

Status: **COMPLETE within its bounded scope** (written 2026-10-21 23:34 BST). The manuscript's reflection ς(x₁, x₂) = (x₁, −1 − x₂) on cells, sides and half-edges with involutivity, neighbour and cross compatibility, the colour change and the doubled-midpoint form; three reflected representatives kept apart (raw half-edge, physical edge, entry representative of a local arc), with the raw reflection reversing entry status and sending the axis edge to its other representative, and the entry-preserving representative fixing it; frozen-tiling equivariance for a reflection-invariant symbol field (tile pairing, frozen step on raw half-edges, curve connectivity, invariance of the origin component), and the reversal of the directed itinerary on entry representatives (ς(m_j) = m_{L−j}); one-lap preservation of symbol-field, visited-set and counter symmetry, its iteration, and the transfer to the ACTUAL symbol field, visited set and natural-number crossing counters at every return through the completed realisation chain; equality of crossing counts on reflected physical edges, of their parities, and of labels on mirror-image curve components at every return, even returns included; the blank-start corollaries; and the finite-vector mirror-compatibility corollary. No certificate carrying the desired history conclusions is introduced; symmetry of later returns is derived, never assumed. No empirical execution occurred. Every proof is kernel-checked (§9).

Branch `lean/reflection-symmetry-2026-10-21` from the reviewed baseline `ceb9960f5989f02e1680abdb47cd44ca91846dd8`. The instruction is recorded verbatim in [reflection_symmetry_instruction_verbatim.md](reflection_symmetry_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed. No existing definition or theorem statement was changed (the only edit to an existing module is the three new imports in `All.lean`).

## 1. Sources and what is formalised

THEOREM.md Step 9 (mirror symmetry: ς fixes the line x₂ = −½, interchanges the colours, maps the frozen tiling to itself, Γ_i to itself as an unoriented curve, reverses its orientation, ς(m_j) = m_{−j}; the induction hypothesis carried by the visit counts, v(ς(x)) = v(x), with σ₀ ς-invariant), THEOREM-ADDENDUM-3-DRAFT.md §§3.1–3.2 (the axis-parity theorem and its corollaries, among them 3.2.4: t_i(e) = t_i(ς(e)) for every edge, hence τ_{ς(K)} = τ_K) and §3.5 (Lemma C, the counting form), and the completed reports through [request_schedule_report.md](request_schedule_report.md).

**Formalised here**: the symmetry conclusion of Step 9 at every return — of the actual symbol field, the actual visited set and the actual crossing counters — and Corollary 3.2.4 in its counting form (equal natural-number counts on reflected physical edges, hence equal parities and equal labels on mirror-image components), from a block-aligned, reflection-invariant σ₀. The induction is carried, as in the manuscript, by the counts: here by the exact lap update's visit multiplicities and the counter update, through the existing realisation chain. **Not formalised** (§7): Theorem 3.1 (axis parity / the axis-zero theorem) and its exclusion argument, the exactly-two-crossings statement with L even and the two half-arcs above and below the axis, Corollaries 3.2.1–3.2.3, and anchor D.

## 2. Reflection conventions (`TurmiteLean/Parity/Reflection.lean`)

```
def reflectCell (c : Cell) : Cell := (c.1, -1 - c.2)                                     -- ς(x₁, x₂) = (x₁, −1 − x₂)
def reflectSide : Side → Side          -- north ↔ south; east, west fixed
def reflectHalfEdge (p) : LatticeHalfEdge := ⟨reflectCell p.cell, reflectSide p.side⟩    -- the RAW reflection
def reflectEntry (p) : LatticeHalfEdge := cross (reflectHalfEdge p)                       -- the ENTRY-PRESERVING representative
theorem reflectCell_involutive / reflectCell_ne / reflectSide_involutive / reflectHalfEdge_involutive / reflectEntry_involutive
theorem neighbour_reflect (c) (s) : neighbour (reflectCell c) (reflectSide s) = reflectCell (neighbour c s)
theorem cross_reflect (p) : cross (reflectHalfEdge p) = reflectHalfEdge (cross p)
theorem oddColour_reflect (c) : oddColour (reflectCell c) = !oddColour c
theorem midpoint_reflect (p) : midpoint (reflectHalfEdge p) = ((midpoint p).1, -2 - (midpoint p).2)     -- (u, v) ↦ (u, −2 − v)
theorem midpoint_fixed_iff (p) : midpoint (reflectHalfEdge p) = midpoint p ↔ (midpoint p).2 = -1          -- the fixed line v = −1
theorem midpoint_reflectEntry (p) : midpoint (reflectEntry p) = midpoint (reflectHalfEdge p)
theorem isEntry_reflect (p) : isEntry (reflectHalfEdge p) = !isEntry p                    -- raw reflection REVERSES entry status
theorem isEntry_reflectEntry (p) : isEntry (reflectEntry p) = isEntry p                   -- the entry-preserving representative keeps it
theorem reflectHalfEdge_axis : reflectHalfEdge axisEdge = cross axisEdge                  -- the axis edge goes to its OTHER representative
theorem reflectHalfEdge_axis_ne : reflectHalfEdge axisEdge ≠ axisEdge
theorem reflectEntry_axis : reflectEntry axisEdge = axisEdge
theorem arcEntry_reflect (hρ) (x) (s) (hs : entryB (oddColour x) s = true) :
    arcEntry (oddColour (reflectCell x)) (tiling σ (reflectCell x)) (reflectSide s) = reflectSide ((tiling σ x).mate s)
```

**The three representatives.** (i) The raw image `reflectHalfEdge p` is a half-edge of the image cell with the reflected side; it reverses entry status, because the colours change while north/south and east/west classes are preserved. (ii) The reflected PHYSICAL edge is the cross-pair {ς p, cross (ς p)}; both members have the reflected midpoint, and the raw reflection commutes with `cross`. (iii) The entry representative of the reflected LOCAL ARC of an entry side s of x is the reflected EXIT side of that arc — `reflectSide ((tiling σ x).mate s)` — i.e. the raw image of the arc's exit side (`arcEntry_reflect`), while the entry-preserving representative of the reflected physical edge of p is `reflectEntry p = cross (ς p)`, which lies in the neighbouring cell. In particular raw reflection sends `axisEdge` to `cross axisEdge` and does not fix it; `reflectEntry` fixes it. All conversions are proved from the existing definitions.

## 3. Frozen-tiling equivariance and orientation

```
def ReflInvariant (σ : SymbolField) : Prop := ∀ c, σ (reflectCell c) = σ c
theorem ofRotor_not (b) (r) : Tile.ofRotor (!b) r = (Tile.ofRotor b r).switch
theorem switch_mate_reflect (t) (s) : t.switch.mate (reflectSide s) = reflectSide (t.mate s)
theorem tiling_reflect (hρ : ReflInvariant σ) (c) : tiling σ (reflectCell c) = (tiling σ c).switch         -- same rotor, other colour
theorem internal_reflect (hρ) (p) : (tiling σ).internal (reflectHalfEdge p) = reflectHalfEdge ((tiling σ).internal p)
theorem Q_reflect (hρ) (p) : (tiling σ).curveGraph.Q (reflectHalfEdge p) = reflectHalfEdge (Q p);  power_reflect
theorem connected_reflect (hρ) (h : CurveConnected p q) : CurveConnected (reflectHalfEdge p) (reflectHalfEdge q);  connected_reflect_iff
theorem connected_reflectEntry (hρ) (h) : CurveConnected (reflectEntry p) (reflectEntry q);  connected_reflectEntry_iff
theorem onGamma_reflect (hρ) (p) : OnGamma σ (reflectHalfEdge p) ↔ OnGamma σ p;  onGamma_reflectEntry;  onGamma_reflect_side
theorem reflectEntry_Q (hρ) (p) : reflectEntry (Q p) = Qinv (reflectEntry p)                  -- entry representatives: the step is REVERSED
theorem Q_reflectEntry_Q (hρ) (p) : Q (reflectEntry (Q p)) = reflectEntry p
theorem power_reflectEntry (hρ) (n) (p) : power n (reflectEntry (power n p)) = reflectEntry p
theorem reflectEntry_itinerary (hρ) (lap : Lap σ) (n) (hn : n ≤ lap.length) : reflectEntry (itinerary σ n) = itinerary σ (lap.length - n)
```

The tile at the image cell is the switched tile — the manuscript's "ς maps each tile to the tile of the image cell with the same rotor", since the rotor is unchanged and the colour flips (`ofRotor_not`). The tile pairing commutes with the raw reflection (`switch_mate_reflect`, a finite table), hence so does the frozen step Q = cross ∘ internal on RAW half-edges, and connectivity is preserved. The origin component is invariant with both representatives of the axis edge accounted for: the raw image of the axis edge is `cross axisEdge`, joined to the axis edge by the external matching, so `OnGamma σ (ς p) ↔ OnGamma σ p`.

**Which map does what.** Raw reflection commutes with the frozen step but exchanges the two Q-orbits of a component (entry half-edges go to exit half-edges). The entry-preserving representative keeps entry status and REVERSES the traversal: ς(Q p) = Q⁻¹(ς p), and on the origin curve ς(m_n) = m_{L−n} within one period (`reflectEntry_itinerary`, from `power_reflectEntry` and the period). Spatial reflection is therefore not identified with reversal of every directed representation: raw half-edges are carried forward along the frozen step, entry representatives backward.

## 4. One-lap preservation, iteration and the actual returns (`TurmiteLean/Parity/ReflectionLap.lean`)

```
theorem visitCount_reflect (hρ) (x) : visitCount σ (reflectCell x) = visitCount σ x
theorem lapSymbols_reflect (hρ : ReflInvariant σ) : ReflInvariant (lapSymbols σ)
theorem exchanged_reflect (hρ) (x) : Exchanged σ (reflectCell x) ↔ Exchanged σ x
theorem gammaIndicator_reflect / gammaParity_reflect (hρ) (p) : … (reflectHalfEdge p) = … p
def VisitedReflInvariant (V) : Prop := ∀ c, V (reflectCell c) = V c;   def CountersReflInvariant (t) : Prop := ∀ p, t (reflectHalfEdge p) = t p
theorem lapVisited_reflect (hρ) (hV) : VisitedReflInvariant (lapVisited σ V);   lapCounters_reflect (hρ) (ht) : CountersReflInvariant (lapCounters σ t)
theorem lapIter_reflect (k) (σ) : ReflInvariant σ → ReflInvariant (lapIter k σ);   visitedIter_reflect;   countersIter_reflect
theorem return_symbols_reflect (σ₀) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (i) : ReflInvariant (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols
theorem return_visited_reflect … : VisitedReflInvariant (W σ₀ T_i).visited
theorem return_counters_reflect … : CountersReflInvariant (W σ₀ T_i).counters
theorem return_head (σ₀) (hb) (i) : incoming (W σ₀ T_i) = axisEdge
theorem return_tiling_reflect / return_connected_reflect / return_onGamma_reflect
```

**The lap-preservation argument.** The visit multiplicity of a cell is the number of its arcs on the origin curve, read on its two entry sides; the raw reflection maps the arcs of x onto the arcs of ς x (the tile pairing commutes with it) and the origin curve is invariant, so the three-way characterisation of the multiplicity by the sides of the cell (`visitCount_zero_iff`, `visitCount_one_iff`, `visitCount_two_iff`) transfers side by side (`onGamma_reflect_side`), giving `visitCount σ (ς x) = visitCount σ x`. With σ(ς x) = σ(x), the exact update `lapSymbols σ x = σ x + visitCount σ x` is symmetric; the exchange set, the visited-set update and the counter update `t + [· ∈ Γ]` follow. No finiteness and no H1 enter these abstract statements. They enter the transfer to the ACTUAL execution, which is the completed chain `W_returnTime`: block alignment gives finite rotor support and H1 at every stage (`stageH1`, through the propagated certificate), the exact one-lap realisation identifies the actual state at every return with the abstract stage state, and the iterated symmetry gives the symmetry of the actual symbol field, visited set and counters — stated field by field. The marked head is governed by its return convention: it is the incoming axis edge (`return_head`), whose raw reflection is the other representative of the same physical edge; the whole `WalkerState` is not claimed fixed by the raw reflection, and nothing asserts one-step equivariance of the genuine walker with unchanged rotor values — the target is completed laps and returns.

## 5. Mirrored history counts, parities and labels

```
theorem counters_mirror (σ₀) (hb) (hρ) (i) (p) : (W σ₀ T_i).counters (reflectHalfEdge p) = (W σ₀ T_i).counters p
theorem W_crossConsistent (σ₀) (n) : CrossConsistent (W σ₀ n).counters
theorem counters_mirror_entry … (p) : (W σ₀ T_i).counters (reflectEntry p) = (W σ₀ T_i).counters p
theorem historyParity_reflect … (p) : historyParity σ₀ hb i (reflectHalfEdge p) = historyParity σ₀ hb i p;   historyParity_reflectEntry
theorem mirror_label_eq (σ₀) (hb) (hρ) (i) {p q} (h : (tiling (lapIter i σ₀)).CurveConnected (reflectHalfEdge p) q) : historyParity σ₀ hb i q = historyParity σ₀ hb i p
theorem mirror_label_eq_entry … (h : CurveConnected (reflectEntry p) q) : historyParity q = historyParity p
theorem mirror_component_labels … (h : CurveConnected p q) : historyParity σ₀ hb i (reflectHalfEdge q) = historyParity σ₀ hb i p
theorem blank_reflInvariant : ReflInvariant blank;  blank_return_symbols_reflect;  blank_return_visited_reflect;  blank_counters_mirror;  blank_mirror_label_eq
```

The counts are the counters of the actual moves already formalised (`W_counters_eq_moves`: the number of moves crossing the physical edge), transferred to the return by `W_returnTime_counters`; no replacement counter is introduced, equality of mirrored histories is not assumed, and nothing is inferred from the final tiling alone — the symmetry is carried through the lap updates. `counters_mirror` is the natural-number statement t_i(ς e) = t_i(e) on raw reflected half-edges; `counters_mirror_entry` carries it to the other representative through the cross-consistency of the actual counters; `historyParity_reflect` is its parity; `mirror_label_eq` gives the label of the mirror image of a component — through `history_constant_on_curve`, which holds at EVERY return — so the labels of mirror-image curve components agree at every return, even returns included. **Exact hypotheses:** `BlockAligned σ₀`, `ReflInvariant σ₀`, and any return index i; no oddness is required by any theorem of this milestone (oddness is retained only where the existing decision theorems need it, none of which is used here). The blank-start corollaries instantiate σ₀ = 0.

## 6. The finite-vector compatibility corollary (`TurmiteLean/Parity/ReflectionVector.lean`)

```
theorem vector_mirror_coordinates (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (i) (sched) (vec : Fin sched.length → Parity) (hvec : VecCorrect σ₀ hb i sched vec)
    (j j' : Fin sched.length) (hmirror : (tiling (lapIter i σ₀)).CurveConnected (reflectHalfEdge (sched[j]).entry) (sched[j']).entry) : vec j = vec j'
theorem vector_mirror_coordinates_entry … (hmirror : CurveConnected (reflectEntry (sched[j]).entry) (sched[j']).entry) : vec j = vec j'
theorem schedule_mirror_coordinates … (vec : Fin (schedule R o ov items).length → Parity) (hvec) (j j') (hmirror) : vec j = vec j'
```

If two scheduled requests represent mirror-image components at the same actual return, their coordinates in a correct answer vector are equal: `VecCorrect` places each coordinate at the actual crossing parity of its request's entry, and the proved history symmetry with curve-label constancy equates the two parities. Component membership appears in the hypothesis of this semantic theorem only; no runtime oracle, cache, request, schedule or vector definition is changed. Nothing assumes that a supplied context list contains every reflected partner, and the schedule length is not claimed to be halved; operational mirror caching and a compressed vector interface are later milestones.

## 7. Proved history results versus the missing axis-exclusion argument

* **Proved** (this milestone): the conventions of §2; frozen-tiling equivariance and the orientation identities of §3; lap preservation and its iteration; symmetry of the actual symbol field, visited set and counters at every return; equal mirrored crossing counts, parities and component labels at every return; the blank corollaries; the vector compatibility corollary.
* **Not proved — the axis-exclusion argument of THEOREM-ADDENDUM-3-DRAFT.md §3.1 and its corollaries**: that a lap crosses the axis line exactly twice, northward only at the axis edge (the exclusion lemma for the even columns p ≠ 0), L even and Γ_i's two halves above and below the line (Step 9's "two arcs" paragraph); Theorem 3.1 (every frozen curve K ≠ Γ_i meeting the line has τ_K = 0, the axis-zero theorem); Corollary 3.2.1 (ς-invariant curves other than Γ_i have τ = 0), 3.2.2 (unit loops) and 3.2.3 (a curve meets the line iff it is ς-invariant, with exactly two crossings); anchor D's integration; and the planar intersection facts these rest on (transversality of the crossings, the alternation of sides along a closed curve). Mirror equality gives no value for a self-mirror curve: for a ς-invariant component the hypothesis of `mirror_label_eq` relates the component to itself, and anchor D is not derived from it.
* **Not extended**: the history conclusions hold for block-aligned reflection-invariant starts and the actual execution; they are not extended to arbitrary class-𝒜 certificates or to nonsymmetric starts. Nothing is inferred about parity elimination, necessity, state closure, a scaling law or any asymptotic conclusion on R.

## 8. Classical decisions; model versus implementation

The visit-count correspondence uses the classical case split on membership of the origin curve, as the existing `visitCount` definition does; everything else is finite case analysis on tiles, sides, colours and integer arithmetic. These are proved properties of the existing model, not executable code.

## 9. Verification evidence (`docs/reflection_symmetry_evidence/`)

`docs/request_schedule_evidence` was added to the verifier's protected archives, and the refusals rehearsed, BEFORE any verification write. `EVIDENCE=docs/reflection_symmetry_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](reflection_symmetry_evidence/verify_parity_output.txt)): PASS on its first and only run into a destination that did not exist — the root build, the Parity root, each of the forty-three modules compiled with `lake env lean`, the statement probe ([theorem_statements.txt](reflection_symmetry_evidence/theorem_statements.txt), 1123 named declarations, 81 added by this milestone), the kernel dependency audit over 2249 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](reflection_symmetry_evidence/kernel_axiom_audit.txt)), no placeholder token in the 45 Lean sources, and `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `scripts/verify.sh` was run on a scratch copy of the tree: PASS ([existing_verify_sh_output.txt](reflection_symmetry_evidence/existing_verify_sh_output.txt); its root audit covers 1552 declarations), the regenerated root statement files byte-identical to the repository's. The fourteen existing evidence archives are byte-identical to the baseline (`git diff --stat HEAD` over them is empty); the only changes to existing files are the three new imports in `All.lean` and the verifier (its header, the protected list gaining `docs/request_schedule_evidence`, the three new modules in the compile loop). Toolchain: Lean 4.34.1, Lake 5.0.0 ([toolchain.txt](reflection_symmetry_evidence/toolchain.txt)).

Refusal rehearsal on a scratch replica with a build shim ([refusal_rehearsal_log.txt](reflection_symmetry_evidence/refusal_rehearsal_log.txt)): a missing destination, the newly protected archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, ten earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — twenty-two refusals with status 2, no build invoked, the replica's checksum unchanged.

## 10. Remaining gaps

* The axis-exclusion argument and everything resting on it (§7): the exactly-two-crossings theorem, the axis-zero theorem, Corollaries 3.2.1–3.2.3, anchor D's integration.
* Deferred: operational mirror-pair caching, a compressed vector interface, automatic context production, automatic budget selection, the complete M6/M7 transducer; no trajectory dilation and no Addendum 4.
* The results concern block-aligned, reflection-invariant starts and the actual execution's returns; one-step equivariance of the genuine walker is neither claimed nor needed.
