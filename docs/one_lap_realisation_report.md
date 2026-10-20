# One-lap realisation milestone — correspondence report

Status: **COMPLETE within its bounded scope.** The conditional one-lap realisation theorem `one_lap_realisation` is kernel-checked: under a finite origin component and H1, the actual L²R² walker (a genuine turn–increment–move rule, defined independently of every lap construct) follows the frozen directed itinerary of the axis edge for exactly one period, first returns its head to (0, N) at the end of that period, and its final symbols, visited set and counters are the abstract lap updates `lapSymbols`, `lapVisited`, `lapCounters` of the parity milestone. Nothing empirical was run; no sample trajectory was evaluated.

Branch `lean/one-lap-realisation-2026-10-20` from the reviewed parity milestone `d15cbfc`. The instruction is recorded verbatim in [one_lap_realisation_instruction_verbatim.md](one_lap_realisation_instruction_verbatim.md) (received 2026-10-20, 23:18 BST). `vant-hunts` and `Turmites` were read only; the pre-existing untracked material is untouched.

## 1. The theorem (exact statement)

```
theorem one_lap_realisation (σ : SymbolField) (V : Cell → Bool) (t : Counters)
    (hfin : FiniteOrigin σ) (h1 : H1 σ) :
    ∃ L : Nat, 0 < L ∧
      (∀ i j, i < L → j < L → itinerary σ i = itinerary σ j → i = j) ∧
      (∀ p, isEntry p = true → (OnGamma σ p ↔ ∃ n, n < L ∧ itinerary σ n = p)) ∧
      itinerary σ L = axisEdge ∧ (∀ n, 0 < n → n < L → itinerary σ n ≠ axisEdge) ∧
      (∀ n, n ≤ L → incoming (run n (initial σ V t)) = itinerary σ n) ∧
      AtOrigin (run L (initial σ V t)) ∧ (∀ n, 0 < n → n < L → ¬ AtOrigin (run n (initial σ V t))) ∧
      (run L (initial σ V t)).symbols = lapSymbols σ ∧
      (run L (initial σ V t)).visited = lapVisited σ V ∧
      (run L (initial σ V t)).counters = lapCounters σ t
```

with `FiniteOrigin σ := FinitePorts {s : LatticeHalfEdge // OnGamma σ s}` (the origin component has an exhaustive list — the existing finite-carrier form used by `component_finite`) and `H1 σ := ∀ x, visitCount σ x = 2 → parity (σ x) = 0`. The two hypotheses are the only mathematical ones. No certificate, block alignment, reachability or reflection symmetry is assumed. `V` and `t` are arbitrary: the update equalities need no condition on them; for their *interpretation* as the visited set and the crossing counts so far, `t` should be cross-consistent, which the actual steps preserve (`run_crossConsistent`) exactly as the abstract update does (`lapCounters_crossConsistent`).

Reading of the conjuncts: (i)–(iv) the itinerary over `[0, L)` is one complete directed traversal of the origin curve — injective, reaching every entry half-edge of the curve (every arc once), the axis edge recurring exactly at `L`; (v) the walker's head is the n-th itinerary half-edge for every `n ≤ L`; (vi)–(vii) the head is (0, N) at `L` and at no `0 < n < L` — a return of the head, not equality of the state; (viii)–(x) the lap updates are realised.

**Representation conditions.** The head `(c, h)` (cell, heading) is represented by the incoming half-edge `incoming = ⟨c, h.opposite⟩`; THEOREM.md's initial state (0, N) is the half-edge `axisEdge = ⟨(0, 0), south⟩` (the walker heading north entered the origin cell through its south side; `midpoint axisEdge = (0, −1)` in doubled coordinates is the manuscript's m₀ = (0, −½)). `AtOrigin w ↔ incoming w = axisEdge` is proved (`atOrigin_iff`). The only other representation fact is the arrival class (§3), which is proved invariant, not assumed. Symbols are `Fin 4`, the increment is `+ 1` modulo 4.

## 2. Actual dynamics (definitions, independent of the lap constructs)

`TurmiteLean/Parity/Walker.lean`. Headings are the four `Side`s as directions of motion; `turnLeft`/`turnRight` are the quarter turns and `turn r` the turn of a rotor. `WalkerState` = (symbols, cell, heading, visited, counters). The genuine step is

```
exitSide w = turn (rotorOf (w.symbols w.cell)) w.heading
step w = { symbols  := fun c => if c = w.cell then w.symbols c + 1 else w.symbols c,
           cell     := neighbour w.cell (exitSide w),  heading := exitSide w,
           visited  := fun c => w.visited c || decide (c = w.cell),
           counters := fun p => w.counters p + if p = ⟨w.cell, exitSide w⟩ ∨ p = cross ⟨w.cell, exitSide w⟩ then 1 else 0 }
```

— read the symbol at the current cell, turn by its rotor, increment that symbol modulo 4, move one cell. `run n` iterates it; `initial σ V t` is the state (σ, (0,0), north, V, t). Visitedness: the cell at which a step is taken becomes visited. Counters: each move crosses one physical edge and increments both of its half-edge representatives (`step_crossConsistent`); the initial incoming axis edge is never counted at time zero — the last move of the lap crosses it once. `step` does not mention `lapSymbols`, `visitCount`, the itinerary or any witness.

**Correspondence with the tile pairing (proved).** `turn_eq_mate : entryB odd h.opposite = true → turn r h = (Tile.ofRotor odd r).mate h.opposite`: on the arrival class (the incoming side is an entry side of the cell's checkerboard colour) the turn rule *is* the existing Step-2 tile table, checked by finite case analysis over colour × rotor × heading. Hence `exit_eq_internal` (the exit half-edge is the tile mate of the incoming half-edge in the current symbols' tiling) and `incoming_step : Arrival w → incoming (step w) = (tiling w.symbols).curveGraph.Q (incoming w)`: one actual step is the existing frozen step `Q = segment ∘ repairing = cross ∘ internal` — composition order checked explicitly: first the tile pairing inside the cell, then the crossing to the neighbour, which is the walker's "exit through the mate, enter through the opposite side". `arrival_step`/`arrival_run`: the arrival class is preserved (the mate of an entry side is an exit side, `internal_entry`, and crossing flips it back, `cross_entry`); `arrival_initial` holds by computation.

## 3. Geometric results: the frozen itinerary (definitions and proofs)

`TurmiteLean/Parity/Itinerary.lean`. `itinerary σ n := (tiling σ).curveGraph.power n axisEdge`, the directed Q-orbit of the axis edge; `itinerary_succ : itinerary σ (n+1) = cross ((tiling σ).internal (itinerary σ n))`. Four objects are distinguished: half-edge representatives, physical edges (`cross`-pairs), tile arcs (`internal`-pairs) and the directed entry-side orbit. `itinerary_entry`: the orbit consists of entry half-edges (`power_entry`). The undirected origin component is NOT one orbit: by the existing `connected_iff_two_orbits` it is the orbit of `axisEdge` together with the orbit of `cross axisEdge`; the latter consists of exit half-edges, so an *entry* half-edge lies on the origin curve iff the directed orbit reaches it (`Lap.onGamma_entry_iff`), and within one period exactly once (`Lap.injective`, from the existing `period_representatives_injective`).

`exists_lap : FiniteOrigin σ → Nonempty (Lap σ)`: from the finite carrier, `finite_sequence_repeats` gives a repetition of the orbit, `power_injective` a positive period, and `exists_least_nat` the minimal one. `Lap σ` records that primitive datum (length, positivity, period, minimality) and nothing else; it does not assume the realisation theorem.

Counting facts (all proved): `occurrences_eq_visitCount` — each cell occurs `visitCount σ x` times in a period (hence 0, 1 or 2: `visitCount_le_two`), because an occurrence is an entry half-edge of the cell on the curve, there are at most two such (one per arc), and each is reached exactly once; `crossings_eq_gammaIndicator` — each physical edge of the origin curve is crossed exactly once per period and no other edge is crossed, for either representative (the entry representative is reached exactly once; the exit representative is the mate of a reached entry; the shift by one move is handled by `exists_succ_iff`); `axis_iff` — the axis edge recurs exactly at the multiples of the period, so the first return is at `L`. The list lemmas `countP_or_disjoint`, `countP_le_one_of_injective`, `countP_range_injective` are the only counting tools; they use the standard library's `countP` lemmas.

## 4. Actual dynamics meet geometry: the prefix induction (proof)

`TurmiteLean/Parity/Realisation.lean`. `Prefix σ V t n` is the invariant: the head is `itinerary σ n`; every symbol is `σ x + increment (visitsBefore σ n x)` (initial symbol plus the number of previous visits); the visited set is `V x || (0 < visitsBefore σ n x)`; the counters are `t p + crossingsBefore σ n p` (the crossings of the moves already taken). `prefix_zero` is the initial state. `step_realises` proves one step from any state satisfying the invariant at `n < L` realises the frozen move: the number of previous visits of the current cell is at most one (`visitsBefore σ n x + 1 ≤ occurrences x = visitCount σ x ≤ 2`, the occurrence at `n` itself counting), so by `rotorOf_visits` the current rotor equals the initial rotor — if there was one previous visit the cell is doubly passed by the frozen curve, H1 makes its initial symbol even, and `rotorOf_add_one` with even parity keeps the rotor; the actual exit half-edge is therefore the frozen tile mate (`exit_eq_internal`), the next head is `itinerary σ (n+1)`, and the symbol, visited-set and counter updates agree with `visitsBefore_succ`, `crossingsBefore_succ`. `prefix_invariant` is the induction up to `L`; `one_lap_realisation` assembles it with the lap's counting facts. `Certificate.h1` derives H1 from any existing certificate (both arc labels of a doubly passed cell equal the origin label, so the parity is `o + o = 0`); `one_lap_realisation_of_certificate` is the corollary, the principal theorem being independent of certificates.

## 5. Verification evidence

`EVIDENCE=docs/one_lap_realisation_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](one_lap_realisation_evidence/verify_parity_output.txt)): PASS — root build, the Parity root `TurmiteLean.Parity.All` (now ten modules), each module compiled with `lake env lean`, 205 named declarations ([theorem_statements.txt](one_lap_realisation_evidence/theorem_statements.txt)), 361 audited constants with dependencies only within {`propext`, `Classical.choice`, `Quot.sound`} ([kernel_axiom_audit.txt](one_lap_realisation_evidence/kernel_axiom_audit.txt); `turn_eq_mate` depends on no axiom), no placeholder token in the 12 Lean sources, and the existing `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `sh scripts/verify.sh` also passes ([existing_verify_sh_output.txt](one_lap_realisation_evidence/existing_verify_sh_output.txt)) and changes no tracked file; the parity milestone's own evidence directory is unchanged. Toolchain: Lean 4.34.1, Lake 5.0.0, standard library only.

## 6. Remaining bridges and assumptions (explicit)

1. **Finite origin curves remain a hypothesis.** `FiniteOrigin σ` is assumed; finite-support closure (THEOREM.md Step 2's finiteness of the curves at every return of a block-aligned start) is not proved here.
2. **H1 is a hypothesis of the principal theorem.** It is derived from a certificate (`Certificate.h1`), but recurrence from block-aligned starts, the existence of the crossing-parity certificate at every return, and the identification of certificates with actual history are not proved.
3. **One lap only.** The theorem realises the first lap from the initial configuration; iterating it to later returns requires the finiteness and H1 hypotheses at each return, which the earlier `propagate` supplies only for the certificate (not for finiteness).
4. **Counters are abstract.** The actual counters count the moves of this execution; their agreement with the manuscript's history counts t_j at every return is the iteration of this theorem, not proved.
5. Out of scope by instruction: M6 decision-domain extraction, the twin theorem, the anchor algorithm, residual elimination on R, Addendum 4.
