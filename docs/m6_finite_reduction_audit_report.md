# Does ambiguity on the blank trajectory reduce to a finite, index-free reachability problem? (paper-only audit report)

Status: **CLOSED on paper: no step of the proposed route is obstructed, under two stated readings of the access contract (M1, M2, §1.3)** (written 2026-11-06 from 20:15:45 GMT; the end time is in §9). For every authentic odd-return input on R, a terminating procedure computes the exact set Λ ⊆ {0, 1} of crossing-parity labels at e over ALL odd blank returns that have the same complete permitted data (Theorem F, §5.2). It uses finitely many lawful observations and stored-field reads, and no supplied index, budget, presentation, equality test or reachability assumption. Consequently, on R, determination by the entire permitted data implies a terminating recovery rule with singleton output (§5.3). A finite carrier exists (the Chebyshev 3-neighbourhood of the visited set, §4.2) but is not needed: a smaller criterion compares along the candidate's own finite curves (§4.3). Labels: **KERNEL-CHECKED** — a declaration of the repository at `84c46a4`, cited by name and file:line; **PAPER DEDUCTION** (PD) — a complete paper proof from the Lean definitions and kernel-checked results; **UNPROVED BRIDGE** — named where it occurs. Nothing new is kernel-checked: no Lean source changed and no verifier ran; the proposed statements were elaborated as propositions only (§8). **Not claimed**: determination or non-determination at any input on R (the procedure was not run, by hand or by machine); the status of (M); any converse between (a), (b), (c) outside R; any practical-performance property; a computable implementation (blocked by representation, U1–U2, §7.3).

Provenance. Preflight 2026-11-06 19:32:44 GMT: HEAD `84c46a4821b7133ab39b0ee38896891c872678ee` on `lean/m6-reflection-changes-2026-11-05`; the unfiltered `git status --porcelain` showed exactly 17 lines, all `??` — the author's `backups/` and sixteen `docs/postrelease_*` entries, untouched and uncommitted; neither authorised file existed; the commission file had 80 lines and sha256 `51d0421055845882a9720b4245db28ec38a51020fcf037c7699d3563770f2c24`. **Two permission refusals, neither retried in another spelling.** (1) At about 19:33 GMT this agent's `git switch -c lean/m6-finite-reduction-audit-2026-11-06` was refused by its permission classifier ("Modify Shared Resources"). The orchestrating session re-ran the preflight and created the branch from the same commit at 19:34:33 GMT. (2) At about 19:36 GMT the first placement of the verbatim record — a compound command chaining `cp` with read-only checks — was refused ("Irreversible Local Destruction"). On the orchestrating session's instruction it was resubmitted as a single-purpose `cp` (after the clock read 19:39:10; completed by 19:39:22). Verbatim record: [m6_finite_reduction_audit_instruction_verbatim.md](m6_finite_reduction_audit_instruction_verbatim.md). It was written in scratch at 19:36:27 GMT, before any other work, and its provenance paragraph was amended in scratch to state the refusal and the placement (`tail -n 80 … | cmp -` empty; the tail's sha256 is the commission's). **Protected trees**: no command read, listed or wrote a file in `/Users/liamwelsh/Claude/vant-hunts` or `/Users/liamwelsh/Claude/Turmites`, changed into them, or ran git, Lake, Lean or Python there; no manuscript was opened (`AGENTS.md` points to them). **Anchoring**: the harness's inherited working directory is the protected `Turmites` path. Every Bash command this agent submitted began with `cd /Users/liamwelsh/Claude/turmite-lean && …` or with `cd` to its scratch directory; the count on the wire inputs is left to the orchestrating session's re-check. Python ran only as `python3 -I` after a `cd`. **No search or trajectory was executed. No walker, `W`, `run` or `lapIter` value was evaluated, no `#eval` ran, and no empirical witness was inspected. No practical-performance claim is made.**

## 1. Target and access contract (item 1)

**1.1 Input.** An authentic odd-return situation on R is a tuple (R, o, ov, e) with `R : StoredArcState` (`StoredArcs.lean:248`), `o : {c // ¬ R.Material c} → Rotor`, `ov : {u // ¬ R.erase.NDom u} → Bool` and `e : LatticeHalfEdge`, for which there EXISTS i with i % 2 = 1 such that `RealisesArcs R blank i` (`StoredArcs.lean:372`), `RotorOracleCorrect blank blank_blockAligned i R o` (`Lookups.lean:149`) and `VisOracleCorrect blank blank_blockAligned i R.erase ov` (`Lookups.lean:155`). Neither i nor the field `lapIter i blank` is an input.

**1.2 Target.** Λ(R, o, ov, e) := { v | ∃ j, j % 2 = 1 ∧ `RealisesArcs R blank j` ∧ `RotorOracleCorrect blank blank_blockAligned j R o` ∧ `VisOracleCorrect blank blank_blockAligned j R.erase ov` ∧ `historyParity blank blank_blockAligned j e` = v } (`historyParity`, `DecisionDomains.lean:269`). The indices j may differ from i.

*Dependent domains, explicitly.* Both oracle domains depend on R only. Every j in Λ realises the SAME value R (equivalently R = `observeArcs blank j`, `realisesArcs_iff_eq`, `SemanticState.lean:83`). So the actual oracles of T_j — `actualRotorOracle blank blank_blockAligned j R` (`SemanticState.lean:133`) and `actualVisOracle blank blank_blockAligned j R.erase` (`SemanticState.lean:152`) — are functions on literally the same subtypes as o and ov. "o equals the actual rotor oracle of T_j as a function" is exactly `RotorOracleCorrect … j R o` (pointwise on the subtype, then funext), and likewise for ov. No transport along an equality of records is needed.

Λ is a set of blank-REACHABLE labels. The certified alternatives of `classification_iff` (`ChangeClassification.lean:356`) and `reflection_classification_iff` (`ReflectionLabels.lean:254`) are not substituted for it. For an authentic input Λ ≠ ∅: j = i witnesses the input's own label (L0).

**1.3 Contract for the procedure.**
* **Consumed.** R, through **stored-field reads**: a read evaluates, at ONE argument, one record field (`R.c0 x`, `R.N ⟨x, h⟩`, …) or one record predicate (`R.F0 x`, `R.arcs0 a`, `R.Material x`, `R.erase.NDom x`, …). Reads are not `Query`s (`TracingQueries.lean:28` has only rotor and visitedness questions) and are not restricted by `Query.Lawful` (`TracingQueries.lean:34`), since the contract permits all ten fields ([m6_current_data_determination_report.md](m6_current_data_determination_report.md) §3.2, "the current-data report" below). o, only through lawful rotor questions (cells off the material); ov, only through lawful visitedness questions (cells off dom(N)); and e.
* **Not consumed.** i, σ_i, the input's counters, `W`, `returnTime` and `lapIter` of the input, and any presentation, fuel, cache or answer.

Two readings are needed. They are chosen, not proved:
* **(M1)** A read of a predicate is decided classically, exactly as the reviewed `rotorLookup` (`Lookups.lean:61`) decides `R.Material x` and `visitedLookup` (`Lookups.lean:126`) decides `S.NDom u`. The header of `StoredArcs.lean` calls these "mathematical state-only functions, not executable code". A single classical decision of an EQUALITY of two records, or of two oracle functions, is NOT a read: it is the forbidden equality test, and the procedure never makes one.
* **(M2)** A rule for the single class R may use the class's fixed start `blank` (`Returns.lean:44`) and the public rule `step` (`Walker.lean:54`) as constants of its definition, and simulate the public blank walk internally. It consumes nothing of the input's history. The current-data report's §3.2 lists σ₀ and `W` among what a rule may not consume; M2 reads that list as a ban on SUPPLIED information, which an R-specific rule that recomputes the public trajectory of the public start does not receive. If the author rejects M2, Theorem F remains a correct characterisation of Λ but is not an admissible (c)-type rule.

## 2. The visited set (item 2)

**2.1 Kernel-checked facts used.** `step` (`Walker.lean:54`) sets visited' c = visited c || decide (c = cell): the cell at which a step is taken — the cell LEFT — becomes visited. Symbols change only at that cell, and the move goes to `neighbour cell (exitSide w)` (`neighbour`, `Lattice.lean:19`). `W_visited_iff` (`History.lean:84`): (W σ₀ n).visited x = true ↔ ∃ k < n, (W σ₀ k).cell = x. So nothing is visited at time 0, and the current cell at time n is visited iff it was occupied earlier.

**2.2 PD1 (finiteness, path, origin) and PD2 (monotonicity, L3).** D_n := {x | (W σ₀ n).visited x} ⊆ {(W σ₀ k).cell | k < n}, so |D_n| ≤ n.
* *Path.* Consecutive cells (W σ₀ k).cell and (W σ₀ (k+1)).cell are 4-neighbours (the `cell` field of `step`), and (W σ₀ 0).cell = (0, 0) (`initial`, `Walker.lean:71`). For x ∈ D_n, pick k < n with (W σ₀ k).cell = x: the cells (W σ₀ m).cell, m ≤ k, form a 4-path from (0, 0) to x inside D_n (each is visited at n, since m ≤ k < n).
* *Closure form (L2).* Every set E ∋ (0, 0) that is closed under visited 4-neighbours contains D_n (induction on m).
* *Origin.* At a return T_i with i ≥ 1, T_i ≥ i ≥ 1 (`returnTime_ge`, `Returns.lean:103`), so (0, 0) ∈ D_{T_i}; the head is at (0, 0) (`atOrigin_W_returnTime`, `Returns.lean:225`).
* *PD2.* visited' ⊇ visited, by the `||` of `step` and induction.

**2.3 Exploration.** Breadth-first from (0, 0), with a FIFO queue; neighbours are enqueued in the fixed order north, east, south, west, each cell once. Each dequeued cell u is answered by `visitedLookup R.erase ov u` (`Lookups.lean:126`): a read of `R.erase.NDom u`, then the stored-field read `R.N ⟨u, h⟩` if u ∈ dom(N), and otherwise the lawful question `ov ⟨u, h⟩`. A cell answered true joins E and its four neighbours are enqueued; a cell answered false joins the frontier F. No bounding box, list, history-dependent fuel or presentation is supplied. The order is canonical, and the output E — the set of cells joined to (0, 0) through cells answered true — does not depend on it.

**2.4 PD3 (completeness, L2b).** Let S' be ANY authentic situation (any odd j) with the same R and the same answers on E ∪ F. By `visitedLookup_correct_arcs` (`Lookups.lean:265`), S''s answers are its actual visited flags D'. Then D' = E:
* E ⊆ D': the cells of E were answered true.
* D' ⊆ E: suppose x ∈ D' ∖ E. The PD1 path inside D' from (0, 0) ∈ E to x has a first cell y ∉ E, whose predecessor lies in E. So y was enqueued and answered, and — not being in E — answered false, i.e. y ∈ F. But y ∈ D', and S' agrees with the answers on F: contradiction.

Termination: E ⊆ D' is finite, and every enqueued cell is (0, 0) or a neighbour of a cell of E, so there are at most 1 + 4|D| answers. **A finite sample of negative answers is not enough on its own.** Without the path property (PD1), a visited cell far from E would be consistent with every answer on E ∪ F; it is connectivity that forces every additional visited cell to have its first exit from E inside F.

**2.5 Effectiveness.** The finiteness is mathematical (PD1). Under M1 the exploration is a function of (R, ov), but it must decide `R.erase.NDom u` at each explored cell, and the repository decides such predicates only classically (`ArcSet := StoredArc → Prop`, `StoredArcs.lean:134`; F0 and F1 are `Cell → Prop`). An algorithm needs a representation of the record by finite data with decidable membership, and a lemma that this representation presents R — **missing (U1, §7.3)**. Stored-field reads are counted separately from lawful questions (§5.1).

## 3. The finite projection (item 3)

**3.1 PD4 (L1, unvisited cells keep their start symbol).** (W σ₀ n).visited x = false → (W σ₀ n).symbols x = σ₀ x. By induction on n: if x is unvisited at n + 1, then (by the `||` of `step`) x is unvisited at n and x ≠ (W σ₀ n).cell, so `step` leaves its symbol unchanged. For σ₀ = `blank`, every unvisited cell carries 0. In particular every cell with a nonzero symbol is visited: every right-rotor cell (symbols 2 and 3; `rotorOf`, `Symbols.lean:34`) and every odd cell (symbols 1 and 3).

**3.2 The projection.** Fix a finite D ∋ (0, 0) (the recovered set). Let E(D) be the set of physical edges with at least one endpoint cell in D; |E(D)| ≤ 4|D|, and boundary edges to ∂D are included. Each edge has its two half-edge representatives p and `cross p` (`Lattice.lean:22`). For a walker state w put

  proj_D(w) := (w.symbols on D, w.cell, w.heading, w.visited on D, w.counters mod 2 on E(D)).

Counters are cross-consistent along the walk (`run_crossConsistent`, `Walker.lean:166`, starting from `zeroCounters`), so one bit per physical edge suffices. **`WalkerState` (`Walker.lean:42`) is not finite, and is not claimed finite**: its counters are natural numbers and its fields are functions on all cells.

**3.3 PD5 (L6, commutation).** If w.cell ∈ D, then proj_D(step w) is a function of proj_D(w):
* `exitSide` (`Walker.lean:50`) reads only w.symbols at w.cell (∈ D) and w.heading, so the new cell and heading are determined;
* the symbol increment is at w.cell ∈ D, and the visited update adds w.cell ∈ D;
* the counter update adds 1 at both representatives of the crossed edge; that edge has the endpoint w.cell ∈ D, so it lies in E(D), and (a + 1) mod 2 depends on a mod 2 only.

The visited set and the counters never influence the next cell, heading or symbols.

**3.4 PD6 (L6b, before departure).** Suppose (W σ₀ k).cell ∈ D for all k < n. Then at time n:
* every x ∉ D is unvisited (`W_visited_iff`) and carries σ₀ x (PD4);
* every edge with no endpoint in D has count 0 (`W_counters_eq_moves`, `History.lean:52`): each move at k < n crosses an edge incident to (W σ₀ k).cell ∈ D (`crossesAt`, `History.lean:30`).

So, for σ₀ = `blank`, proj_D(W blank n) determines the full symbol field, the visited set and every counter mod 2 at time n.

**3.5 PD7 (odd returns from the projection).** AtOrigin (W blank n) holds iff n = T_j for some j: one direction is `atOrigin_W_returnTime`, the other `returns_complete` (`Returns.lean:255`); return times strictly increase (`returnTime_lt`, `Returns.lean:96`) with no origin encounter between them (`no_return_between`, `Returns.lean:240`). At such an n, (W blank n).counters `axisEdge` % 2 = j % 2 (`history_origin_label`, `History.lean:149`, from `counters_axis_returnTime`, `History.lean:117`). The edge of `axisEdge` = ⟨(0, 0), south⟩ (`Certificate.lean:30`) lies in E(D), because (0, 0) ∈ D. So the odd returns are exactly the times whose projection shows the head at (0, 0), heading north, with axis bit 1. The index parity is read off the projection, and the index itself is never needed. (A bit toggled at every origin encounter, as in the brief's reading, agrees with the axis bit at return times and is redundant.)

**3.6 PD8 (departure; the pending arrival).** If the head is at a cell outside D at time t, that cell is visited at t + 1 (`step`), so by PD2 no time t' > t has its visited set inside D. Time t itself is not a return, since the head is not at (0, 0) ∈ D. So stopping at the first such t — the pending arrival at a cell unvisited at t — loses no return whose visited set is D. Conversely, for any return T_j whose visited set is D, every k ≤ T_j has (W blank k).cell ∈ D: for k < T_j the cell is visited at T_j (`W_visited_iff`), and for k = T_j it is the origin.

**3.7 State count.** The number of distinct projected states with head in D is at most

  S(m) := m · 4 · 4^m · 2^m · 2^{4m} = m · 2^{7m+2}, where m = |D|

(head cell, heading, symbols, visited subset, edge bits). This bounds the number of distinct observable states in the prefix, NOT the actual time or index. S(m) bounds T_i itself only when the walk leaves D: then T_i is before the exit, and the projected states before the exit are pairwise distinct (a repetition would make the projected walk periodic inside D, so it would never leave — the transport of §3.8), so the exit comes by time S(m). When the projected walk becomes periodic inside D, returns with visited set D recur at unbounded times, and the procedure learns only a representative and the index parity.

**3.8 PD9 (L8, bounded representative).** For every j with |D_{T_j}| = m there is j' with T_{j'} ≤ S(m), j' ≡ j (mod 2), and with equal symbol fields, equal visited sets and equal labels `historyParity` at every half-edge.

*Proof.* If T_j ≤ S(m), take j' = j. Otherwise:
1. By PD8 the states P_t := proj_D(W blank t), t ≤ S(m), all have head in D. By pigeonhole over the S(m) + 1 times (the bounded form of `finite_sequence_repeats`, `FiniteCycles.lean:6`), P_{t₁} = P_{t₂} for some t₁ < t₂ ≤ S(m).
2. Put ℓ := t₂ − t₁. By PD5 and induction on k, P_{t₁+k} = P_{t₁ + (k mod ℓ)} for every k with t₁ + k ≤ T_j; each step applied is at a state with head in D.
3. With k := T_j − t₁, the time n := t₁ + (k mod ℓ) < t₂ satisfies P_n = P_{T_j}.
4. By PD7, n is a return T_{j'} with j' ≡ j; n ≥ 1 because the visited part of P_n is D ≠ ∅.
5. The visited sets agree: P_n's visited part is D, and visited_n ⊆ D since n < T_j (PD2). The symbol fields agree: on D by P, and off D both are 0 (PD6). The labels agree: on E(D) by P, and off E(D) both are 0 (PD6). ∎

**Rotors alone would not do.** Symbols 0 and 1 share the rotor L but differ after one increment (1 has rotor L, 2 has rotor R), so equal rotor fields need not have equal futures. Bit 0 also enters the record (F0, π) and the labels (through the cell equation); the visited part decides which states are candidates; and the axis bit decides which returns are odd.

## 4. Finite comparison (item 4)

**4.1 Candidates, and the two oracles.** A candidate is a time t of the prefix — so the head has stayed in D up to t — whose projection P_t shows the head at the origin heading north, axis bit 1 and visited part D. Its visited set is then exactly D (PD6). By PD7 it is T_j for an odd j, and by PD6 its complete data are functions of P_t:
* the field σ := (W blank t).symbols (= `lapIter j blank`, `W_returnTime_symbols`, `Returns.lean:199`);
* the record `stageRecord σ D` (`StageRecord.lean:35`) = `observeArcs blank j` (`observeArcs_eq_stageRecord`, `StageRecord.lean:78`, with `W_returnTime_visited`, `Returns.lean:203`);
* the actual rotor oracle c ↦ `rotorOf (σ c)`, and the visitedness oracle u ↦ [u ∈ D].

*(A) The rotor oracle (PD10).* For an authentic input and a candidate with visited set D, o is the candidate's actual rotor oracle iff o ⟨x, h⟩ = `rotorOf (σ x)` at the finitely many x ∈ D off the material. Off D both sides are `rotorOf 0` = left: for the input because `RotorOracleCorrect` makes o report the actual T_i rotor and an unvisited cell carries 0 (PD4); for the candidate by PD6. Material cells are outside the oracle's domain; their rotors are part of the record (`recoverRotor_eq`, `StoredArcs.lean:489`) and are compared under (B).

*(C) The visitedness oracle.* No further question is needed. For an authentic input, ov u is the actual flag (`VisOracleCorrect`), and by PD3 the input's visited set is exactly D; the candidate's is D by selection. So the two functions agree on the whole domain {u // ¬ R.erase.NDom u}, without any question outside the explored set.

*(B) The record* — all ten fields, both timestamps, the companion arcs, and the dependent N and π. Two finite criteria are given below, each equivalent to full equality on authentic records.

**4.2 Criterion C1: a finite carrier from D and the all-left geometry.**

*PD11 (L4, all-left locality).* For every σ, every component K of `tiling σ` and all q, r ∈ K: q.cell is within Chebyshev distance 1 of a right-rotor cell of K, or of r.cell.

Two ingredients, both finite checks on the definitions (not trajectory evaluations). Write Q_aL for the frozen step of `allLeft` (`allLeft_Q`, `FiniteSupport.lean:62`).
* (★) For a half-edge h = ⟨c, s⟩, let v(h) be the corner of c about which the `allLeft` arc through s turns. In `allLeft`, even cells carry `neSw` and odd cells `nwSe` (`allLeft_apply`, `FiniteSupport.lean:43`; `Tile.ofRotor`, `TruchetTiles.lean:40`; `Tile.mate`, `TruchetTiles.lean:15`). Let B(h) be the four cells having v(h) as a corner. Checking the eight cases (colour × side) of `allLeft_Q`: Q_aL^k h for k = 0, 1, 2, 3 lie at the four distinct cells of B(h), and the `allLeft` tile of each carries the arc about v(h).
* (★★) The eight half-edges of B(h) on sides meeting v(h) are closed under `cross` (the cell across such a side also has the corner v(h)). When all four cells are left-rotor in σ, they are also closed under `(tiling σ).internal` (`TilingConnectivity.lean:5`).

*Proof.* If q.cell is right-rotor, take q itself. Otherwise apply Q_σ := `(tiling σ).curveGraph.Q` (`OrbitCorrespondence.lean:7`) to q at most three times. At a left-rotor cell `tiling σ` agrees with `allLeft` (`tiling_apply`, `Symbols.lean:39`), so while the cells are left-rotor the steps are `allLeft` steps and stay in B(q), by (★).
* If some Q_σ^k q with k ≤ 3 sits at a right-rotor cell, take the least such k. All earlier cells are left-rotor, so Q_σ^k q = Q_aL^k q, whose cell lies in B(q); it lies on K (`AlternatingGraph.connected_power`, `OrbitCorrespondence.lean:141`): distance ≤ 1.
* Otherwise the four cells of B(q) are left-rotor. By (★★) and induction on `Connected` (`AlternatingGraph.lean:51`), K lies among the eight half-edges of B(q); so r.cell ∈ B(q): distance ≤ 1. ∎

In particular a component meeting no right-rotor cell is a 4-loop about one vertex. What the repository has: `allLeft_power_four` (`FiniteSupport.lean:66`) gives the period only, not the vertex locality (★); `component_finite_of_finiteRotorSupport` (`FiniteSupport.lean:202`) gives finiteness of every component but no spatial bound.

*PD12 (L5, the carrier).* Let D be the visited set of the blank walk at its return T_i, D⁺ := D ∪ {(0, 0)} (= D for i ≥ 1), and N_k the Chebyshev k-neighbourhood. Every field of `observeArcs blank i` is default outside N₃(D⁺): no stored arc at a cell outside N₂(D⁺); c0 = c1 = 0 and F0, F1 false there; and dom(N), hence Π, inside N₃(D⁺).

*Proof.* Write σ := `lapIter i blank` and σ¹ := `lapSymbols σ` (= `lapIter (i+1) blank`, by `lapIter_succ'`, `Returns.lean:112`).
1. The nonzero cells of σ lie in D (PD4 at T_i).
2. cells(Γ_i) ⊆ N₁(D⁺): apply PD11 with r = `axisEdge`, whose cell is (0, 0); the right-rotor cells of Γ_i lie in D by step 1.
3. Companion cells ⊆ N₁(D). A companion passes through a site x with `visitCount σ x = 1` and `Exchanged σ x` (`AttachedAt`, `Companions.lean:30`; `OnCompanion`, `Companions.lean:34`). Hence parity (σ x) = 1 (`exchanged_single_iff`, `Lap.lean:167`), so σ x ≠ 0 and x ∈ D by step 1; apply PD11 with r the companion's half-edge at x.
4. The nonzero cells of σ¹ lie in D ∪ cells(Γ_i) ⊆ N₁(D⁺): off cells(Γ_i) the visit count is 0 (`gammaCell_iff`, `Companions.lean:43`), so σ¹ x = σ x (`untouched_symbol`, `Transport.lean:29`).
5. cells(Γ_{i+1}) ⊆ N₂(D⁺), and fossil cells ⊆ N₂(D⁺): as steps 2 and 3, at σ¹, using step 4.
6. The fields.
   * `arcsOf T P a` (`StoredArcs.lean:138`) requires a half-edge of P at a.cell. So the four arc fields vanish off cells(Γ_i), cells(A_i), cells(Γ_{i+1}) and cells(Φ_i) (`material_iff`, `StoredArcs.lean:422`), all inside N₂(D⁺).
   * c0 = `visitCount σ` and F0 = `Exchanged σ` vanish off cells(Γ_i) (`gammaCell_iff`; `not_exchanged_of_zero`, `Lap.lean:176`); c1 and F1 vanish off cells(Γ_{i+1}).
   * K2 = `ObsK2` (`Observable.lean:57`) ⊆ cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ fossil cells ⊆ N₂(D⁺), the erasures given by `arcHalfEdges_arcsOf` (`StoredArcs.lean:158`). dom(N) = `ObsN` (`Observable.lean:60`) adds the 4-neighbours, so it lies in N₃(D⁺). Π = `ObsPi` (`Observable.lean:54`) lies in the fossil cells. ∎

So, for i ≥ 1, C := N₃(D) is a finite carrier computed from D alone. It is common to the input and to every candidate, since both are blank returns with visited set D.

*PD13 (L7, the criterion).* Let R, R' be records that are both default outside C. Then R = R' iff
* arc membership agrees, in all four arc fields, for the 4|C| stored arcs with cell in C;
* c0, F0, c1 and F1 agree at the cells of C;
* N agrees, and π agrees, at every cell of C that lies in both domains, each membership proof taken in its own record.

*Proof.* Off C both sides are default, so the arc predicates and the four other fields agree everywhere (funext, propext). The domains of N and π then coincide and lie in C, and `StoredArcState.mk_congr` (`StageRecord.lean:51`) — the reviewed congruence, which substitutes the arc fields before comparing N and π on their dependent domains — gives R = R'. The converse is substitution. ∎ The new lemmas are PD11 and PD12 (both substantive) and PD13 (routine).

**4.3 Criterion C2: no spatial bound needed (recommended).**

*PD14 (L7′, congruence of stage records).* If `tiling σ' = tiling σ`, `Exchanged σ' = Exchanged σ`, `Exchanged (lapSymbols σ') = Exchanged (lapSymbols σ)`, and parity σ' = parity σ on the Π domain of `stageRecord σ V`, then `stageRecord σ' V = stageRecord σ V`. It is assembled field by field from the reviewed extraction lemmas `onGamma_eq_of_tiling` (`ChangeClassification.lean:78`), `visitCount_eq_of_tiling` (`ChangeClassification.lean:82`), `onCompanion_eq_of` (`ChangeClassification.lean:102`), `tiling_lap_eq_of` (`ChangeClassification.lean:114`) and `StoredArcState.mk_congr`, by the same pattern as `stageRecord_toggleOn` (`ComponentToggle.lean:316`).

*PD15 (L7″, the factorised criterion).* Let the input be authentic (`RealisesArcs R blank i`, `RotorOracleCorrect … i R o`), and let j have the same visited set. Then (`RealisesArcs R blank j` ∧ `RotorOracleCorrect … j R o`) holds iff:
1. `R.rotorLookup o x = rotorOf (lapIter j blank x)` for every x ∈ D;
2. `R.F0 x ↔ Exchanged (lapIter j blank) x` at the cells with `visitCount (lapIter j blank) x = 1`;
3. the same for F1 at stage j + 1;
4. `R.π ⟨x, h⟩ = parity (lapIter j blank x)` at the cells x of the Π domain of `observeArcs blank j`.

*Proof of ⇐.*
* Rotors. Check 1 with `rotorLookup_correct` (`Lookups.lean:225`) at i, and PD4 at T_i and T_j off D, gives equal FULL rotor fields, hence equal tilings (`tiling_eq_of_rotor`, `ChangeClassification.lean:74`) and equal visit counts.
* First exchange sets. R.F0 = `Exchanged (lapIter i blank)` (`RealisesArcs`), and `exchanged_iff` (`Lap.lean:153`) settles the cells passed 0 or 2 times, so check 2 gives equal exchange sets.
* Second exchange sets. The tilings at stages i + 1 and j + 1 are then equal (`tiling_lap_eq_of`), and check 3 gives equal second exchange sets.
* π. The arc fields, hence the Π domains, now coincide (`RealisesArcs.piDom_iff`, `SemanticState.lean:107`), and check 4 with R.π = parity (lapIter i blank) gives equal parities there.
* Conclusion. PD14 and `observeArcs_eq_stageRecord` give `observeArcs blank j = observeArcs blank i = R`, i.e. `RealisesArcs R blank j` (`realisesArcs_iff_eq`). The rotor oracle is correct at j because the rotor fields are equal.

*Proof of ⇒.* The `RealisesArcs` fields at j, and `rotorLookup_correct` at j. ∎

Every check is at finitely many cells, determined by D and by the candidate itself: D; the cells of Γ_j and of Γ_{j+1} (finite: `originCells_finite`, `LapPreservation.lean:55`, with `finiteOrigin_iter`, `LapPreservation.lean:88`); and Π_j (finitely many finite companions, `component_finite_at_return`, `CurvePeriod.lean:53`). C2 needs only PD4 and the routine PD14. C1 additionally answers the commission's carrier question.

**4.4 Restrictions.** No presentation: the arguments of every read are generated from D and the candidate. No supplied fuel (§5.1). No equality test: only pointwise reads (M1). No exhaustive arc presentation.

## 5. The consequence (item 5)

**5.1 The procedure P(R, o, ov, e).**
1. Explore (§2.3), giving E. If (0, 0) ∉ E, output ∅ (no authentic input does this). Put D := E and m := |D|.
2. For each x ∈ D evaluate `R.rotorLookup o x` (`Lookups.lean:61`): a read of `R.Material x`, then either the stored rotor or one lawful rotor question.
3. Compute P_t = proj_D(W blank t), t = 0, 1, …, from the constants `blank` and `step` (M2). Stop at the first exit from D — the first t at which the head is outside D, after which no compatible return occurs (PD8) — or at t = S(m), whichever comes first. Before the stop the head has stayed in D, so the visited set at each prefix time lies inside D (PD6), and the visited part of P_t is the whole visited set. (The computation may also stop at the first repeated P_t, after which every state repeats one already seen — the transport of PD9; by pigeonhole a repetition or an exit occurs by t = S(m).)
4. At each candidate t (§4.1), test C2 (or C1). If the test passes, record the label bit: the counter bit of e's edge if that edge is in E(D), and 0 otherwise.
5. Output the set of recorded bits.

**Observations — all explicit and finite:**
* at most 1 + 4m visitedness lookups (reads of `NDom` and N, or lawful visitedness questions);
* m rotor lookups (reads of `Material` and the stored rotor, or lawful rotor questions);
* per candidate, the C2 reads of F0, F1, the Π domain and π at the cells listed in PD15 (for C1: the reads on N₃(D));
* nothing else of R, o or ov.

**5.2 Theorem F (PAPER DEDUCTION from PD1–PD15).** For every authentic odd-return input on R, P terminates and outputs exactly Λ(R, o, ov, e).
* **Termination.** The exploration stops (PD3); the prefix t ≤ S(m) is computed from D; each comparison is finite (PD15).
* **Soundness.** A recorded bit comes from a candidate t = T_j with j odd (PD7) whose data equal the input's (PD10, (C), and PD15 — or PD13 with PD12). This is an actual odd blank return with a known index: the number of origin encounters in (0, t]. The bit is `historyParity blank blank_blockAligned j e` (`DecisionDomains.lean:269`; PD6 off E(D)).
* **Completeness.** Take any compatible odd j, possibly with T_j beyond the prefix. It has visited set D, because its data include ov and N. By PD9 it has a representative j' with T_{j'} ≤ S(m) and the same symbol field, visited set, index parity and labels; the head stays in D up to T_{j'} (PD8 applied to j'), so T_{j'} lies in the prefix, before any exit. Its data are the same (`observeArcs_eq_stageRecord`; the actual oracles are functions of the symbols and the visited set), so j' is a candidate that passes the test and contributes the same bit. After an exit no compatible return can occur (PD8).
* **Nonemptiness.** The input's own return i is compatible with itself (L0), so its label is in the output.
* **Finite observations.** As listed in §5.1.

The reduction is index-free. (L9): Λ equals its restriction to the returns with T_j < S(|L|) + 1, for any list L enumerating the cells on which the lookup answers true — a statement with no authenticity hypothesis at all.

**5.3 On R, (a) implies (c).** Suppose (a) holds on R: Λ is a singleton at every authentic input. Define f(R, o, ov, e, n) := some v if P completes within n elementary steps with output {v}, and none otherwise. Then f is a terminating recovery rule in the sense of (c) of the current-data report (§4.2 there):
* it is defined from permitted inputs (M2);
* it reads o and ov only through lawful questions recorded in its finite transcript, with footprint determinism (a second oracle pair agreeing on that transcript runs identically);
* it is stable in n;
* it is correct from N_S := the step count of P, which is computed from the permitted data, not supplied.

Hence, under M1 and M2, (a)_R ⇒ (c)_R. With the current-data report's (c) ⇒ (b) ⇒ (a) (§4.3 there), (a)_R ⇔ (b)_R ⇔ (c)_R under the same readings.

**Hypotheses beyond that report's achievements:**
* PD1–PD15 (complete here on paper; none kernel-checked);
* the readings M1 and M2 (§1.3);
* for an effective (computable) rule, in addition, U1 and U2 (§7.3).

No converse is claimed for any other class (𝒮_cert, or all block-aligned or all reflection-invariant starts).

*Remark.* The current-data report's vacuity warning (its §4.3: (a)_R may hold trivially if i ↦ data is injective) is defused on R. Even a vacuous (a)_R yields, through P, a genuine uniform rule that never consults i.

**5.4 Two labels, one label.**

*Two labels.* An output {0, 1} exhibits two actual odd blank returns j₁, j₂ with identical permitted data and opposite labels at e. That is R-specific non-determination at e: since their inputs are identical, no rule of any kind is correct at both.
* By `blank_returns_classification` (`ReflectionReturns.lean:162`), δ := the sum of their label functions is an admissible, reflection-invariant change that vanishes on every component meeting the mirror line, with `lapIter j₂ blank = changedField (lapIter j₁ blank) δ` and δ(e) = 1. Its hypotheses — equal visited sets, full rotor fields and stage records — follow from equal data by `visitedLookup_correct_arcs`, `rotorLookup_correct` and `observeArcs_eq_stageRecord`. So e's component avoids the line.
* If e is the entry of a request emitted at the input (a recorded input of `traceDX`), the same request is emitted at both returns, because the operational inputs coincide, and its correct answer differs. That is genuine ambiguity of that request on R: the negative side of (M) (current-data report §8) in its general several-pair form (correction C1 there). The symmetric twin is the special case δ = `pairChange`.
* This report does not settle (M): no input was examined.

*One label.* A singleton at one input proves determination at THAT input only. It does so genuinely, since Λ ranges over all blank-reachable alternatives rather than over certified twins. Universal determination on R would need a singleton at every one of the infinitely many odd returns, which no finite set of runs supplies.

## 6. Adversarial check

* **Disconnected or incompletely explored visited sets.** Impossible for authentic inputs: every visited cell is joined to (0, 0) by the walk's own path (PD1). Completeness is the path argument of PD3, not the size of the negative sample. Inconsistent answers — an inauthentic input, e.g. ov reporting infinitely many or disconnected visited cells — may leave the exploration non-terminating or incomplete. Correctness and termination are claimed only for authentic inputs, and the fuelled form of §5.3 returns none there.
* **The pending arrival.** The first time the head stands on a cell outside D, still unvisited at that time, is not a return, and every later visited set exceeds D (PD8). It is the stop, not a stored state, and the stop is mandatory, not an optimisation: after an exit the projection's visited part can still be all of D while the true visited set is larger, so a later origin encounter would masquerade as a candidate (the criterion C2 presupposes equal visited sets). Before the input's own return the head never leaves D (§3.6).
* **Unbounded counters.** `WalkerState` is not finite; only the counters mod 2 on E(D) are kept. Every compared quantity uses only these bits: the labels are counters mod 2 (`historyParity`); the data contain no counter; the next step reads no counter (PD5); the index parity is the axis bit (PD7); and edges outside E(D) carry 0 before departure (PD6).
* **Repeated projected states.** Equality is required of the symbols on D (all of Fin 4), the cell, the heading, the visited part and the counter bits on E(D), the axis bit among them. Rotors alone are insufficient (§3.8).
* **Odd-return recognition.** Head at the origin heading north, plus the axis bit. `returns_complete` and `no_return_between` exclude any origin encounter that is not a return time, and `history_origin_label` ties the bit to the index parity.
* **Dependent oracle domains.** The domains are R's. Candidates are compared only once their record has been shown equal to R, so their actual oracles live on the same subtypes (§1.2). The domain tests `R.Material x` and `R.erase.NDom u` are stored-field reads (M1).
* **Full-record equality.** Never decided as one equality (M1). C1 rests on the carrier PD12: without it, agreement on any finite set would not exclude a difference elsewhere — the gap the commission names. C2 rests on PD14–PD15 and needs no carrier.
* **Hidden inputs.** No index, presentation, fuel, cache, answer, equality oracle or reachability assumption is an input. Authenticity is a hypothesis of the correctness theorem only.

## 7. Kernel-checked results, paper deductions, unproved bridges

**7.1 Kernel-checked results cited (the load-bearing ones; all are listed in Appendix A, their uses in Appendix B).**

| declaration | file:line | what it gives here |
|---|---|---|
| `W_visited_iff` | `History.lean:84` | visited at n = occupied at some k < n |
| `W_counters_eq_moves` | `History.lean:52` | counters = the number of moves crossing the edge |
| `run_crossConsistent` | `Walker.lean:166` | both half-edge representatives carry the same count |
| `W_returnTime_symbols` | `Returns.lean:199` | the field at T_i is `lapIter i` |
| `W_returnTime_visited` | `Returns.lean:203` | the visited set at T_i is `visitedIter i` |
| `atOrigin_W_returnTime` | `Returns.lean:225` | every T_i is an origin encounter |
| `returns_complete` | `Returns.lean:255` | every origin encounter is some T_i |
| `no_return_between` | `Returns.lean:240` | no origin encounter strictly between returns |
| `history_origin_label` | `History.lean:149` | the axis bit at T_i is i mod 2 |
| `visitedLookup_correct_arcs` | `Lookups.lean:265` | stored N plus ov = the actual visited flag |
| `rotorLookup_correct` | `Lookups.lean:225` | stored rotor plus o = the actual rotor |
| `observeArcs_eq_stageRecord` | `StageRecord.lean:78` | the record of T_i is the stage record of (field, visited set) |
| `realisesArcs_iff_eq` | `SemanticState.lean:83` | realising R at j means R = `observeArcs blank j` |
| `StoredArcState.mk_congr` | `StageRecord.lean:51` | record equality with the dependent N, π |
| `tiling_lap_eq_of` | `ChangeClassification.lean:114` | equal tilings and exchange sets give equal next tilings (with the other extraction lemmas of Appendix A) |
| `allLeft_Q` | `FiniteSupport.lean:62` | the frozen step of `allLeft` |
| `exchanged_iff` | `Lap.lean:153` | exchange = single pass with odd symbol, or double pass |
| `exchanged_single_iff` | `Lap.lean:167` | a single-pass site is exchanged iff its symbol is odd |
| `gammaCell_iff` | `Companions.lean:43` | a cell is on Γ iff its visit count is positive |
| `untouched_symbol` | `Transport.lean:29` | a cell off Γ keeps its symbol through the lap |
| `originCells_finite` | `LapPreservation.lean:55` | finitely many cells on Γ |
| `component_finite_at_return` | `CurvePeriod.lean:53` | every component is finite at a return |
| `blank_returns_classification` | `ReflectionReturns.lean:162` | two blank returns with equal data differ by an admissible, reflection-invariant δ |

**7.2 New paper deductions (complete arguments in §§2–5).**

| deduction | Lean statement (App. C) | § |
|---|---|---|
| PD1 visited-set facts: finiteness, path, origin | L2 | 2.2 |
| PD2 monotonicity | L3 | 2.2 |
| PD3 completeness of the exploration | L2b | 2.4 |
| PD4 unvisited cells keep their start symbol | L1 | 3.1 |
| PD5 the projection commutes with `step` | L6 | 3.3 |
| PD6 defaults before departure | L6b | 3.4 |
| PD7 odd-return recognition | — | 3.5 |
| PD8 departure | — | 3.6 |
| PD9 bounded representative | L8 | 3.8 |
| PD10 rotor-oracle comparison | — | 4.1 |
| PD11 all-left locality | L4 | 4.2 |
| PD12 the carrier | L5 | 4.2 |
| PD13 the carrier criterion | L7 | 4.2 |
| PD14 record congruence | L7′ | 4.3 |
| PD15 the factorised criterion | L7″ | 4.3 |
| Theorem F, and the reduction | L9 | 5.2 |
| (a)_R ⇒ (c)_R | — | 5.3 |
| the two-label and one-label readings | — | 5.4 |

**7.3 Unproved bridges and open items.** No paper claim rests on an unproved mathematical step. Open:
* **(U1)** A presented-record representation: finite data with decidable membership, and a lemma that it presents R. Without it, stored-field reads are classical (M1) and no computable procedure exists.
* **(U2)** A decision of `OnGamma` (`Lap.lean:27`) and `OnCompanion` (`Companions.lean:34`) for a known, finitely supported field, needed to evaluate a candidate's record effectively. Classically it is simply a value.
* **(U3)** The author's acceptance of M2.
* **(U4)** The formalisation of L0–L9 (Appendix C).

None of these is a counterexample to the route.

## 8. Verification of citations and preservation

1. **Probe.** `lake env lean` was run on the scratch file `probe.lean`, which contains only `import TurmiteLean.Parity.All`, comment lines, and `#check` commands each prefixed by `open TurmiteLean TurmiteLean.Parity in`. A whole-word scan of the probe for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `theorem`, `lemma`, `example` and `def` finds nothing. Part 1 checks the 130 declarations cited with a file:line in this report: each `#check @name` resolved. Part 2 elaborates the target Λ (a predicate `… → Parity → Prop`) and the 14 proposed statements L0–L9 of Appendix C, each with type `Prop`; no proof was written.
   * Runs: run 1 (20:09:32–20:09:36 GMT) failed on Part 1 only — tuples of theorems are ill-typed — after which Part 1 was rewritten with one name per `#check`; run 2 (20:10:30–20:10:34) exited 0; run 3 (20:24:05–20:24:09) used the final name list (the 130 declarations cited with a file:line) and L2b without the redundant hypothesis 1 ≤ i, which was dropped after run 2. It exited 0 and printed 378 lines with no error or warning: one type for each of the 130 names, the type of Λ, and the 14 statements, each ending `: Prop`.
   * This was the only use of the toolchain.
2. **Citations.** Checked by the scratch script `citation_check.py`, which reads repository files only. Final run (run 7, 20:29:22 GMT; every later run, after the numbers and the final wording were written in, reproduced its output byte for byte — the last at the end of writing): 2 relative links, both resolving; 768 backticked tokens outside the fenced code (387 distinct), every identifier in them classified (0 unclassified) — as a declared Lean name (a grep of the declaration lines of `TurmiteLean/`), a structure field, a bound variable, a keyword, a statement label, a path, a command or a hash; 239 file:line citations (Appendix A rows paired by position), each on the declaration line of an identifier of the token cited just before it — 0 problems; the 130 declarations so cited are exactly the probe's Part 1 list; the two quoted lines of the evidence file match. Earlier runs, reported honestly: run 1 found the two citations of `material_iff` pointing at line 421 (the declaration is at line 422; corrected) and 14 unclassified identifiers (attribution words, a branch name, `#check`, a bound δ, and a Mathlib class name in backticks, now plain text — the allow-lists were extended); run 2 found 30 probe names not cited in the report, which were removed before probe run 3; runs 3–6, after those fixes and later text edits, reported 0 problems.
3. **Preservation.** `shasum -a 256 -c` against the orchestrator's two lists (read-only):
   * at 19:40:18 GMT: 307 OK and 0 failures for the 307 tracked files of the 46 evidence archives; 4,442 OK and 0 failures for all 4,442 tracked files;
   * the re-run before the commit is reported in the hand-back.

   The baseline counts were read, not regenerated, from `docs/m6_reflection_changes_evidence/verify_parity_output.txt`: line 143 "Prepared signatures for 4727 named parity-certificate declarations."; line 145 "Kernel dependency audit passed for 8549 parity-certificate declarations.".
4. **Not run.** `scripts/verify_parity.sh` and `scripts/verify.sh` were not run, no evidence directory was created, and no Lean source, script, generated statement, archive or frozen document changed. The only repository writes are the two authorised documents.

## 9. Clock

All times are GMT on 2026-11-06, read from `date -u` (the scratch `clock.txt`).

| event | time |
|---|---|
| commission received (the orchestrating session's clock) | ≈ 19:17 |
| scratch directory created; brief and commission read; commission hash confirmed | ≈ 19:32 |
| preflight (HEAD, branch, porcelain, both files absent) | 19:32:44 |
| this agent's `git switch -c` refused by its permission classifier | ≈ 19:33 |
| state re-confirmed; stopped and reported | 19:33:39 |
| the orchestrating session re-ran the preflight and created the branch | 19:34:33 |
| resumed: branch, HEAD and porcelain confirmed | 19:35:40 |
| verbatim record written in scratch | 19:36:27 |
| compound placement command refused by the permission classifier; stopped and reported | ≈ 19:36–19:37 |
| state re-confirmed (record absent from the repository) | 19:37:15 |
| record header amended; single-purpose `cp` submitted after the clock read | 19:39:10 |
| record placed and verified (`cmp` empty, tail sha256, 18 porcelain lines) | 19:39:22 |
| preservation baseline (307 OK, 4,442 OK) | 19:40:18 |
| sources and reports read | from 19:40:46 |
| probe runs 1 and 2 | 20:09:32 – 20:10:34 |
| report drafting began | 20:15:45 |
| citation check runs 1–3 (file times of their outputs) | 20:22:24 – 20:23:45 |
| probe run 3 (final) | 20:24:05 – 20:24:09 |
| citation check runs 4–6 (file times of their outputs) | 20:26:41 – 20:28:40 |
| final citation check (run 7, 20:29:22; later runs identical) and end of writing | 20:30:36 |

## 10. Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable 5.1 session. The commit carries the trailers `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>` and `Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>`.

## Appendix A. Definitions and cited declarations

Every Lean object used or cited, with its file and line, grep-verified and resolved by the probe (§8). Files are under `TurmiteLean/Parity/` unless marked (root), which means under `TurmiteLean/`.

| object | file:line | role here |
|---|---|---|
| `WalkerState`; `exitSide`; `step`; `run`; `initial` | `Walker.lean:42`; `Walker.lean:50`; `Walker.lean:54`; `Walker.lean:63`; `Walker.lean:71` | the genuine walker: the step reads the symbol at the cell and the heading, increments that symbol, marks the cell LEFT as visited, and counts both representatives of the crossed edge |
| `AtOrigin`; `atOrigin_iff`; `CrossConsistent`; `run_crossConsistent` | `Walker.lean:81`; `Walker.lean:83`; `Walker.lean:142`; `Walker.lean:166` | the return condition; counters agree on both representatives |
| `BlockAligned`; `blank`; `blank_blockAligned`; `emptyVisited`; `zeroCounters`; `W` | `Returns.lean:34`; `Returns.lean:44`; `Returns.lean:46`; `Returns.lean:51`; `Returns.lean:52`; `Returns.lean:55` | the actual execution from the blank start |
| `returnTime`; `returnTime_lt`; `returnTime_ge`; `lapIter_succ'` | `Returns.lean:87`; `Returns.lean:96`; `Returns.lean:103`; `Returns.lean:112` | the return times T_i |
| `W_returnTime_symbols`; `W_returnTime_visited`; `atOrigin_W_returnTime`; `no_return_between`; `returns_complete` | `Returns.lean:199`; `Returns.lean:203`; `Returns.lean:225`; `Returns.lean:240`; `Returns.lean:255` | the state at T_i, and origin encounters ↔ lap indices |
| `crossesAt`; `W_counters_eq_moves`; `visited_iff_stepped`; `W_visited_iff` | `History.lean:30`; `History.lean:52`; `History.lean:62`; `History.lean:84` | counters are move counts; visited = occupied earlier |
| `counters_axis_returnTime`; `history_origin_label` | `History.lean:117`; `History.lean:149` | the axis count is i, so the axis bit is i mod 2 |
| `Untouched`; `untouched_symbol`; `lapIter`; `visitedIter` | `Transport.lean:22`; `Transport.lean:29`; `Transport.lean:57`; `Transport.lean:61` | stage fields |
| `historyParity` | `DecisionDomains.lean:269` | the label: the actual counter mod 2 at T_i |
| `axisEdge` | `Certificate.lean:30` | ⟨(0, 0), south⟩ |
| `SymbolField`; `Parity`; `parity`; `rotorOf`; `tiling`; `tiling_apply` | `Symbols.lean:26`; `Symbols.lean:28`; `Symbols.lean:31`; `Symbols.lean:34`; `Symbols.lean:37`; `Symbols.lean:39` | symbols 0, 1 left-rotor, 2, 3 right-rotor; the tiling reads rotors only |
| `OnGamma`; `visitCount`; `lapSymbols`; `Exchanged` | `Lap.lean:27`; `Lap.lean:70`; `Lap.lean:84`; `Lap.lean:92` | the lap |
| `exchanged_iff`; `exchanged_single_iff`; `not_exchanged_of_zero` | `Lap.lean:153`; `Lap.lean:167`; `Lap.lean:176` | exchange = (single pass and odd) or double pass |
| `AttachedAt`; `OnCompanion`; `gammaCell_iff` | `Companions.lean:30`; `Companions.lean:34`; `Companions.lean:43` | companion sites and cells |
| `FiniteRotorSupport`; `allLeft`; `allLeft_apply`; `allLeft_Q`; `allLeft_power_four` | `FiniteSupport.lean:36`; `FiniteSupport.lean:41`; `FiniteSupport.lean:43`; `FiniteSupport.lean:62`; `FiniteSupport.lean:66` | the all-L configuration and its frozen step (period 4) |
| `switch_allLeft_eq_tiling`; `component_finite_of_finiteRotorSupport` | `FiniteSupport.lean:167`; `FiniteSupport.lean:202` | the tiling is `allLeft` switched at the right-rotor cells; components are finite (no spatial bound) |
| `originCells_finite`; `finiteOrigin_iter`; `component_finite_at_return`; `FiniteOrigin` | `LapPreservation.lean:55`; `LapPreservation.lean:88`; `CurvePeriod.lean:53`; `Itinerary.lean:62` | finiteness of curves at returns |
| `StoredArc`; `ArcSet`; `arcsOf`; `arcHalfEdges`; `HasArc`; `arcHalfEdges_arcsOf` | `StoredArcs.lean:119`; `StoredArcs.lean:134`; `StoredArcs.lean:138`; `StoredArcs.lean:142`; `StoredArcs.lean:145`; `StoredArcs.lean:158` | stored arcs are predicates |
| `StoredArcState`; `StoredArcState.erase`; `StoredArcState.Material`; `RealisesArcs` | `StoredArcs.lean:248`; `StoredArcs.lean:265`; `StoredArcs.lean:278`; `StoredArcs.lean:372` | the record, its ten fields and two timestamps |
| `RealisesArcs.material_iff`; `RealisesArcs.recoverRotor_eq`; `observeArcs` | `StoredArcs.lean:422`; `StoredArcs.lean:489`; `StoredArcs.lean:588` | material cells; the recovered rotor; the actual record |
| `ArcCells`; `ObsPi`; `ObsK2`; `ObsN`; `ObservableState.PiDom`; `ObservableState.NDom` | `Observable.lean:48`; `Observable.lean:54`; `Observable.lean:57`; `Observable.lean:60`; `Observable.lean:90`; `Observable.lean:94` | Π, K2 and dom(N), derived from the arcs |
| `stageRecord`; `StoredArcState.mk_congr`; `observeArcs_eq_stageRecord` | `StageRecord.lean:35`; `StageRecord.lean:51`; `StageRecord.lean:78` | the stage record; congruence with dependent N and π; the bridge |
| `realisesArcs_iff_eq`; `RealisesArcs.piDom_iff`; `actualRotorOracle`; `actualVisOracle` | `SemanticState.lean:83`; `SemanticState.lean:107`; `SemanticState.lean:133`; `SemanticState.lean:152` | realisation is equality; the actual oracles |
| `Query`; `Query.Lawful` | `TracingQueries.lean:28`; `TracingQueries.lean:34` | the two kinds of lawful question |
| `StoredArcState.rotorLookup`; `visitedLookup`; `RotorOracleCorrect`; `VisOracleCorrect` | `Lookups.lean:61`; `Lookups.lean:126`; `Lookups.lean:149`; `Lookups.lean:155` | the classical domain test; oracle correctness |
| `RealisesArcs.rotorLookup_correct`; `visitedLookup_correct_arcs` | `Lookups.lean:225`; `Lookups.lean:265` | the lookups are the actual T_i rotor and visited flag |
| `tiling_eq_of_rotor`; `onGamma_eq_of_tiling`; `visitCount_eq_of_tiling`; `onCompanion_eq_of`; `tiling_lap_eq_of` | `ChangeClassification.lean:74`; `ChangeClassification.lean:78`; `ChangeClassification.lean:82`; `ChangeClassification.lean:102`; `ChangeClassification.lean:114` | the stage data shared by two fields |
| `classification_iff`; `reflection_classification_iff` | `ChangeClassification.lean:356`; `ReflectionLabels.lean:254` | certified alternatives — NOT substituted for Λ |
| `stageRecord_toggleOn`; `blank_returns_classification`; `changedField`; `pairChange` | `ComponentToggle.lean:316`; `ReflectionReturns.lean:162`; `AdmissibleChange.lean:82`; `SymmetricPair.lean:138` | the congruence pattern; two blank returns with equal data |
| `traceDX`; `ParityRequest`; `AnswerCorrect` | `CompletionD.lean:268`; `ParityInput.lean:53`; `ParityInput.lean:178` | emitted requests (§5.4) |
| `blank_finite_horizon` | `SemanticHorizon.lean:147` | NOT used: it concerns the operational packet runner, not a finite state space |
| `FinitePorts`; `finite_sequence_repeats` (root) | `Matching.lean:6`; `FiniteCycles.lean:6` | the finite carrier form; pigeonhole (no explicit bound in its statement) |
| `Cell`; `LatticeHalfEdge`; `neighbour`; `cross` (root) | `Lattice.lean:4`; `Lattice.lean:5`; `Lattice.lean:19`; `Lattice.lean:22` | the lattice |
| `Rotor`; `Tile.mate`; `Tile.ofRotor`; `oddColour` (root) | `TruchetTiles.lean:10`; `TruchetTiles.lean:15`; `TruchetTiles.lean:40`; `TruchetTiles.lean:48` | the tile tables |
| `Configuration.internal`; `Configuration.curveGraph`; `Configuration.CurveConnected` (root) | `TilingConnectivity.lean:5`; `TilingConnectivity.lean:16`; `TilingConnectivity.lean:17` | the curve graph |
| `AlternatingGraph.Connected`; `AlternatingGraph.Q`; `AlternatingGraph.connected_power` (root) | `AlternatingGraph.lean:51`; `OrbitCorrespondence.lean:7`; `OrbitCorrespondence.lean:141` | connectivity and the frozen step Q = cross ∘ internal |
| `Reconstruction.unaffected_new_path_old`; `TruchetOrientation.component_finite` (root) | `UnaffectedComponents.lean:39`; `TruchetOrientation.lean:79` | used inside `component_finite_of_finiteRotorSupport` |

## Appendix B. Dependency table

| deduction | uses (kernel-checked unless marked PD) |
|---|---|
| PD1 (L2) | `step`, `initial`, `W_visited_iff`, `visited_iff_stepped`, `returnTime_ge`, `atOrigin_W_returnTime` |
| PD2 (L3) | `step`, `run` |
| PD3 (L2b) | PD1; `visitedLookup`, `visitedLookup_correct_arcs` |
| PD4 (L1) | `step`, `run`, `W` |
| PD5 (L6) | `step`, `exitSide`, `cross`, `run_crossConsistent` |
| PD6 (L6b) | PD4; `W_visited_iff`, `W_counters_eq_moves`, `crossesAt` |
| PD7 | `atOrigin_W_returnTime`, `returns_complete`, `returnTime_lt`, `no_return_between`, `history_origin_label`, `counters_axis_returnTime`, `axisEdge` |
| PD8 | PD2; `step`, `W_visited_iff` |
| PD9 (L8) | PD5–PD8; the bounded pigeonhole (the pattern of `finite_sequence_repeats`); `W_returnTime_symbols`, `W_returnTime_visited`, `historyParity` |
| PD10 | PD4, PD6; `RotorOracleCorrect`, `RealisesArcs.recoverRotor_eq` |
| PD11 (L4) | `allLeft_Q`, `allLeft_apply`, `tiling_apply`, `Tile.ofRotor`, `Tile.mate`, `neighbour`, `cross`, `Configuration.internal`, `AlternatingGraph.Q`, `AlternatingGraph.connected_power`, `AlternatingGraph.Connected` (induction) |
| PD12 (L5) | PD4, PD11; `W_returnTime_symbols`, `W_returnTime_visited`, `lapIter_succ'`, `gammaCell_iff`, `untouched_symbol`, `exchanged_single_iff`, `not_exchanged_of_zero`, `AttachedAt`, `OnCompanion`, `arcsOf`, `arcHalfEdges_arcsOf`, `RealisesArcs.material_iff`, `ObsK2`, `ObsN`, `ObsPi` |
| PD13 (L7) | `StoredArcState.mk_congr`, `StoredArcState.Material`, `HasArc` |
| PD14 (L7′) | `onGamma_eq_of_tiling`, `visitCount_eq_of_tiling`, `onCompanion_eq_of`, `tiling_lap_eq_of`, `StoredArcState.mk_congr`, `stageRecord` (pattern: `stageRecord_toggleOn`) |
| PD15 (L7″) | PD4, PD14; `RealisesArcs.rotorLookup_correct`, `tiling_eq_of_rotor`, `exchanged_iff`, `RealisesArcs`, `RealisesArcs.piDom_iff`, `observeArcs_eq_stageRecord`, `realisesArcs_iff_eq`, `lapIter_succ'`, `originCells_finite`, `finiteOrigin_iter`, `component_finite_at_return` |
| Theorem F, L9 | PD3, PD7, PD9, PD10, PD15 (or PD12, PD13); `observeArcs_eq_stageRecord`, `realisesArcs_iff_eq`, `visitedLookup_correct_arcs`, `historyParity` |
| (a)_R ⇒ (c)_R | Theorem F; M1, M2; the current-data report §4.2–4.3 |
| two labels | Theorem F; `blank_returns_classification`, `RealisesArcs.rotorLookup_correct`, `visitedLookup_correct_arcs`, `observeArcs_eq_stageRecord`, `traceDX` |

## Appendix C. Proposed Lean statements (as elaborated by the probe)

The text below is Part 2 of the scratch `probe.lean`, verbatim. Every `#check` elaborated: Λ as a predicate `… → Parity → Prop`, and each of L0–L9 with type `Prop` (§8). No proof was written. Each statement is preceded by `open TurmiteLean TurmiteLean.Parity in`.

| statement | content | effort |
|---|---|---|
| Λ, L0 | the target; nonemptiness from authenticity (j = i) | routine |
| L1, L3, L6, L6b | unvisited cells keep their symbol; monotonicity; commutation of the projection; defaults before departure | routine (induction on `run`, unfolding `step`) |
| L2, L2b | visited set ⊆ every origin-containing set closed under visited neighbours; exploration completeness through `visitedLookup` | routine (the walk is the path; `visitedLookup_correct_arcs`) |
| L4 | all-left locality | substantive: the eight-case table (★) and induction on `Connected` |
| L5 | the carrier N₃ for the record of every blank return | substantive: assembly of L4, L1 and the stage facts |
| L7 | the carrier criterion ⇔ equality | routine (`StoredArcState.mk_congr`) |
| L7′ | congruence of stage records | routine (the `stageRecord_toggleOn` pattern with the `ChangeClassification.lean` extraction lemmas) |
| L7″ | the factorised finite criterion for a candidate return | moderate: assembly of L1, L7′ and kernel-checked lemmas |
| L8 | a bounded representative return (index parity, symbols, visited set, labels) | substantive: an explicit finite enumeration of projected states (std-only Lean has no Fintype class; the repository's pigeonhole `finite_sequence_repeats` has no explicit bound in its statement) and the periodic transport |
| L9 | Λ is attained below the bound computed from the recovered visited set | routine given L8 |

Recommended order for the next bounded milestone: L1, L3, L2, L2b, L6, L6b, L7′, L7″, L8, L9 (the reduction through criterion C2); then L4, L5 and L7 (the carrier) if the spatial statement is wanted for its own sake.

```lean
/- Part 2: the proposed statements, elaborated as propositions only (no proof, no placeholder). -/

/- (Λ) the semantic target, as a predicate on Parity. -/
open TurmiteLean TurmiteLean.Parity in
#check fun (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (v : Parity) =>
  ∃ j : Nat, j % 2 = 1 ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
    VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ historyParity blank blank_blockAligned j e = v

/- (L0) nonemptiness from authenticity. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge),
  i % 2 = 1 → RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o →
  VisOracleCorrect blank blank_blockAligned i R.erase ov →
  ∃ v : Parity, ∃ j : Nat, j % 2 = 1 ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
    VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ historyParity blank blank_blockAligned j e = v)

/- (L1) unvisited cells keep their start symbol. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (σ₀ : SymbolField) (n : Nat) (x : Cell), (W σ₀ n).visited x = false → (W σ₀ n).symbols x = σ₀ x)

/- (L2) the visited set is contained in every origin-containing set closed under visited neighbours. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (σ₀ : SymbolField) (n : Nat) (E : Cell → Prop), E (0, 0) →
  (∀ (x : Cell) (s : Side), E x → (W σ₀ n).visited (neighbour x s) = true → E (neighbour x s)) →
  ∀ x : Cell, (W σ₀ n).visited x = true → E x)

/- (L2b) completeness of the exploration through the existing visitedness lookup. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (i : Nat) (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (E : Cell → Prop),
  RealisesArcs R blank i → VisOracleCorrect blank blank_blockAligned i R.erase ov → E (0, 0) →
  (∀ x : Cell, E x → visitedLookup R.erase ov x = true) →
  (∀ (x : Cell) (s : Side), E x → visitedLookup R.erase ov (neighbour x s) = true → E (neighbour x s)) →
  ∀ x : Cell, visitedLookup R.erase ov x = true ↔ E x)

/- (L3) monotonicity of the visited set. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (σ₀ : SymbolField) (n m : Nat) (x : Cell), (W σ₀ n).visited x = true → (W σ₀ (n + m)).visited x = true)

/- (L4) all-left locality. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (σ : SymbolField) (p q r : LatticeHalfEdge),
  (tiling σ).CurveConnected p q → (tiling σ).CurveConnected p r →
  (∃ d : LatticeHalfEdge, (tiling σ).CurveConnected p d ∧ rotorOf (σ d.cell) = .right ∧
      (q.cell.1 - d.cell.1).natAbs ≤ 1 ∧ (q.cell.2 - d.cell.2).natAbs ≤ 1) ∨
    ((q.cell.1 - r.cell.1).natAbs ≤ 1 ∧ (q.cell.2 - r.cell.2).natAbs ≤ 1))

/- (L5) the carrier: every field of the record of a blank return is default outside N2 / N3 of the visited set and
the origin. -/
open TurmiteLean TurmiteLean.Parity in
#check ((∀ (i : Nat) (x : Cell),
    (¬ ∃ y : Cell, (visitedIter i blank emptyVisited y = true ∨ y = (0, 0)) ∧
      (x.1 - y.1).natAbs ≤ 2 ∧ (x.2 - y.2).natAbs ≤ 2) →
    ¬ (observeArcs blank i).Material x ∧ (observeArcs blank i).c0 x = 0 ∧ ¬ (observeArcs blank i).F0 x ∧
      (observeArcs blank i).c1 x = 0 ∧ ¬ (observeArcs blank i).F1 x) ∧
  (∀ (i : Nat) (x : Cell),
    (¬ ∃ y : Cell, (visitedIter i blank emptyVisited y = true ∨ y = (0, 0)) ∧
      (x.1 - y.1).natAbs ≤ 3 ∧ (x.2 - y.2).natAbs ≤ 3) →
    ¬ (observeArcs blank i).erase.NDom x))

/- (L6) the projection commutes with the genuine step while the head is in D. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (D : Cell → Prop) (w w' : WalkerState), D w.cell → w.cell = w'.cell → w.heading = w'.heading →
  (∀ x : Cell, D x → w.symbols x = w'.symbols x) → (∀ x : Cell, D x → w.visited x = w'.visited x) →
  (∀ p : LatticeHalfEdge, (D p.cell ∨ D (cross p).cell) → w.counters p % 2 = w'.counters p % 2) →
  (step w).cell = (step w').cell ∧ (step w).heading = (step w').heading ∧
    (∀ x : Cell, D x → (step w).symbols x = (step w').symbols x) ∧
    (∀ x : Cell, D x → (step w).visited x = (step w').visited x) ∧
    ∀ p : LatticeHalfEdge, (D p.cell ∨ D (cross p).cell) → (step w).counters p % 2 = (step w').counters p % 2)

/- (L6b) before the head leaves D: unvisited and blank outside D, no crossing of an edge with no endpoint in D. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (σ₀ : SymbolField) (n : Nat) (D : Cell → Prop), (∀ k : Nat, k < n → D (W σ₀ k).cell) →
  (∀ x : Cell, ¬ D x → (W σ₀ n).visited x = false ∧ (W σ₀ n).symbols x = σ₀ x) ∧
  ∀ p : LatticeHalfEdge, ¬ D p.cell → ¬ D (cross p).cell → (W σ₀ n).counters p = 0)

/- (L7) the finite comparison criterion on a common carrier C. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (R R' : StoredArcState) (C : Cell → Prop),
  (∀ x : Cell, ¬ C x → ¬ R.Material x ∧ R.c0 x = 0 ∧ ¬ R.F0 x ∧ R.c1 x = 0 ∧ ¬ R.F1 x ∧ ¬ R.erase.NDom x) →
  (∀ x : Cell, ¬ C x → ¬ R'.Material x ∧ R'.c0 x = 0 ∧ ¬ R'.F0 x ∧ R'.c1 x = 0 ∧ ¬ R'.F1 x ∧ ¬ R'.erase.NDom x) →
  (((∀ a : StoredArc, C a.cell →
        ((R.arcs0 a ↔ R'.arcs0 a) ∧ (R.arcsAtt a ↔ R'.arcsAtt a) ∧ (R.arcs1 a ↔ R'.arcs1 a) ∧
          (R.arcsFos a ↔ R'.arcsFos a))) ∧
      (∀ x : Cell, C x → R.c0 x = R'.c0 x ∧ (R.F0 x ↔ R'.F0 x) ∧ R.c1 x = R'.c1 x ∧ (R.F1 x ↔ R'.F1 x)) ∧
      (∀ x : Cell, C x → ∀ (hx : R.erase.NDom x) (hx' : R'.erase.NDom x), R.N ⟨x, hx⟩ = R'.N ⟨x, hx'⟩) ∧
      (∀ x : Cell, C x → ∀ (hx : R.erase.PiDom x) (hx' : R'.erase.PiDom x), R.π ⟨x, hx⟩ = R'.π ⟨x, hx'⟩)) ↔
    R = R'))

/- (L7') congruence of stage records. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (σ σ' : SymbolField) (V : Cell → Bool), tiling σ' = tiling σ → Exchanged σ' = Exchanged σ →
  Exchanged (lapSymbols σ') = Exchanged (lapSymbols σ) →
  (∀ x : Cell, (stageRecord σ V).erase.PiDom x → parity (σ' x) = parity (σ x)) →
  stageRecord σ' V = stageRecord σ V)

/- (L7'') the factorised finite criterion for a candidate blank return j against an authentic input at i. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor),
  RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o →
  visitedIter j blank emptyVisited = visitedIter i blank emptyVisited →
  ((RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o) ↔
    ((∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x)) ∧
      (∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) ∧
      (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 → (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) ∧
      (∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
        R.π ⟨x, hx⟩ = parity (lapIter j blank x)))))

/- (L8) a bounded representative with the same index parity, symbols, visited set and labels. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (j : Nat) (L : List Cell),
  (∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔ x ∈ L) →
  ∃ j' : Nat, returnTime blank blank_blockAligned.finiteRotorSupport j' < L.length * 2 ^ (7 * L.length + 2) + 1 ∧
    j' % 2 = j % 2 ∧
    (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).symbols =
      (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols ∧
    (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).visited =
      (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited ∧
    ∀ p : LatticeHalfEdge, historyParity blank blank_blockAligned j' p = historyParity blank blank_blockAligned j p)

/- (L9) the reduction: the target is attained below a bound computed from the recovered visited set. -/
open TurmiteLean TurmiteLean.Parity in
#check (∀ (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (L : List Cell),
  (∀ x : Cell, visitedLookup R.erase ov x = true ↔ x ∈ L) → ∀ v : Parity,
    (∃ j : Nat, j % 2 = 1 ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
      VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ historyParity blank blank_blockAligned j e = v) ↔
    (∃ j : Nat, returnTime blank blank_blockAligned.finiteRotorSupport j < L.length * 2 ^ (7 * L.length + 2) + 1 ∧
      j % 2 = 1 ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
      VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ historyParity blank blank_blockAligned j e = v))
```

## 11. Correction (appended by the m6-finite-projection milestone, 2026-11-07 GMT)

Appended on 2026-11-07 by the milestone on branch `lean/m6-finite-projection-2026-11-07`, on the author's commission (its item 1; the commission is recorded verbatim in [m6_finite_projection_instruction_verbatim.md](m6_finite_projection_instruction_verbatim.md)). Every byte above this section is unchanged. The clarifications below qualify the text above; where they differ from it, they take precedence.

1. **What L9 formalises.** L9 formalises the bounded semantic characterisation of Λ. It does not by itself formalise Theorem F's terminating recovery procedure, finite exploration, candidate enumeration, pointwise comparison or footprint determinism. In the terms of this report: L9 (Appendix C) says that Λ equals its restriction to the returns with T_j < S(|L|) + 1, for every list L whose members are exactly the cells on which the lookup answers true; the procedure P (§5.1, §5.2), the exploration (§2.3), the enumeration of candidates (§4.1 and §5.1 step 3), the criteria C1 and C2 (§4.2, §4.3) and the footprint determinism of §5.3 are not part of it. L9 still contains the semantic compatibility conditions `RealisesArcs`, `RotorOracleCorrect` and `VisOracleCorrect`: it is not an implemented finite test of them, and it is not a finite-query recovery theorem.
2. **U1 (§7.3).** The interpretation of U1's "no computable procedure exists" is replaced by "no computable implementation under the present representation has been supplied". The sentence of §7.3 therefore reads: without it, stored-field reads are classical (M1), and no computable implementation under the present representation has been supplied. No impossibility theorem was proved; nothing in this report shows that a computable procedure cannot exist. The status line's "a computable implementation (blocked by representation, U1–U2, §7.3)" is to be read in the same way.
3. **The fuelled rule is not an authenticity test.** The rule f of §5.3 returns none when P has not completed with a singleton output within the fuel n; that is all its none means. Nothing in this report excludes that P, run on an inauthentic input, completes within the fuel with a singleton output, in which case f returns some v. No blanket rejection theorem for inauthentic inputs is claimed. The last sentence of §6's first bullet ("the fuelled form of §5.3 returns none there") is to be read accordingly: f returns none whenever P has not completed with a singleton within the fuel, and no claim is made that f returns none at every inauthentic input.

The distinction between the readings M1 and M2 (§1.3) — chosen readings of what a stored-field read is and of what an R-specific rule may use — and a computable implementation, which additionally needs U1 and U2 (§5.3, §7.3), is retained. The semantic theorems commissioned for the m6-finite-projection milestone (L0, L1, L2, L2b, L3, L6, L6b, L8 and L9 of Appendix C) are statements about the genuine walker, the actual records and the lookup functions as mathematical objects; they do not require adopting an operational access-policy interpretation, M1, M2 or any other. Which of them the verifier compiled is reported in [m6_finite_projection_report.md](m6_finite_projection_report.md), not here.
