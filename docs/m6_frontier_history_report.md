# Last-contact history of a frontier collision (m6-frontier-history; paper-only report)

Status: **PAPER-ONLY**; verdict **C** (§5): the last-contact route reproduces the known ambiguity. Labels:
**KERNEL-CHECKED** — a repository declaration at d454abe8, cited as `name` (File.lean:N); **ARCHIVED SCRATCH** —
[P1]–[P21], [Q1]–[Q6] of `docs/m6_collision_paper_report.md`, proved in `docs/m6_collision_paper_scratch_archive/`;
**NEW SCRATCH-CHECKED** — [F1]–[F15] (Appendix B), accepted by `lake env lean` in a scratch file outside the
repository, not repository theorems; **PAPER DEDUCTION** — Appendix A, every step named; **OPEN**; **CANDIDATE**.
Notation of the collision-paper report, with r < s for the pair: T_k, σ_k, V_k, λ_k, Γ_k, Φ_k = A_{k+1}, vc_k,
o_k := `natParity` k; δ := λ_r + λ_s ([P0] labelDiff), M := `changeMask` δ; (H1) every mask cell has vc_{r+3} = 0;
(H2) no mask cell is a `CompanionCell` of σ_{r+3}. Provenance: the branch and the verbatim record
`docs/m6_frontier_history_instruction_verbatim.md` were made by the orchestrating session before its preparation;
the sealed sketch was opened only after this agent's first pass was hashed (13:03:07 UTC; opened 13:03:23 UTC).

## §1 The object (item 3)

A **frontier pair**: odd r < s with `BlankReturnDataEq` (ReturnDataBridge.lean:57) r s and ¬((H1) ∧ (H2)); by
[P10] and [Q3] equivalently `BlankReturnDataEq` r s ∧ ¬ `BlankReturnDataEq` (r + 2) (s + 2). **The decision
witness** [F1] (the n = 0 body of [Q6]): y ∈ M, sides a, b with b ≠ a, b ≠ mate_{σ_{r+3}}(a), the tile of y equal at
T_r and T_{r+3}, and λ_r⟨y, b⟩ ≠ λ_s⟨y, b⟩, in two branches kept apart:
- node 7: (H1) fails, y ∈ `Node7Domain` (DecisionDomains.lean:189) of r, ⟨y, a⟩ on Γ_{r+3};
- node 11: (H1) HOLDS and stays a hypothesis, y ∈ `Node11Domain` (DecisionDomains.lean:193) of r,
  `AttachedArcs` (DecisionDomains.lean:58) (r + 3) ⟨y, a⟩ (a lap-(r + 3) fossil arc); the answers differ by [Q5],
  which uses (H1) for the domain and fossil transfer to s.

Both domains are semantic; no emitted request follows from these facts, so no `ContactRequests` theorem is used.
**The common endpoint tiling** 𝒯 := `tiling` σ_r = `tiling` σ_s ([P7], `tiling_toggleOn` (ComponentToggle.lean:105)).
Put p := ⟨y, b⟩ and **K := the 𝒯-component of p, fixed**. δ is constant on curves (`AdmissibleChange`
(AdmissibleChange.lean:63)), so δ = 1 on K; y ∈ M puts δ = 0 on y's a-arc, so K passes y on the b-arc only. K is
identified with a component of another tiling only where a persistence statement gives it: T_m for j_r < m ≤ r + 3
and j_s < m ≤ s + 3 ([F4], [F5]), and T_{r+4} in node 11 ([F6]) and in node 7 iff λ_r p = 0 ([F11], [F12]).

## §2 Applicability and the two last-contact certificates (item 4)

Applicability needs only the collision facts. [F2]: every cell of K is visited at T_r and lies off cells(Γ_r),
cells(Γ_{r+1}), cells(Φ_r) and cells(Γ_{r+2}); V_s = V_r and 𝒯 is also the T_s tiling, so `lastContact_of_visited`
(ContactIndex.lean:147) applies at r and at s to the same p, and the T_s component of p IS K. [F4], [F5]: K carries
the reviewed `ComponentCertificate` (RequestLocalisation.lean:73) at r AND at s, in both branches, so the theorems
for certified components apply. **[F8], the two certificates**: the last contacts j_r of K before r and j_s before
s, witnesses (w_r, t_r), (w_s, t_s) in K on Γ_{j_r}, Γ_{j_s}; λ_m p = `contactValue` (ContactParity.lean:151) blank
j_r w_r t_r for j_r < m ≤ r + 3 and = `contactValue` blank j_s w_s t_s for j_s < m ≤ s + 3
(`ComponentCertificate.lastContact_value_interval_later` (ContactParity.lean:244)); the two values DIFFER; and

  **j_r < r < r + 4 ≤ j_s < s, in both branches.**

**The combined bit** [F9]: `contactValue` σ₀ j w t = o_j + e with e = 1 iff `Exchanged` (Lap.lean:92) σ_j w ∨
`OnGamma` (Lap.lean:27) σ_j ⟨w, t⟩. The frontier is exactly o_{j_r} + e_r ≠ o_{j_s} + e_s, i.e. j_s − j_r is odd iff
e_r = e_s. Only this bit is the target (the last-contact report's §17): no claim is made that (j, e) is recovered or
necessary. Comparison: the contact sets coincide, `Contact` (ContactIndex.lean:42) r p m ↔ `Contact` s p m for every
m ([F6]), so j_r and j_s are the greatest contacts of ONE set below r and below s; nothing ties w_r to w_s.

## §3 What the frontier restrictions force

- **Contacts in [r, s)** (both branches): none at r, r + 1, r + 2 ([F6]); every half-edge of K lies on some Γ_m with
  r + 4 ≤ m < s ([F10]; an odd number of times, A.8), so every cell of K is touched in [r + 4, s). Node 7: the
  contact at r + 3 happens exactly at the mask cells of K passed once by Γ_{r+3} ([F7]); y is one; each is a node-7
  cell of r ([F3]). Node 11: under (H1) there is no contact at r + 3, and K is still the T_{r+4} component ([F6]).
- **The earliest possible contact.** Node 7: r + 3, attained at y through y's Γ_{r+3} arc, not K's; the first lap
  crossing a half-edge of K is ≥ r + 4. Node 11: ≥ r + 4. In both branches the LAST contact before s is ≥ r + 4.
- **The parity contribution.** λ_{m+1} = λ_m + [· ∈ Γ_m] and λ_{r+4} = λ_r on K ([P16]), so
  bit_s − bit_r = #{m ∈ [r + 4, j_s] : p ∈ Γ_m} mod 2 = 1 (A.8). A contact through a cell's OTHER arc adds 0 to K's
  labels but may switch the tile. The phase rule [F14], uniform over a non-origin component (A.6): lap k exchanges
  every contact cell of a component C of T_k iff λ_k(C) = o_{k+1}, otherwise none. Node 7 at r + 3: K is brushed and
  survives iff λ_r p = 0 ([F11]), cut iff λ_r p = 1 ([F12]); at s + 3 the same with λ_s p ([F13]); exactly one of
  the two continuations cuts K. Node 11: K survives lap r + 3 ([F6]) and, by [F6]'s mirror form, s + 3 (PAPER).
- **Compatibility with the common visited set and the full stored record.** K ⊆ V_r = V_s ([F2]); K misses K2_r
  and cells(Γ_{r+2}) ([F4]); the record reads parities only on K2_r (π on Π_r, the exchange sets on S_r, S_{r+1})
  and visitedness, which is equal. `StageAnchorFree` (ComponentToggle.lean:346) holds for K, so toggling K keeps
  the rotor field, tiling, visited set and complete record (`stageRecord_toggle` (ComponentToggle.lean:407)): both
  bits are certificate-consistent, and j_s ≥ r + 4 lies strictly inside the interval, where the record is silent.

## §4 The search for an obstruction (item 5)

- **A. Persistence of K across [r, s)**: REFUTED at a frontier pair ([F8], [F10]); `lastContact_component`
  (ContactPersistence.lean:98) and the certificate cover only the contact-free stretches (j_r, r + 3], (j_s, s + 3].
- **B. Label rigidity of a re-formed component** — (U): o_{j_s} + e_s = o_{j_r} + e_r. This is the step the
  route needs; see the first unsupported implication below.
- **C. The local formula at each contact.** `lastContact_historyParity` (ContactParity.lean:191) reads each value
  from one earlier state; by [F9] the frontier is a parity relation between j_s − j_r and e_r ⊕ e_s, and no
  declaration constrains j_s − j_r modulo 2 (r, s are odd; j_r, j_s are not).
- **D–G.** Endpoint data (§3, last bullet; Corollary B′ of `docs/m6_current_data_determination_report.md`), the
  mirror component ρK (mirror history, equal labels), the counting invariants (that report's §5.6; the turning
  count, A.9) and the two shadow windows (exactly one continuation cuts K): blind, or a description of the frontier.
- **H. Backward propagation** (the sketch's S4; PAPER A.1–A.5, needing walker reversibility, not formalised):
  a backward parallel window of length m₀ ≥ 0 with σ_{s−m} = `toggleOn` (ComponentToggle.lean:81) σ_{r−m} M; K has
  no contact there (j_r < r − m₀, j_s ≤ s − m₀ − 1); a backward decision cell x on lap r − m₀ − 1 whose residual
  component K′ has last contacts EXACTLY r − m₀ − 1 and s − m₀ − 1 (equal parity) with opposite e-bits; s − r ≥
  m₀ + 5. It stops: nothing forces m₀ ≥ 1, and K′'s e-bits are again decided by its label at that lap ([F14]) — the
  same ambiguity one decision earlier, not an invariant.
- **I. Corners.** Each prescribed corner's δ = 1 component is crossed at the corner's single departure k_c ∈
  [r + 4, s), unexchanged ([P14], A.3 of the collision paper); its last contact is ≥ k_c; same structure. In node 7
  the decision cell y is departed at least three times and is no prescribed corner (A.7).
- **J. The absolute bound** ([P1], [P2], [P11], [P13]) bounds where a frontier pair could sit; it excludes none.

**FIRST UNSUPPORTED IMPLICATION**: (U) "the combined bit written on K by its last contact inside [r + 4, s) equals
the bit K carried at T_r", i.e. o_{j_s} + e_s = o_{j_r} + e_r. The available results do not supply it: (1) the
last-contact theorems are one-index historical certificates (each value is a function of T_j alone); (2) every
persistence statement needs a contact-free stretch, and contacts are forced in [r + 3 or r + 4, j_s]; (3) every
endpoint datum is invariant under toggling K (`simultaneous_change` (AdmissibleChange.lean:282)), so no
certificate-level argument can give it; (4) [F15]: (U) quantified over the frontier witnesses is EQUIVALENT to
`OddBlankReturnDataInjective` (ReturnDataInjectivity.lean:47) — supplying it is the open problem itself.

## §5 The verdict (item 5)

**Verdict C.** The route — frontier pair, decision witness, K fixed in 𝒯, two last-contact certificates — is
supported up to the comparison j_r < r < r + 4 ≤ j_s < s with unequal combined bits, which is [Q6] translated into
last-contact language. Its first unsupported implication is (U) above; by [F15] it is as strong as injectivity, so
the route reproduces the known ambiguity. Precise remaining gap (OPEN): a frontier pair whose decision component has
o_{j_r} + e_r ≠ o_{j_s} + e_s, equivalently (with [P13]) a pair with `BlankReturnDataEq` and i ≠ j.
(1) New necessary conditions — refinements, at the level of the whole component, of [P8], [P16], [P17], [Q4],
[Q5] and K5/K9 of `docs/m6_actual_return_collisions_report.md` (NEW SCRATCH-CHECKED unless marked): [F4], [F5];
no contact at r..r + 2 [F6]; r + 3 contacts exactly at node-7 mask cells of K [F3], [F7]; j_s ≥ r + 4 [F8]; K
recrossed in [r + 4, s) [F10]; node 7: K cut at r + 3 iff λ_r p = 1, at s + 3 iff λ_s p = 1 [F11]–[F13]; node 11:
K untouched through lap r + 3 [F6]; y departed ≥ 3 times (PAPER A.7); the backward window and decision cell (PAPER
A.1–A.5). (2) Reductions and translations, not progress on existence: [F1], [F8], [F9], [F14], [F15]. (3) Open:
(U); m₀ ≥ 1; any relation between T_{j_r} and T_{j_s}; the sketch's coboundary lens (not checked).

## §6 Scope and stop line

Changed: the new archive, the appended corrections section, this report (and the record placed by the orchestrating
session). No Lean source, `All.lean`, script or existing archive changed; no verifier, no `lake build`; nothing
evaluated; no example, run, extraction, push, tag, amendment or Addendum 4. Not claimed: determination,
injectivity or its negation, existence or non-existence of a collision, residual elimination, reachability of any
twin, any request-level statement. The scratch files stay outside the repository and are not archived here.

## Appendix A — PAPER DEDUCTIONS

- **A.1 Reversibility (sketch S4.0) and lap injectivity.** Core κ(w) := (symbols, cell, heading). (i) κ(`step`
  (Walker.lean:54) w) depends on κ(w) only. (ii) κ(step w) = κ(step w′) ⇒ κ(w) = κ(w′): the exit sides `exitSide`
  (Walker.lean:50) agree (the new headings); the cells agree by `neighbour_opposite` (Visited2Domain.lean:76); off
  that cell the symbols agree, at it a + 1 = a′ + 1 in Fin 4; `turn` (Walker.lean:37) at the common rotor is a
  bijection of Side (a four-case table), so the headings agree. (iii) If σ, σ′ have a `Lap` (Itinerary.lean:65)
  and `H1` (Realisation.lean:36) and `lapSymbols` (Lap.lean:84) σ = `lapSymbols` σ′, then σ = σ′: by
  `lap_final_state` (Returns.lean:146) both runs end with core (lapSymbols σ, (0, 0), north); (i)–(ii) backwards give
  equal cores l.length − k and l′.length − k steps in; if the lengths differed, the longer run would be at (0, 0)
  heading north strictly inside its lap, against `not_axis_of_lt` (Itinerary.lean:115) via `prefix_invariant`
  (Realisation.lean:153) and `atOrigin_iff` (Walker.lean:83).
- **A.2 The backward window (S4.1).** m₀ := the largest m ≤ r such that no mask cell lies on Γ_{r−1}, …, Γ_{r−m}.
  For m < m₀, τ := `toggleOn` σ_{r−m−1} M has σ_{r−m−1}'s tiling (hence a lap: `finiteOrigin_iter`
  (LapPreservation.lean:88), `exists_lap` (Itinerary.lean:72)) and H1 (a doubly passed cell is off M; `stageH1`
  (Returns.lean:179)); `lapSymbols_toggleOn` (ComponentToggle.lean:240) gives `lapSymbols` τ = `toggleOn` σ_{r−m} M =
  σ_{s−m} (induction) = `lapSymbols` σ_{s−m−1}; A.1 gives σ_{s−m−1} = τ. Hence for m ≤ m₀: equal tilings,
  Γ_{s−m} = Γ_{r−m}, equal lap lengths, λ_{r−m} + λ_{s−m} = δ, and δ = 0 on Γ_{r−m} (o_{r−m} = o_{s−m}). m₀ < r:
  a mask cell is visited at T_r, so lies on some Γ_j, j < r (`visited_gammaCells` (ContactIndex.lean:64)).
- **A.3 No residual contact in the window (S4.3).** Let δ p = 1 and suppose a cell of K lies on Γ_{r−m}, 1 ≤ m ≤ m₀;
  take m* least. Then j_r = r − m* and, the Γ's being equal, j_s = s − m* with the same witness (w, t): o equal
  (r ≡ s mod 2), `OnGamma` equal (same tiling), `Exchanged` equal (`exchanged_toggleOn` (ComponentToggle.lean:253);
  w is off M by the window's definition). Equal values against [F8]. So j_r < r − m₀ and j_s ≤ s − m₀ − 1.
- **A.4 The backward decision cell (S4.4).** Let x be the last mask cell visited by lap r − m₀ − 1. Backwards from
  T_{r−m₀} and T_{s−m₀} the cores differ exactly by `flip0` (ComponentToggle.lean:62) on M; while the re-entered
  cell is off M the unique predecessors (A.1(ii)) coincide and neither run is at its lap start; at x the previous
  rotors differ (rotorOf (flip0 a − 1) ≠ rotorOf (a − 1), a four-case table): the two laps enter x through opposite
  entry sides and leave it through the same side. Not both laps pass x twice (`stageH1` at both: the end parities at
  x differ); if one does, the other passes x once from an even symbol; so exactly one lap exchanges x
  (`exchanged_iff` (Lap.lean:153)). For the δ = 1 arc of x (component K′), A.3 gives LastContact r K′ (r − m₀ − 1)
  and LastContact s K′ (s − m₀ − 1): equal parity, unequal values ([F8] for K′), so opposite e-bits. The pair
  (r − m₀ − 1, s − m₀ − 1) is NOT claimed to share its permitted data.
- **A.5 (S4.5).** By [P16] and A.2 a residual half-edge is crossed by no lap of r..r + 3 or s − m₀..s − 1; it is
  crossed an odd number of times in [r, s) (A.8), so r + 4 ≤ s − m₀ − 1, i.e. s − r ≥ m₀ + 5.
- **A.6 Uniform phase.** For a component C of T_k other than Γ_k, a cell of C on Γ_k is passed once with C on its
  other arc (a double pass puts C's arc on Γ_k: `visitCount_two_iff` (Lap.lean:200)); [F14] then decides every
  contact cell of C at lap k by the one value λ_k(C).
- **A.7 (node 7).** Lap r + 3 passes y once through the a-arc; [F10] gives a later lap crossing ⟨y, b⟩; y's
  departures over [T_r, T_s) are odd (y ∈ M; K7, K8 of the collisions report), hence ≥ 3, while a prescribed
  corner is departed exactly once ([P14]).
- **A.8 Parity count.** K5 of the collisions report: δ q is the parity of #{m ∈ [r, s) : q on Γ_m}; with [P16],
  `lastContact_untouched` (ContactPersistence.lean:79) after j_s and λ_r, λ_s constant on K, bit_s − bit_r is the
  parity of #{m ∈ [r + 4, j_s] : p ∈ Γ_m}, which is 1 at a frontier pair.
- **A.9 Turning count (sketch S5.1, dead end).** The net turn over [T_r, T_s) is ≡ 0 (mod 4); off M turns cancel in
  blocks L L R R; on M the remainders give ε = +1 for σ_r x ∈ {0, 3}, −1 for {1, 2} (checked by hand); mirror pairs
  make this |M| ≡ 0 (mod 4), already implied by even arc counts and mirror-paired residual curves: blind.

## Appendix B — the NEW SCRATCH-CHECKED statements, verbatim

Inserted by script from `f_blocks.md`; [P0] is the collision-paper report's scratch abbreviation.
### [P0] labelDiff
```lean
noncomputable def labelDiff (i j : Nat) : Labels :=
  fun q => historyParity blank blank_blockAligned i q + historyParity blank blank_blockAligned j q
```
Scratch abbreviation, not a repository definition: δ of `historyParity` (DecisionDomains.lean:269); the scratch file
names it OrchProbe.delta; conformance by unfolding.
### [F1] frontier_witness
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s →
    ¬ ((∀ x, changeMask (labelDiff r s) x → visitCount (lapIter (r + 3) blank) x = 0) ∧
        (∀ x, CompanionCell (lapIter (r + 3) blank) x → ¬ changeMask (labelDiff r s) x)) →
    ∃ (y : Cell) (a b : Side), changeMask (labelDiff r s) y ∧
      ((Node7Domain blank r y ∧ OnGamma (lapIter (r + 3) blank) ⟨y, a⟩) ∨
        ((∀ x, changeMask (labelDiff r s) x → visitCount (lapIter (r + 3) blank) x = 0) ∧
          Node11Domain blank r y ∧ AttachedArcs blank (r + 3) ⟨y, a⟩)) ∧
      b ≠ a ∧ b ≠ (tiling (lapIter (r + 3) blank) y).mate a ∧
      tiling (lapIter (r + 3) blank) y = tiling (lapIter r blank) y ∧
      historyParity blank blank_blockAligned r ⟨y, b⟩ ≠ historyParity blank blank_blockAligned s ⟨y, b⟩
```
The n = 0 body of [Q6]: (H1) fails → `node7_extract` (DecisionDomains.lean:207), [Q4]; (H1) holds →
`node11_has_fossil_arc` (DecisionDomains.lean:321), [Q5]; `tile_unchanged_of_untouched` (DecisionDomains.lean:245).
### [F2] component_cells
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s →
    ∀ (p : LatticeHalfEdge), labelDiff r s p = 1 →
    ∀ (w : Cell) (t : Side), (tiling (lapIter r blank)).CurveConnected p ⟨w, t⟩ →
      visitedIter r blank emptyVisited w = true ∧ ¬ GammaCells blank r w ∧ ¬ GammaCells blank (r + 1) w ∧
        ¬ AttachedCells blank (r + 1) w ∧ ¬ GammaCells blank (r + 2) w
```
δ = 1 on the component (constant on curves); the zero clauses of `AdmissibleChange` (AdmissibleChange.lean:63) exclude
unvisited cells, Γ_r, Γ_{r+1}, Φ_r; Γ_{r+2} by [P8] and [P16].
### [F3] component_gamma3
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s →
    ∀ (p : LatticeHalfEdge), labelDiff r s p = 1 →
    ∀ (w : Cell) (t : Side), (tiling (lapIter r blank)).CurveConnected p ⟨w, t⟩ → GammaCells blank (r + 3) w →
      changeMask (labelDiff r s) w ∧ Node7Domain blank r w ∧
        (ExchangeSet blank (r + 3) w ↔ historyParity blank blank_blockAligned r p = 1)
```
[P16] at m = 3 makes the Γ_{r+3} arc δ = 0, so the cell is in M; pass count 1; [P8], [P18]; `node7_exchange_history`
(DecisionDomains.lean:296) at a side of the component.
### [F4] certificate_r
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s →
    ∀ (p : LatticeHalfEdge), labelDiff r s p = 1 → ComponentCertificate blank r p
```
[F2]; `untouched_of_not_K2` (DecisionDomains.lean:196); `connected_iff_of_untouchedDuring`
(RequestPersistence.lean:123); [P16]; `returns_delta_zero_of_meetsLine` (ReflectionReturns.lean:115).
### [F5] certificate_s
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s →
    ∀ (p : LatticeHalfEdge), labelDiff r s p = 1 → ComponentCertificate blank s p
```
From [F4] through the shadow [P9]: `gammaCell_toggleOn` (ComponentToggle.lean:221), `companionCell_toggleOn`
(ComponentToggle.lean:272) and the archived K2_shadow.
### [F6] contact_window
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s →
    ∀ (p : LatticeHalfEdge), labelDiff r s p = 1 →
      (∀ m, m ≤ 2 → ¬ Contact blank r p (r + m)) ∧
      (∀ m, m ≤ 2 → ¬ Contact blank s p (r + m)) ∧
      (∀ m, Contact blank r p m ↔ Contact blank s p m) ∧
      (∀ m, m ≤ 3 → (Contact blank s p (s + m) ↔ Contact blank r p (r + m))) ∧
      ((∀ x, changeMask (labelDiff r s) x → visitCount (lapIter (r + 3) blank) x = 0) →
        ¬ Contact blank r p (r + 3) ∧
        ∀ q, (tiling (lapIter (r + 4) blank)).CurveConnected p q ↔ (tiling (lapIter r blank)).CurveConnected p q)
```
[F2] for r..r + 2; the common tiling and [P9] for the r/s and mirror forms; under (H1), [F3] excludes Γ_{r+3} and four
untouched laps give the T_{r+4} component.
### [F7] contact_r3_iff
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s →
    ∀ (p : LatticeHalfEdge), labelDiff r s p = 1 →
      (Contact blank s p (r + 3) ↔ ∃ (w : Cell) (t : Side), (tiling (lapIter r blank)).CurveConnected p ⟨w, t⟩ ∧
        changeMask (labelDiff r s) w ∧ visitCount (lapIter (r + 3) blank) w = 1)
```
⇒ by [F3]; ⇐ by `gammaCell_iff` (Companions.lean:43); the T_s component is the T_r component.
### [F8] two_certificates
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → r < s → BlankReturnDataEq r s →
    ∀ (p : LatticeHalfEdge), labelDiff r s p = 1 →
    ∃ (jr js : Nat) (wr ws : Cell) (tr ts : Side),
      LastContact blank r p jr ∧ (tiling (lapIter r blank)).CurveConnected p ⟨wr, tr⟩ ∧ GammaCells blank jr wr ∧
      LastContact blank s p js ∧ (tiling (lapIter s blank)).CurveConnected p ⟨ws, ts⟩ ∧ GammaCells blank js ws ∧
      (∀ m, jr < m → m ≤ r + 3 → historyParity blank blank_blockAligned m p = contactValue blank jr wr tr) ∧
      (∀ m, js < m → m ≤ s + 3 → historyParity blank blank_blockAligned m p = contactValue blank js ws ts) ∧
      contactValue blank jr wr tr ≠ contactValue blank js ws ts ∧ jr < r ∧ r + 4 ≤ js ∧ js < s
```
`lastContact_of_visited` (ContactIndex.lean:147) at r and s, `lastContact_witness` (ContactIndex.lean:162), the
certificate interval theorem with [F4], [F5]; r + 4 ≤ j_s by the label recurrence and [P16].
### [F9] contactValue_bit
```lean
∀ (σ₀ : SymbolField) (j : Nat) (w : Cell) (t : Side),
    ((Exchanged (lapIter j σ₀) w ∨ OnGamma (lapIter j σ₀) ⟨w, t⟩) → contactValue σ₀ j w t = natParity j + 1) ∧
    (¬ (Exchanged (lapIter j σ₀) w ∨ OnGamma (lapIter j σ₀) ⟨w, t⟩) → contactValue σ₀ j w t = natParity j)
```
`contactValue_eq` (ContactParity.lean:155) and `natParity_succ` (Transport.lean:80).
### [F10] component_recrossed
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → r < s → BlankReturnDataEq r s →
    ∀ (p : LatticeHalfEdge), labelDiff r s p = 1 →
    ∀ (q : LatticeHalfEdge), (tiling (lapIter r blank)).CurveConnected p q →
      ∃ m, r + 4 ≤ m ∧ m < s ∧ OnGamma (lapIter m blank) q
```
As in [F8] for every half-edge of the component (δ = 1 there): the label recurrence of the archived probe and [P16].
### [F11] survives_r3
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s →
    ∀ (p : LatticeHalfEdge), labelDiff r s p = 1 → historyParity blank blank_blockAligned r p = 0 →
    ∀ q, (tiling (lapIter (r + 4) blank)).CurveConnected p q ↔ (tiling (lapIter r blank)).CurveConnected p q
```
`connected_iff_of_agree` (ContactPersistence.lean:47): tiles unchanged by laps r..r + 2 ([F4]) and by lap r + 3 (no
exchange by [F3]; `tiling_lap_of_not` (Lap.lean:143)).
### [F12] node7_cut
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s →
    ∀ (p : LatticeHalfEdge), labelDiff r s p = 1 →
    ∀ (w : Cell) (t : Side), (tiling (lapIter r blank)).CurveConnected p ⟨w, t⟩ → GammaCells blank (r + 3) w →
      historyParity blank blank_blockAligned r p = 1 →
      ¬ (∀ q, (tiling (lapIter (r + 4) blank)).CurveConnected p q ↔ (tiling (lapIter r blank)).CurveConnected p q)
```
`tiling_lap_of` (Lap.lean:147) switches the tile; `mate_ne` (TruchetTiles.lean:22) and `switch_partner_distinct`
(TruchetTiles.lean:30) put the new mate on the δ = 0 arc.
### [F13] s_side
```lean
∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s →
    ∀ (p : LatticeHalfEdge), labelDiff r s p = 1 →
      (∀ (w : Cell) (t : Side), (tiling (lapIter s blank)).CurveConnected p ⟨w, t⟩ → GammaCells blank (s + 3) w →
        changeMask (labelDiff r s) w ∧ Node7Domain blank s w ∧
        (ExchangeSet blank (s + 3) w ↔ historyParity blank blank_blockAligned s p = 1)) ∧
      (historyParity blank blank_blockAligned s p = 0 →
        ∀ q, (tiling (lapIter (s + 4) blank)).CurveConnected p q ↔ (tiling (lapIter s blank)).CurveConnected p q) ∧
      (∀ (w : Cell) (t : Side), (tiling (lapIter s blank)).CurveConnected p ⟨w, t⟩ → GammaCells blank (s + 3) w →
        historyParity blank blank_blockAligned s p = 1 →
        ¬ (∀ q, (tiling (lapIter (s + 4) blank)).CurveConnected p q ↔
          (tiling (lapIter s blank)).CurveConnected p q))
```
[F3], [F11], [F12] at the pair (s, r): `blankReturnDataEq_symm` (ReturnDataBridge.lean:76), commutativity of the sum,
the common tiling.
### [F14] phase_rule
```lean
∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (k : Nat) (x : Cell) (a b : Side),
    visitCount (lapIter k σ₀) x = 1 → OnGamma (lapIter k σ₀) ⟨x, a⟩ → b ≠ a →
    b ≠ (tiling (lapIter k σ₀) x).mate a →
      (Exchanged (lapIter k σ₀) x ↔ historyParity σ₀ hb k ⟨x, b⟩ = natParity (k + 1))
```
The stage certificate cast to `natParity` k: `cell_equation_arcs` (Certificate.lean:79), the origin label,
`exchanged_single_iff` (Lap.lean:167), `stageCertificate_eq_history` (History.lean:109).
### [F15] route_reduction
```lean
(∀ r s : Nat, r % 2 = 1 → s % 2 = 1 → r < s → BlankReturnDataEq r s →
    ¬ ((∀ x, changeMask (labelDiff r s) x → visitCount (lapIter (r + 3) blank) x = 0) ∧
      (∀ x, CompanionCell (lapIter (r + 3) blank) x → ¬ changeMask (labelDiff r s) x)) →
    ∀ (y : Cell) (a b : Side), changeMask (labelDiff r s) y →
    ((Node7Domain blank r y ∧ OnGamma (lapIter (r + 3) blank) ⟨y, a⟩) ∨
      ((∀ x, changeMask (labelDiff r s) x → visitCount (lapIter (r + 3) blank) x = 0) ∧
        Node11Domain blank r y ∧ AttachedArcs blank (r + 3) ⟨y, a⟩)) →
    b ≠ a → b ≠ (tiling (lapIter (r + 3) blank) y).mate a →
    ∀ (jr js : Nat) (wr ws : Cell) (tr ts : Side),
      LastContact blank r ⟨y, b⟩ jr → (tiling (lapIter r blank)).CurveConnected ⟨y, b⟩ ⟨wr, tr⟩ →
      GammaCells blank jr wr →
      LastContact blank s ⟨y, b⟩ js → (tiling (lapIter s blank)).CurveConnected ⟨y, b⟩ ⟨ws, ts⟩ →
      GammaCells blank js ws →
      contactValue blank jr wr tr = contactValue blank js ws ts) ↔ OddBlankReturnDataInjective
```
⇒: [P13], [F1], [F8] and `blankReturnDataEq_symm` (ReturnDataBridge.lean:76); ⇐: vacuous (injectivity gives r = s
against r < s).

## Audit part

Times UTC, 2026-11-13, from `date -u`. SP = /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/
1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad (one path, broken for width); A = SP/frontier; clock: A/clock.txt.
- **The orchestrating session's facts** (relayed in its brief; not this agent's work): branch created 11:59:01 GMT
  from d454abe8 and the record placed 11:59:46 GMT, before it read any source; baseline lists hashed 12:00:05
  (archives 583 lines, 064d64b5…; tracked 4,818 lines, 67844668…); by 12:01 the four fallback copies hash-equal to
  the originals; 12:01–12:22 reading, then the sealed sketch and the brief (nothing compiled); 12:17 two test runs of
  the conformance generator on the collision-paper statements, exit 0.
- **Preflight.** 12:22:54 brief (c1ca0320…) and commission (4b39a471…) hashes; both and `AGENTS.md` read (its
  `lake build` step is overridden by the commission); 12:23:14 toplevel, HEAD d454abe8, branch, unfiltered porcelain
  18 lines (17 author's + the record), 4,818 tracked, no upstream, 4 tags, 69 branches, nothing staged or modified;
  12:23:25 record abdf74f7…, 121 lines, 8,970 bytes, last 115 lines cmp-identical to the commission; Lean 4.34.1;
  baseline lists 583 OK, 4,818 OK; collision report 480 lines, 36,228 bytes, ab6800cc…; the two new paths absent.
- **The archive.** 12:23:43 originals copied (orch_probe_ext.lean by `cp` from the review directory),
  cmp-identical to the reviewer's copies; 12:23:58 prefix fact; 12:24:09–12:24:15 compiles of scratch copies: exit 0,
  15/19/4/6 axiom lines, no diagnostic, outputs cmp-identical to the reviewer's logs; 12:24:42 generated checks,
  compiled 12:24:51–12:24:52 (exit 0, 44 and 6); MANIFEST.md final 12:30:11 (167 lines, 76af64cd…); placed by one
  mkdir -p plus cp -R at 12:30:41; 12:30:52 `shasum -a 256 -c` inside it 14 OK, `diff -r` with the stage identical.
  15 files: MANIFEST.md, SHA256SUMS.txt (63b90a1b…), four .lean.txt, four .compile.txt, generated/ (5 files).
- **The append.** Draft 4 accepted 12:47:00 (49 lines, 4,640 bytes, 137db44c…); one `cat … >>`, alone in its
  command, between 12:47:00 and 12:47:16; 480 → 529 lines, 36,228 → 40,868 bytes, ab6800cc… → bebda04b…; the first
  36,228 bytes cmp-identical to the baseline blob, the tail to the scratch text; numstat 49 0. Item (d) rests on
  A/transcript_facts.py (bounded excerpts; three runs 12:33:09–12:34:06); citation check PASS on every draft; the
  generator on the appended report gives byte-identical files (12:47:25).
- **Scratch Lean** (`lake env lean` from the repository, files in A, NOT archived in the repository).
  frontier_checks.lean = own_q6.lean (first 803 lines, cmp before each run) + namespace FrontierHistory; final file
  1,458 lines, 79,124 bytes. Every axiom list within {`propext`, `Classical.choice`, `Quot.sound`}.

| file | start–end | exit | axiom lines | sha256 of the file run |
|---|---|---|---|---|
| frontier_checks.lean run 1 | 12:57:26–12:57:30 | 0, two warnings | 28 | 021384c7… |
| frontier_checks.lean run 2 | 12:58:08–12:58:12 | 0 | 28 | 50d941bf… |
| frontier_checks.lean run 3 | 13:00:28–13:00:32 | 0 | 30 | 5a0f7feb… (first pass) |
| frontier_checks.lean run 4 | 13:14:06–13:14:10 | 0 | 34 | d5ff416a… |
| frontier_checks.lean run 5 | 13:30:34–13:30:38 | 0 | 34 | fc6b7a25… (final) |
| conf_test/conf_fblocks.lean | 13:18:42–13:18:47 | 0 | 49 | 03a58a94… |
| conf_test/conf_fblocks2.lean | 13:30:39–13:30:40 | 0 | 49 | 04d971f4… |
| negative_controls.lean run 1 | 13:19:24–13:19:29 | 1 by design: 7 Type mismatch | 34 | f14a57d2… |
| negative_controls.lean run 2 | 13:31:02–13:31:04 | 1 by design: 7 Type mismatch | 34 | 41395ddc… |
| conf_final.lean (from this text) | 13:38:33–13:38:36 | 0 | 49 | 2b9d4098… |

Controls: [F8] with r + 5, [F1] without (H1) in branch 11, [F6] without (H1), [F9] swapped, [F11] with parity 1,
[F15] as →, [F2] with an extra conjunct — statement mismatches only. Other scratch files: own_analysis_v1.md
(9636ab8e…, read-only), reconciliation.md (b9164c8d…), f_blocks.md (01b4d9cc…), corrections_section.md,
transcript_facts.py (d21322a5…), tools/citation_check_frontier.py (4840f851…; adapted, the original copied beside it).
- **Failures, reruns, rejected drafts and corrections** (every flagged clock line, in order):
  - 12:29:08: MANIFEST draft 1: 7 lines over 120 characters (max 129); cells, path, shell lines fixed; clean 12:29:44.
  - 12:30:20: RULE DEVIATION (R1): the 12:30:11 command began with cd into A/archive_stage; scratch writes only.
  - 12:30:33: CORRECTION: the 12:30:20 line estimated that command's time; its own clock line is 12:30:11.
  - 12:33:09: transcript_facts.py rerun (run 2) after an extension (porcelain after the append; the late entry).
  - 12:33:55: transcript_facts.py rerun (run 3) after a second extension (the placing cp; the commit time).
  - 12:45:09: corrections draft 1 REJECTED: in (a), "does not" claimed non-implications that are not proved.
  - 12:45:41: corrections draft 2: 50 lines, at the upper bound of 30–50; one line trimmed (draft 3).
  - 12:46:21: corrections draft 3 REJECTED: (d) applied "each logged at once" to citation run 4 (no failure).
  - 12:57:43: frontier_checks run 1: exit 0 with two deprecation warnings (if_pos, if_neg); clean rerun 2.
  - 13:00:28: rerun (run 3) after adding survives_r3 and route_reduction: clean.
  - 13:11:33: rerun (run 4) after the reconciliation extension (four theorems, renumbered docstrings): clean.
  - 13:19:37: negative controls run 1: exit 1 BY DESIGN, exactly 7 Type mismatch (not a failure).
  - 13:23:42: CORRECTION before saving: reconciliation.md had an estimated time (13:03:2x), now 13:03:23.
  - 13:24:12: LATE ENTRY: MANIFEST wording edit; two pre-hash own_analysis edits; route_reduction and rewrite fixes.
  - 13:26:21: CORRECTION: the 12:32:04 line estimated the placed-archive check time; its own line is 12:30:52.
  - 13:28:16: TOOL REFUSAL: a Write of A/report_src.md was refused; nothing written; source as A/fh_doc_src.md.
  - 13:30:34: change before run 5: the s-side cut statement added to s_side and [F13]; run 5 clean.
  - 13:30:40: conformance test rerun (run 2) on the updated [F13] text: exit 0, 49 axiom lines.
  - 13:31:04: negative controls rerun (run 2) on the run-5 base: exit 1 by design, 7 Type mismatch.
  - 13:34:25: draft 1 too long (444 lines, limit 440); body trimmed (sections 1, 4, 5, A.9).
  - 13:35:11: change before draft 2: the trims, two more flag words (this line names them).
  - 13:35:28: citation check FAIL on draft 2: three unresolved spans, one non-canonical citation; fixed.
  - 13:37:17: draft 3 too long (441 lines; citation check PASS); failure items condensed to one line.
  - 13:38:06: review of draft 4: two edits (failure-item spacing; node-11 survival at s marked PAPER) -> draft 5.
  - 13:39:27: completeness review of final v1: the 13:38:06 edits added to this list (flag words extended); final v2.
- **Preservation** (13:25:48–13:26:02, before this report was placed; repeated before the commit): archives 583 OK;
  tracked 4,817 OK and one FAILED, `docs/m6_collision_paper_report.md` (append-only; prefix re-checked); no other
  repository file newer than the preflight; the record unchanged.

| clock (UTC) | events |
|---|---|
| 12:22–12:25 | brief and commission hashes, preflight, originals, prefix, archive compiles, generated checks |
| 12:25–12:31 | manifest drafts, staging, placement 12:30:41, placed check 12:30:52 |
| 12:31–12:48 | transcript script, reading, corrections drafts, append 12:47:00–12:47:16 |
| 12:48–13:03 | reading completed, first-pass Lean runs 1–3, first pass hashed and read-only 13:03:07 |
| 13:03–13:31 | sealed sketch 13:03:23, reconciliation, runs 4–5, conformance tests, controls, preservation |
| 13:31–13:40 | report drafts 1–5, citation checks, final conformance 13:38:33–13:38:36, completeness review 13:39:27 |
| afterwards | placement of this report, final checks and the one commit (times in the commit message and hand-back) |

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable
5.2 session.
