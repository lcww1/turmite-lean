# Blind paper pass — first contact and shadow breakdown inside a plateau (Phase 1)

Written by the Claude Opus 5.5 subagent, blind (the orchestrating session's note not seen), from the sources at the
baseline `52d93f1125c85f27e32f61ad458ce6b32f2f0d89`. Nothing was compiled, run or evaluated; no concrete stage was
calculated. Every statement marked **PAPER** is a paper deduction of this pass; "kernel-checked" is said only of a
declaration standing in the repository at the baseline (checked in earlier milestones, not re-checked now). Tags: a
text in backticks immediately before `[M2:path:n]` is verbatim from line n of path; before `[M2:path:n-m]`, from lines
n to m, each stripped of its indentation and joined by single spaces. Citation checking (script output
`cite_check_blind_out.txt`) is not proof verification. Five longer proofs are moved, verbatim, to the appendix; the
main text keeps the statements and the short arguments.

## 0. Verdict in brief

**B (narrow).** Under a hypothetical collision, the first-contact route yields an exact normal form of the event at
which the shadow stops, and conditional constraints in terms of its offset τ, but no contradiction and no exclusion
of a family of collisions beyond what earlier results already exclude: the one family it excludes on paper, j = i + 4,
was already excluded by an earlier scratch result (i + 6 ≤ j), which this pass re-derives.

Principal findings, all PAPER: (i) candidates A and B are true exactly as stated, for every field σ and every mask M;
(ii) for a *certified* pair — two fields related by a toggle and both carrying certificates with the same origin
label, as the actual returns i + k and j + k do while the shadow lasts — no mask cell can be doubly passed, so the
first geometric contact IS the first single-pass contact; the double-pass scenario of the commission's preamble is
algebraically harmless but does not occur before the first break; (iii) the shadow holds for every k ≤ τ and breaks
at τ + 1 (nothing is claimed beyond), with rotor discrepancy exactly S_τ, the visited sets agree through τ + 1, and the actual label difference
of the shifted pair stays δ through τ + 1; (iv) the support of δ is invisible to the laps i, …, i + τ − 1, its
components persist unchanged through T_{i+τ}, and at lap i + τ the origin curve touches them exactly at S_τ, each
such cell exchanged by exactly one of the two runs; (v) 3 ≤ τ, i + τ + 2 ≤ j, j + τ + 1 ≤ b_m (with parity
refinements); (vi) for k ≤ τ − 2 the shifted pair (i + k, j + k) has equal data exactly when M avoids the companion
cells of lap i + k + 1, and its data differ for τ − 2 ≤ k ≤ τ + 1. Determination on R remains open.

## 1. Setting, notation and the inherited facts used

Definitions used unchanged (commission section 3): σ_r = `lapIter r Parity.blank`, V_r = `visitedIter r Parity.blank
emptyVisited`, a_m = `firstReturn m`, b_m = `lastReturn m`, D_m = `footprint m`. In addition (notation of this pass
only, nothing new is defined in Lean): T_r = `tiling σ_r`; Γ_r = the half-edges p with `OnGamma σ_r p`;
c_r(x) = `visitCount σ_r x`; h_r = `historyParity Parity.blank blank_blockAligned r` (the actual label at return r).

**Standing hypothesis (H):** i % 2 = 1, j % 2 = 1, i < j and `BlankReturnDataEq i j`. Then δ = `labelDifference i j`,
`noncomputable def labelDifference (i j : Nat) : Labels :=` [M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:51]
with body `fun q => historyParity Parity.blank blank_blockAligned i q + historyParity Parity.blank blank_blockAligned j q` [M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:52],
and M = `def returnMask (i j : Nat) : Cell → Prop := changeMask (labelDifference i j)` [M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:55].
Further notation: δ_k = h_{i+k} + h_{j+k} (the actual label difference of the shifted pair); S_k = {x : M x ∧
c_{i+k}(x) = 1}; C_δ = the cells carrying a half-edge q with δ q = 1; supp δ = {q : δ q = 1}.

The definitions the local analysis needs:
- `noncomputable def lapSymbols (σ : SymbolField) : SymbolField :=` [M2:TurmiteLean/Parity/Lap.lean:84] `fun x => σ x + increment (visitCount σ x)` [M2:TurmiteLean/Parity/Lap.lean:85];
- `def increment (n : Nat) : Symbol := ⟨n % 4, Nat.mod_lt _ (by decide)⟩` [M2:TurmiteLean/Parity/Symbols.lean:43];
- `def flip0 (a : Symbol) : Symbol := if a.val % 2 = 0 then a + 1 else a + 3` [M2:TurmiteLean/Parity/ComponentToggle.lean:62];
- `noncomputable def toggleOn (σ : SymbolField) (T : Cell → Prop) : SymbolField :=` [M2:TurmiteLean/Parity/ComponentToggle.lean:81] `fun x => if T x then flip0 (σ x) else σ x` [M2:TurmiteLean/Parity/ComponentToggle.lean:82];
- `noncomputable def visitCount (σ : SymbolField) (x : Cell) : Nat :=` [M2:TurmiteLean/Parity/Lap.lean:70] `gammaIndicator σ ⟨x, (entryPair (oddColour x)).1⟩ + gammaIndicator σ ⟨x, (entryPair (oddColour x)).2⟩` [M2:TurmiteLean/Parity/Lap.lean:71], with `theorem visitCount_cases (σ : SymbolField) (x : Cell) : visitCount σ x = 0 ∨ visitCount σ x = 1 ∨ visitCount σ x = 2 := by` [M2:TurmiteLean/Parity/Lap.lean:79-80];
- `def rotorOf (a : Symbol) : Rotor := if a.val < 2 then .left else .right` [M2:TurmiteLean/Parity/Symbols.lean:34] and `def parity (a : Symbol) : Parity := ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩` [M2:TurmiteLean/Parity/Symbols.lean:31];
- `def tiling (σ : SymbolField) : Configuration := rotorConfiguration (fun c => rotorOf (σ c))` [M2:TurmiteLean/Parity/Symbols.lean:37], so a toggle changes no tile: `theorem tiling_toggleOn (σ : SymbolField) (T : Cell → Prop) : tiling (toggleOn σ T) = tiling σ := by` [M2:TurmiteLean/Parity/ComponentToggle.lean:105], and no visit count: `theorem visitCount_toggleOn (σ : SymbolField) (T : Cell → Prop) : visitCount (toggleOn σ T) = visitCount σ := by` [M2:TurmiteLean/Parity/ComponentToggle.lean:229].

The reviewed results the pass starts from (kernel-checked at the baseline):
- `theorem field_eq_toggle (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) : lapIter j Parity.blank = toggleOn (lapIter i Parity.blank) (returnMask i j) := by` [M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:66-67];
- the mask off the origin curves at the offsets 0, 1, 2: `∀ x : Cell, returnMask i j x → visitCount (lapIter i Parity.blank) x = 0 :=` [M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:74], `∀ x : Cell, returnMask i j x → visitCount (lapIter (i + 1) Parity.blank) x = 0 := by` [M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:79], `∀ x : Cell, returnMask i j x → visitCount (lapIter (i + 2) Parity.blank) x = 0 := by` [M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:94] (each under the hypotheses of (H) without the order);
- the one-lap commutation off Γ: `theorem lapSymbols_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0) :` [M2:TurmiteLean/Parity/ComponentToggle.lean:240] `lapSymbols (toggleOn σ T) = toggleOn (lapSymbols σ) T := by` [M2:TurmiteLean/Parity/ComponentToggle.lean:241];
- `theorem lapIter_succ' (k : Nat) (σ : SymbolField) : lapIter (k + 1) σ = lapSymbols (lapIter k σ) := by` [M2:TurmiteLean/Parity/Returns.lean:112] and `visitedIter (k + 1) σ V = lapVisited (lapIter k σ) (visitedIter k σ V) := by` [M2:TurmiteLean/Parity/Returns.lean:118], with `fun x => V x || decide (0 < visitCount σ x)` [M2:TurmiteLean/Parity/Lap.lean:89];
- the non-repetition of actual fields: `theorem blank_stage_field_injective : ∀ i j : Nat, lapIter i blank = lapIter j blank → i = j :=` [M2:TurmiteLean/Parity/ReturnSeparation.lean:61];
- the stage certificates and the label update: `noncomputable def stageCertificate (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) :` [M2:TurmiteLean/Parity/Returns.lean:174] `Certificate (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) (originIter i 0) :=` [M2:TurmiteLean/Parity/Returns.lean:175]; `theorem originIter_eq : ∀ (k : Nat) (o : Parity), originIter k o = o + natParity k` [M2:TurmiteLean/Parity/Transport.lean:87]; `(stageCertificate σ₀ hb (j + 1)).τ q = lapLabels (lapIter j σ₀) (stageCertificate σ₀ hb j).τ q := by` [M2:TurmiteLean/Parity/ContactParity.lean:127]; `fun p => τ p + gammaParity σ p` [M2:TurmiteLean/Parity/Lap.lean:103]; the labels are the actual history, `(stageCertificate σ₀ hb i).τ p =` [M2:TurmiteLean/Parity/History.lean:111] the counter parity that defines `historyParity` (`⟨(W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters p % 2, Nat.mod_lt _ (by decide)⟩` [M2:TurmiteLean/Parity/DecisionDomains.lean:271]);
- the certificate fields: `arc_constant : ∀ p, τ ((tiling σ).internal p) = τ p` [M2:TurmiteLean/Parity/Certificate.lean:38], `cell_equation : ∀ x, parity (σ x) = τ ⟨x, (entryPair (oddColour x)).1⟩ + τ ⟨x, (entryPair (oddColour x)).2⟩` [M2:TurmiteLean/Parity/Certificate.lean:39-40], `unvisited_zero : ∀ x, V x = false → ∀ s, τ ⟨x, s⟩ = 0` [M2:TurmiteLean/Parity/Certificate.lean:42], and on Γ, `theorem gamma_label {p : LatticeHalfEdge} (h : OnGamma σ p) : C.τ p = o :=` [M2:TurmiteLean/Parity/Propagation.lean:37];
- the plateau: `theorem plateau_correspondence (m i : Nat) (pos : 0 < m) (ipos : 0 < i) :` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:258], third conjunct `((firstReturn m ≤ i ∧ i ≤ lastReturn m) ↔ ∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ footprint m) :=` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:261-262]; the rank of (H) is derived from `theorem odd_collision_same_plateau (i j : Nat) (_iodd : i % 2 = 1) (_jodd : j % 2 = 1) (hne : i ≠ j)` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:383], which gives m with `∃ m : Nat, 1 ≤ m ∧ 0 < i ∧ 0 < j ∧ area llrr (T i) = m ∧ area llrr (T j) = m ∧` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:385] and `firstReturn m ≤ i ∧ i ≤ lastReturn m ∧ firstReturn m ≤ j ∧ j ≤ lastReturn m ∧` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:386]; nothing else about its geometry is assumed. `theorem lastReturn_even (m : Nat) : lastReturn m % 2 = 0 :=` [M2:TurmiteLean/Highways/PlateauSeparation/EndStrip.lean:67].

## 2. Commission section 4 — the exact local law

Fix any σ : SymbolField, any M : Cell → Prop and a cell x; put a = σ x and c = `visitCount σ x` ∈ {0, 1, 2}. Since
the toggle keeps visit counts, Y := `lapSymbols σ x` = a + c (increment c = c for c ≤ 2), X := `lapSymbols (toggleOn σ M) x` and
Z := `toggleOn (lapSymbols σ) M x`. Off M: X = Y = Z. On M: X = flip0 a + c and Z = flip0 (a + c). With
flip0 = (0 ↦ 1, 1 ↦ 0, 2 ↦ 3, 3 ↦ 2), the complete table on M (rotor L for 0, 1 and R for 2, 3):

| c | a = 0, 1, 2, 3: Y | X | Z | X vs Z | rotor X vs rotor Y | parity X vs parity Y |
|---|---|---|---|---|---|---|
| 0 | 0, 1, 2, 3 | 1, 0, 3, 2 | 1, 0, 3, 2 | X = Z | equal | differ |
| 1 | 1, 2, 3, 0 | 2, 1, 0, 3 | 0, 3, 2, 1 | X = Z + 2 | differ (R/L, L/R, L/R, R/L) | differ |
| 2 | 2, 3, 0, 1 | 3, 2, 1, 0 | 3, 2, 1, 0 | X = Z | equal | differ |

**L (PAPER, new; no hypothesis).** For every σ, M and x: X = Z + 2 if M x and c = 1, and X = Z otherwise (symbols
mod 4); the parities of X and Y differ exactly when M x; their rotors differ exactly when M x and c = 1. Proof: the
table, with `visitCount_toggleOn`; the parity column is also parity X = parity (flip0 a) + parity (increment c) =
parity Y + 1 on M (`theorem parity_add (a b : Symbol) : parity (a + b) = parity a + parity b := by` [M2:TurmiteLean/Parity/Symbols.lean:45], `theorem parity_flip0 (a : Symbol) : parity (flip0 a) = parity a + 1 := by` [M2:TurmiteLean/Parity/ComponentToggle.lean:69]).

**Candidate A — true exactly as stated, for every σ and M, with no further hypothesis (PAPER, new).**
`lapSymbols (toggleOn σ M) = toggleOn (lapSymbols σ) M ↔ ∀ x, M x → visitCount σ x ≠ 1`. (⇐) at a cell of M with
c ∈ {0, 2} the table's rows 0 and 2 give X = Z; off M, X = Z. (⇒) if M x and c = 1, X = Z + 2 ≠ Z at x. This
strengthens the inherited sufficient condition of `lapSymbols_toggleOn` (count 0) to the exact one (count ≠ 1).

**Candidate B — true exactly as stated (PAPER, new).**
`rotorOf (lapSymbols (toggleOn σ M) x) ≠ rotorOf (lapSymbols σ x) ↔ M x ∧ visitCount σ x = 1`. Off M the two
symbols are equal. On M: c = 0 gives rotor (flip0 a) = rotor a (`theorem rotorOf_flip0 (a : Symbol) : rotorOf (flip0 a) = rotorOf a := by` [M2:TurmiteLean/Parity/ComponentToggle.lean:65]); c = 2 gives both rotors switched, `theorem rotorOf_add_two (a : Symbol) : rotorOf (a + increment 2) = Tile.switchRotor (rotorOf a) := by` [M2:TurmiteLean/Parity/Symbols.lean:54-55]; c = 1:
`theorem rotorOf_add_one (a : Symbol) : rotorOf (a + increment 1) = if parity a = 1 then Tile.switchRotor (rotorOf a) else rotorOf a := by` [M2:TurmiteLean/Parity/Symbols.lean:58-60]
switches exactly one of rotor (a + 1) and rotor (flip0 a + 1), the parities of a and flip0 a being different.

**What a double pass does.** At a doubly passed mask cell the lap adds 2 in both fields and flip0 (a) + 2 =
flip0 (a + 2): the fixed-toggle relation is preserved there (row 2). The cell is exchanged in BOTH fields
(`theorem exchanged_iff (σ : SymbolField) (x : Cell) : Exchanged σ x ↔ (visitCount σ x = 1 ∧ parity (σ x) = 1) ∨ visitCount σ x = 2 := by` [M2:TurmiteLean/Parity/Lap.lean:153-154]),
so its tile switches in both (`tiling (lapSymbols σ) x = if Exchanged σ x then (tiling σ x).switch else tiling σ x := by` [M2:TurmiteLean/Parity/Lap.lean:133]):
the two tilings stay equal, but the common tiling, and with it the component structure at that cell, changes. A label
change δ′ whose change mask contains x cannot be constant along the arcs of both the old and the switched tile at x:
the two tiles join north to east and to west, and south to west and to east (`| .neSw, .north => .east | .neSw, .east => .north` [M2:TurmiteLean/TruchetTiles.lean:16], `| .neSw, .south => .west | .neSw, .west => .south` [M2:TurmiteLean/TruchetTiles.lean:17], `| .nwSe, .north => .west | .nwSe, .west => .north` [M2:TurmiteLean/TruchetTiles.lean:18], `| .nwSe, .south => .east | .nwSe, .east => .south` [M2:TurmiteLean/TruchetTiles.lean:19]),
so such a δ′ would be equal on all four sides and x would not be in its mask. After a double pass the mask is no longer
the change mask of any change constant along the arcs of the new tiling. §3.2 shows that for the actual pairs this
situation never arises before the first break.

## 3. Commission section 5 — a shadow stopped at the first single pass

### 3.1 The certified-pair lemma (PAPER, new; generic)

**CP.** Let C : Certificate σ V o and C′ : Certificate (toggleOn σ M) V′ o (same origin label o; V, V′ arbitrary),
and put ε := C.τ + C′.τ. Then (i) for every x, M x ↔ changeMask ε x; (ii) ε = 0 on Γ(σ); (iii) no cell of M is
doubly passed: M x → visitCount σ x ≠ 2; (iv) at a singly passed cell of M the entry side on Γ has ε = 0 and the other
entry side has ε = 1. Consequently, by A, for a certified pair the lap commutes with the toggle iff no cell of M lies
on Γ(σ) — the hypothesis of `lapSymbols_toggleOn` is then also necessary.

Proof: Appendix A.1.

### 3.2 The stopped shadow under (H) (PAPER, new unless marked)

**M ≠ ∅.** If no cell were in M, `toggleOn` would be the identity and `field_eq_toggle` would give σ_j = σ_i, hence
i = j by `blank_stage_field_injective`, against i < j.

**Existence of a single-pass contact before j (the interval parity count).** (Derivation: Appendix A.2.) Hence **every cell of M is singly passed an odd number of
times by the laps i, …, j − 1, and every other cell an even number of times**; double passes contribute 0 to this
count and enter only the mod-4 count, which the plateau-separation audit report records as earlier work:
`the counting constraints (departures ≡ 0 mod 4 off the mask, ≡ 1 or 3 on it, hence on the cells of laps i and i+1) are the earlier K6/K7 with the mask's zero sets` [M2:docs/m2_plateau_separation_audit_report.md:148].
No assumption that mask cells are reached is made: oddness forces it. As M ≠ ∅, the set
{k : ∃ x, M x ∧ c_{i+k}(x) = 1} is nonempty with an element below j − i; τ is its least element.

**The six proposed conclusions — all six hold as proposed.**
1. 3 ≤ τ: the three inherited zero-count theorems (offsets 0, 1, 2).
2. i + τ < j: the parity count. Strengthened in §4 to i + τ + 2 ≤ j.
3. σ_{j+k} = toggleOn σ_{i+k} M for every k ≤ τ: induction on k (invariant I(k) below).
4. `visitCount σ_{j+k} = visitCount σ_{i+k}` for every k ≤ τ: from 3 and `visitCount_toggleOn`.
5. V_{j+k} = V_{i+k} for every k ≤ τ + 1: induction (invariant J(k)), as in the inherited `visited_shadow_step`.
6. At offset τ + 1 the rotor discrepancy is exactly S_τ ≠ ∅: B at σ := σ_{i+τ}, with 3 at k = τ and `lapIter_succ'`.

**The symbolic induction.** Invariants, for the stated ranges of k:
I(k) (k ≤ τ): σ_{j+k} = toggleOn σ_{i+k} M;
J(k) (k ≤ τ + 1): V_{j+k} = V_{i+k};
D(k) (k ≤ τ + 1): δ_k = δ, i.e. h_{j+k} = h_{i+k} + δ at every half-edge.
Base: `field_eq_toggle`; the first conjunct of the data; δ_0 = δ by definition. Step from k to k + 1:
- I: for k < τ, minimality gives c_{i+k} ≠ 1 on M; A gives lapSymbols (toggleOn σ_{i+k} M) = toggleOn σ_{i+k+1} M,
  and `lapIter_succ'` at i + k and j + k gives I(k + 1).
- J: for k ≤ τ, I(k) and `visitCount_toggleOn` give equal visit counts; `lapVisited` reads only them; J(k + 1).
- D: for k ≤ τ, I(k) and `tiling_toggleOn` give T_{j+k} = T_{i+k}, so Γ_{j+k} = Γ_{i+k} (`OnGamma` is a property of
  the tiling: `def OnGamma (σ : SymbolField) (p : LatticeHalfEdge) : Prop := (tiling σ).CurveConnected axisEdge p` [M2:TurmiteLean/Parity/Lap.lean:27]);
  the label update adds the same `gammaParity` to both labels, so δ_{k+1} = δ_k.
No admissibility of δ at a later stage is used or inferred.

**First geometric contact = first single-pass contact (CP applied to the shifted pairs).** For k ≤ τ the pair
(σ_{i+k}, σ_{j+k}) is certified by the two stage certificates, whose origin labels `originIter (i+k) 0` and
`originIter (j+k) 0` are both natParity (i + k) (`originIter_eq`, i ≡ j mod 2). CP gives, for every k ≤ τ:
M = changeMask δ_k = changeMask δ (with D(k)); δ = 0 on Γ_{i+k}; no cell of M is doubly passed at offset k (this last also by H1 at i + k and j + k). With
minimality: **every cell of M has visit count 0 at every offset k < τ, and at offset τ the touched cells of M are
exactly S_τ, all singly passed.** So the two notions of first contact coincide for the actual pairs, and the
inherited `field_shadow_step` (count 0) would already carry I. The field-shadow breakdown is controlled by the single
pass (B): the relation holds at τ and fails at τ + 1 — first contact and failure are one lap apart.

**Invisibility of the support before τ, and persistence of its components (PAPER, new).** For k < τ, δ vanishes at
every half-edge of every cell of GammaCell σ_{i+k}: a doubly passed cell has all four sides on Γ_{i+k}; a singly
passed one is not in M (minimality), so δ = δ_k agrees on its two entry sides, is 0 on the Γ side, and is constant
along the arcs of T_{i+k} (both certificates are arc-constant for the common tiling). Hence C_δ meets no
GammaCell σ_{i+k} (k < τ): its cells have count 0, are not exchanged (`theorem not_exchanged_of_zero (σ : SymbolField) (x : Cell) (h : visitCount σ x = 0) : ¬ Exchanged σ x := by` [M2:TurmiteLean/Parity/Lap.lean:176]),
keep their tiles from T_i to T_{i+τ}, and their labels are unchanged from h_i to h_{i+τ} (no `gammaParity` term).
Because δ is preserved by `cross` and by the internal matching of each T_{i+k} (k ≤ τ), a T_{i+k}-component through a
δ = 1 half-edge stays inside C_δ, where the tiles are those of T_i: **the components of supp δ in T_i are components
of T_{i+k}, unchanged, for every k ≤ τ.** This is a separate proof of persistence for these components and for
these offsets only; nothing is claimed for other components or for offsets beyond τ.

**The event at lap i + τ (PAPER, new).** GammaCell σ_{i+τ} ∩ C_δ = S_τ: a doubly passed cell has all four sides on
Γ_{i+τ}, where δ = 0 (CP (ii)), so a cell of Γ_{i+τ} carrying a δ = 1 half-edge is singly passed; its Γ arc has
δ = 0, so its other arc has δ = 1 and the cell is in M. For x ∈ S_τ the other arc lies on an original component K_x of
supp δ (a component of T_i). Exactly one of the two laps exchanges x (`theorem exchanged_single_iff (σ : SymbolField) (x : Cell) (h : visitCount σ x = 1) : Exchanged σ x ↔ parity (σ x) = 1 := by` [M2:TurmiteLean/Parity/Lap.lean:167-168],
parities differing on M); by the flip law (`Exchanged σ x ↔ C.τ ⟨x, (entryPair (oddColour x)).2⟩ = o + 1 := by` [M2:TurmiteLean/Parity/Propagation.lean:53] and its mirror form) and the invariance of the labels on
K_x before τ, **the run from i exchanges x iff h_i(K_x) = natParity τ, the run from j iff h_j(K_x) = natParity τ**
(i odd, so natParity (i + τ + 1) = natParity τ). In the exchanging run x is an attachment site and K_x a companion of
that lap; the companions attached at sites outside M are common to the two runs and carry δ = 0. By the one-lap
confinement each next origin curve lies in Γ_{i+τ}, the common companions, and the K_x of its own exchanged sites.

**What is kept apart.** The fixed mask M (a set of cells) is distinct from (1) its original component representation:
M is the set of cells with exactly one arc in supp δ, supp δ a union of components of T_i (cells with both arcs in
supp δ are not in M); (2) later curve components: only the components of supp δ are shown to persist, through T_{i+τ}
only; (3) later actual label differences: δ_k = δ is proved for k ≤ τ + 1 only. Admissibility of δ at stage i + k
would also need δ = 0 on the companion cells of lap i + k + 1; that clause is not derived (see §5.3).

## 4. Commission section 6 — the plateau boundary

**Bound (PAPER, new): j + τ + 1 ≤ b_m.** Take m from `odd_collision_same_plateau` (1 ≤ m, a_m ≤ i, j ≤ b_m).
Proof: Appendix A.3 (the visited-set shadow at q = b_m + 1 − j against both directions of the third conjunct of
the plateau correspondence).

**Parity refinement.** b_m − j is odd (b_m even, j odd), so b_m − j ≥ τ + 1 + [τ odd]. With τ ≥ 3 this is j + 5 ≤ b_m
for τ ∈ {3, 4} — the existing `collision_margin_odd` — and says more exactly when **τ ≥ 5** (j + 7 ≤ b_m or more).

**The lower side, sharpened (PAPER, new): i + τ + 2 ≤ j.** Proof: Appendix A.4 (the label count: every half-edge of supp δ lies on an odd number of the
curves Γ_{i+τ+1}, …, Γ_{j−1}). With j − i even: j − i ≥ τ + 2 + [τ odd] ≥ 6.
So the first single pass is localised at least two laps before the lower segment reaches the original upper return
(i + τ ≤ j − 2), and at least one lap before the upper segment reaches the plateau boundary (j + τ ≤ b_m − 1). Together: b_m − i ≥ 2τ + 3 + 2[τ odd] ≥ 11, hence
b_m − a_m ≥ 11. Against the earlier results — the paper bound `K10′: so equal records force k ≥ i + 3 and j ≥ i + 4.` [M2:docs/m2_plateau_separation_audit_report.md:138],
the corollary `(E3) a run containing a collision has b_m − a_m ≥ 9` [M2:docs/m2_plateau_separation_audit_report.md:83]
and the remark `i + 6 ≤ j by the earlier scratch result` [M2:docs/m2_plateau_separation_audit_report.md:87] — this
re-derives the scratch bound on paper, strengthens E3 to 11, and excludes on paper the collisions with j = i + 4.

**What this is not.** τ is defined by the hypothetical collision through visit counts at offsets beyond the record's
horizon; nothing computes it from permitted data. The bounds are conditional (they hold for every collision, with its
own τ) and give no uniform bound on τ beyond τ ≤ min(j − i − 2, b_m − j − 1). They are not a contradiction.

## 5. Commission section 7 — does the first single pass give a new reachability obstruction?

### 5.1 The exact first-break event (summary of §3)
For a collision (H) with first single pass τ: 3 ≤ τ, i + τ + 2 ≤ j, j + τ + 1 ≤ b_m; laps i, …, i + τ − 1 touch no
cell of C_δ (in particular none of M); the components of supp δ persist unchanged through T_{i+τ}, with constant
labels; lap i + τ passes the cells of S_τ = GammaCell σ_{i+τ} ∩ C_δ once each, on their δ = 0 arc, and exactly one of
the two runs exchanges each of them; at offset τ + 1 the rotor fields differ exactly on S_τ, the parities differ
exactly on M, the visited sets agree and the label difference is still δ.

### 5.2 The tools of the commission, applied
- Actual-history interval identities: the parity count (existence, i + τ < j) and the label count (i + τ + 2 ≤ j;
  every half-edge of supp δ is crossed an odd number of times by laps i + τ + 1, …, j − 1).
- The common finite visited plateau: V_r = D_m for a_m ≤ r ≤ b_m, so all laps of the window stay in D_m; with the
  visited-set shadow, j + τ + 1 ≤ b_m.
- The original admissible change and its zero sets: they give τ ≥ 3 (the record's horizon), and CP extends the
  vanishing on origin-curve cells from the offsets 0, 1 to every offset below τ; the companion clause has no extension
  (§5.3).
- Reflection and mirror line: by the classification's fourth conjunct,
  `(∀ q, MeetsLine (tiling (lapIter i blank)) q → historyParity blank blank_blockAligned i q + historyParity blank blank_blockAligned j q = 0) ∧` [M2:TurmiteLean/Parity/ReflectionReturns.lean:174-175],
  `MeetsLine (tiling σ_i) q` fails at every half-edge q of every K_x (δ q = 1 there). No further restriction was
  derived from symmetry (the symmetry of S_τ itself was not checked).
- Confinement and exchange: as in §3.2 — the two next origin curves differ only through the K_x of the cells each run
  exchanges; nothing excludes either configuration.

### 5.3 The shifted pairs: (a) to (d) kept apart
The consequence analysed in depth is the effect of the break on the data of the shifted pairs: it is the only one
that bears on equality of permitted data.

**Shifted-data criterion (PAPER, new).** For k ≤ τ − 2, `BlankReturnDataEq (i + k) (j + k)` holds iff M meets no
companion cell of lap i + k + 1 (equivalently, as the mask is untouched at offsets k and k + 1, iff M avoids the
shifted domain `def K2 (i : Nat) (x : Cell) : Prop := GammaCells σ₀ i x ∨ GammaCells σ₀ (i + 1) x ∨ PiDomain σ₀ i x` [M2:TurmiteLean/Parity/DecisionDomains.lean:68] at i + k).
Proof: Appendix A.5.
**The data of the shifted pair differ for τ − 2 ≤ k ≤ τ + 1:** at k = τ − 2 because S_τ lies in the companion cells of
lap i + τ − 1 (`GammaCell σ x ∨ CompanionCell σ x := by` [M2:TurmiteLean/Parity/Companions.lean:118] at σ_{i+τ−1}, the mask being off Γ_{i+τ−1}) — the π fields differ;
at k = τ − 1 the F1 fields differ and at k = τ the F0 fields differ (exactly one run exchanges each cell of S_τ;
`Exchanged σ' = Exchanged σ :=` [M2:TurmiteLean/Parity/ChangeClassification.lean:121], `Exchanged (lapSymbols σ') = Exchanged (lapSymbols σ) :=` [M2:TurmiteLean/Parity/ChangeClassification.lean:126]); at k = τ + 1 the rotor fields differ.

Hence: (a) the cells of S_τ become observable in later records — the π field at i + τ − 2, F1 at i + τ − 1, F0 at
i + τ; (b) they do not belong to the original record's effective parity domain: M avoids the cells of Γ_i and Γ_{i+1}
(zero counts) and the companion cells of lap i + 1 (`∀ x : Cell, CompanionCell (lapIter (i + 1) Parity.blank) x → ¬ returnMask i j x := by` [M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:86]), whose union is K2_i
(`K2 σ₀ i x ↔ GammaCells σ₀ i x ∨ GammaCells σ₀ (i + 1) x ∨ AttachedCells σ₀ (i + 1) x := by` [M2:TurmiteLean/Parity/DecisionDomains.lean:72]); (c) the
later pair (i + τ + 1, j + τ + 1) has different rotor fields; (d) the original pair's data are equal by hypothesis,
and nothing above contradicts that. (a) does not give (b), and (a), (c) at shifted times do not contradict equality
at (i, j).

**A terminal normal form (PAPER, new).** By the criterion at k = 2, (i + 2, j + 2) is again an odd collision iff
τ ≥ 4 and M meets no companion cell of lap i + 3; its mask is again M and its first single pass is τ − 2. As τ ≥ 3 for
every collision, sliding stops after at most ⌊(τ − 3)/2⌋ steps, at a collision (i*, j*) whose mask meets the companion cells
of lap i* + 2 (case τ* = 3, by confinement) or of lap i* + 3 — one or two laps beyond the companions of lap i* + 1,
which its record covers. This is derived, not assumed; it is a normal form, not an obstruction.

None of the seven assumptions that commission section 7 excludes is made: equality of shifted records is
characterised, not assumed; sliding appears only as a derived case; intermediate rotor fields are shown equal only
through τ; double passes are excluded by CP, not assumed absent; persistence is proved only for the components of
supp δ through τ; first contact is shown to exist, not to be forbidden; no certified alternative is claimed reachable.

### 5.4 Equivalences, not progress
- For k ≤ τ − 2, "M meets K2_{i+k}" is equivalent to the record inequality at (i + k, j + k): the shifted form of the
  earlier first unsupported implication.
- Any statement "τ ≥ j − i − 1" (or "τ ≥ b_m − j") for every odd pair i < j with equal data contradicts
  i + τ + 2 ≤ j (or j + τ + 1 ≤ b_m) and is therefore equivalent to `def OddBlankReturnDataInjective : Prop :=` [M2:TurmiteLean/Parity/ReturnDataInjectivity.lean:47],
  hence to `theorem determinedByData_iff_oddBlankReturnDataInjective : DeterminedByData ↔ OddBlankReturnDataInjective :=` [M2:TurmiteLean/Parity/ReturnDataInjectivity.lean:110]. "First contact is forbidden" is the same statement.
- "The terminal collision's mask cannot meet the companion cells of laps i + 2 or i + 3" is likewise equivalent to
  determination.

### 5.5 Answer
The first-break event, in the exact form of §5.1, is not excluded by any of the constraints examined: interval
identities, the common visited plateau, the original change with its zero sets, the mirror-line vanishing, confinement
and the exchange rule. What they force is the normal form itself (no double pass, invisibility and persistence of the
support before τ, the shifted-data criterion, the terminal normal form) and the conditional bounds of §4; none of
these is a contradiction. This does not mean that an actual collision exists, nor that no future dynamical argument
excludes one.

**First unsupported implication that remains.** From the first-break event — M first met by an origin curve at lap
i + τ (3 ≤ τ ≤ j − i − 2), or, after sliding to a terminal collision (i*, j*), its mask meeting a companion of lap
i* + 2 or i* + 3 — to a difference of the data at the original pair, i.e. to M meeting K2_i. Neither the reviewed
results nor the deductions of this pass transport information from the laps i + 2, …, j − 1 back to the stage at i.

## 6. Principal claims

| claim | hypotheses | status | dependencies | adds information about actual reachability? |
|---|---|---|---|---|
| L, A, B (§2) | any σ, M, x | PAPER new | lapSymbols, toggleOn, flip0, increment, visitCount_toggleOn, visitCount_cases, rotorOf_flip0, rotorOf_add_one/two, parity_add, parity_flip0 | no (generic algebra) |
| CP (§3.1) | certificates of σ and toggleOn σ M with one origin label ((iii): H1 for both suffices) | PAPER new | Certificate fields, gamma_label, onGamma_toggleOn, parity_toggleOn, changeMask_iff, visitCount_two_iff, visitCount_one_iff, H1 | no (generic algebra) |
| M ≠ ∅; parity count; τ exists, i + τ < j | (H) | PAPER new (lap form of the earlier K6/K7) | field_eq_toggle, blank_stage_field_injective, lapIter_succ', lapSymbols, parity_add, parity_increment_one/two, add_increment_zero, parity_toggleOn | no: a conditional description of any collision; excludes none |
| the six conclusions; I, J, D | (H) | PAPER new (3 ≤ τ from inherited theorems) | the above, A, B, returnMask_visitCount_zero/one_zero/two_zero, visitCount_toggleOn, visitedIter_succ', lapVisited, stageCertificate, stageCertificate_succ_τ, stageCertificate_eq_history, historyParity, lapLabels, gammaParity, tiling_toggleOn | no: a conditional description of any collision; excludes none |
| first contact single; invisibility; persistence; event at τ | (H) | PAPER new | CP, stageH1, I, D, originIter_eq, not_exchanged_of_zero, tiling_lap, exchanged_single_iff, flip laws, Certificate.constant_on_connected | no: a conditional description of any collision; excludes none |
| j + τ + 1 ≤ b_m; i + τ + 2 ≤ j; b_m − a_m ≥ 11 | (H) | PAPER new (re-derives the earlier scratch i + 6 ≤ j) | odd_collision_same_plateau, plateau_correspondence, firstReturn, lastReturn_even, J, D, the label count | yes, narrowly: excludes collisions with j = i + 4 (already excluded by the earlier scratch result) |
| shifted-data criterion; terminal normal form | (H) | PAPER new | stageRecord_toggleOn, parity_eq_on_piDom, stageRecord_piDom_of, exchanged_eq_of_record, exchanged_lap_eq_of_record, gammaCell_lap_confined, returnMask_not_companion, K2, K2_iff | no: a conditional description of any collision; excludes none |

Inherited and used as kernel-checked: every declaration cited in §1 and in the dependency column. Earlier paper
deductions and scratch results referred to (not re-proved here): K10′ (j ≥ i + 4), E3, K6/K7 and the scratch bound
i + 6 ≤ j, as the plateau-separation audit report describes them.

## 7. Verdict, what remains open, and the next Lean statement

**Verdict: B (narrow).** An exact normal form of the first-break event and conditional constraints in τ are obtained;
no family of collisions is excluded beyond what earlier results exclude (j = i + 4 is excluded on paper here, as the
earlier scratch result already did). **Determination on R remains open**; nothing here closes it. Infinitely many
isolated odd returns (already proved) does not establish universal isolation.

**What remains open.** Whether any collision exists; whether the mask of a (terminal) collision can meet the
companions of lap i + 2 or i + 3 while avoiding K2_i; any control of the laps i + τ + 1, …, j − 1; the odd pairs of a
plateau that Theorem E leaves; a way to determine τ from permitted data; reachability of any certified alternative.

**The smallest suitable next Lean statement** (not implemented, not compiled). The local law and the certified-pair
lemma, both generic, and the stopped shadow built on them:

```
theorem lapSymbols_toggleOn_iff (σ : SymbolField) (T : Cell → Prop) :
    lapSymbols (toggleOn σ T) = toggleOn (lapSymbols σ) T ↔ ∀ x, T x → visitCount σ x ≠ 1

theorem rotorOf_lap_toggleOn_ne_iff (σ : SymbolField) (T : Cell → Prop) (x : Cell) :
    rotorOf (lapSymbols (toggleOn σ T) x) ≠ rotorOf (lapSymbols σ x) ↔ T x ∧ visitCount σ x = 1

theorem toggle_mask_not_doubly_passed (σ : SymbolField) (T : Cell → Prop) (h : H1 σ)
    (h' : H1 (toggleOn σ T)) (x : Cell) (hx : T x) : visitCount σ x ≠ 2

theorem first_single_pass_shadow (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (h : BlankReturnDataEq i j) :
    ∃ τ : Nat, 3 ≤ τ ∧ i + τ < j ∧
      (∀ k, k < τ → ∀ x, returnMask i j x → visitCount (lapIter (i + k) Parity.blank) x = 0) ∧
      (∃ x, returnMask i j x ∧ visitCount (lapIter (i + τ) Parity.blank) x = 1) ∧
      (∀ k, k ≤ τ → lapIter (j + k) Parity.blank = toggleOn (lapIter (i + k) Parity.blank) (returnMask i j)) ∧
      (∀ k, k ≤ τ + 1 → visitedIter (j + k) Parity.blank emptyVisited =
        visitedIter (i + k) Parity.blank emptyVisited) ∧
      (∀ x, rotorOf (lapIter (j + (τ + 1)) Parity.blank x) ≠ rotorOf (lapIter (i + (τ + 1)) Parity.blank x) ↔
        returnMask i j x ∧ visitCount (lapIter (i + τ) Parity.blank) x = 1)
```

Dependency outline: the first two from the definitions (`lapSymbols`, `toggleOn`, `flip0`, `increment`) by the
four-symbol, three-count table of §2, with `visitCount_toggleOn` and `visitCount_cases`; the third from `H1`, `visitCount_toggleOn` and
`parity_toggleOn`; the fourth from `field_eq_toggle`, the three `returnMask_visitCount_*` theorems,
`blank_stage_field_injective`, the parity count (`lapIter_succ'`, `parity_add`, `parity_increment_one`,
`parity_increment_two`, `add_increment_zero`, `parity_toggleOn`), `Nat.find` for τ, the first two lemmas, the third
with `stageH1` at i + k and j + k for the zero counts before τ, and `visitedIter_succ'`.
A second step would add i + τ + 2 ≤ j (with `stageCertificate_succ_τ`, `stageCertificate_eq_history`) and
j + τ + 1 ≤ b_m (with `odd_collision_same_plateau`, `plateau_correspondence`).

## 8. Not checked

- Not read: the six closed Replay modules (by rule); `NonRepetition.lean` (M ≠ ∅ uses `blank_stage_field_injective`,
  whose proof I read, but not `core_state_no_repeat`); `Realisation.lean` (only its line defining H1, seen through a search); `Reflection.lean`, `ReflectionLap.lean`,
  `AxisIncidence.lean`, `AxisZero.lean`, `MirrorPartition.lean` (the definition of `MeetsLine` was not read; only the
  classification's fourth conjunct is used); `CertificateUniqueness.lean`; `ContactPersistence.lean`; `Anchors.lean`;
  `LapPreservation.lean`; lines 131–244 of `Highways/Plateau/Geometry.lean` (the lemmas behind
  `plateau_correspondence`); lines 1–95 and 206–365 of `ChangeClassification.lean`; the rest of `DecisionDomains.lean`
  (in particular `parity_recovered`, which this pass does not use); `Certificate.lean` after line 80;
  `Propagation.lean` after line 100; `TilingConnectivity.lean` beyond line 5; the `CurveConnected` constructors
  (used through `Certificate.constant_on_connected`).
- Resting on a statement whose proof, or whose dependencies' proofs, I did not read: `plateau_correspondence`;
  `odd_collision_same_plateau` (its proof read, the area lemmas behind `equal_visited_same_plateau` not);
  `blank_stage_field_injective` (through `core_state_no_repeat`); `stageCertificate_eq_history` (through
  `W_returnTime_counters`); `K2_iff` (statement and first lines of the proof read).
- Relied on the plateau-separation audit report (a report, not a source) for the earlier results K10′, E3, K6/K7 and
  the scratch bound i + 6 ≤ j; none of them was re-derived from its own sources, and the comparisons of §4 and §6 rest
  on that report's wording.
- Docstrings relied on: the description of companions in `Companions.lean` (the definitions themselves were read);
  none of the deductions depends on a docstring alone.
- The local table of §2 and every proof of §3–§5 are paper arguments of this pass; none has been kernel-checked.

## Appendix — proofs moved verbatim from the main text

**A.1 Proof of CP (§3.1).** Proof. (i) The two cell equations with `theorem parity_toggleOn (σ : SymbolField) (T : Cell → Prop) (x : Cell) : parity (toggleOn σ T x) = parity (σ x) + (if T x then 1 else 0) := by` [M2:TurmiteLean/Parity/ComponentToggle.lean:98-99]
give [M x] = ε(e₁) + ε(e₂) on the two entry sides, i.e. `changeMask δ x ↔ δ ⟨x, (entryPair (oddColour x)).1⟩ + δ ⟨x, (entryPair (oddColour x)).2⟩ = 1 :=` [M2:TurmiteLean/Parity/AdmissibleChange.lean:90] at δ := ε.
(ii) Γ(toggleOn σ M) = Γ(σ) (`theorem onGamma_toggleOn (σ : SymbolField) (T : Cell → Prop) : OnGamma (toggleOn σ T) = OnGamma σ := by` [M2:TurmiteLean/Parity/ComponentToggle.lean:217]) and `gamma_label` gives o for both labels there.
(iii) `theorem visitCount_two_iff (σ : SymbolField) (x : Cell) : visitCount σ x = 2 ↔ ∀ s, OnGamma σ ⟨x, s⟩ := by` [M2:TurmiteLean/Parity/Lap.lean:200-201]: both entry sides lie on Γ, ε vanishes on both, so ¬ changeMask ε x, hence ¬ M x by (i). Item (iii) needs
neither certificate in full: `def H1 (σ : SymbolField) : Prop := ∀ x, visitCount σ x = 2 → parity (σ x) = 0` [M2:TurmiteLean/Parity/Realisation.lean:36]
for σ and for toggleOn σ M already excludes it, the visit counts being equal and the parities different on M; every
actual return field satisfies it, `theorem stageH1 (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) : H1 (lapIter i σ₀) :=` [M2:TurmiteLean/Parity/Returns.lean:179].
(iv) `theorem visitCount_one_iff (σ : SymbolField) (x : Cell) :` [M2:TurmiteLean/Parity/Lap.lean:221]: exactly one entry side is on Γ, where ε = 0 by (ii); M x gives ε different at the other.

**A.2 The interval parity count (§3.2).** By `lapIter_succ'` and the definition
of `lapSymbols`, σ_{i+n} x = σ_i x + Σ_{k<n} increment (c_{i+k}(x)), so by `parity_add`,
`theorem parity_increment_one : parity (increment 1) = 1 := by decide` [M2:TurmiteLean/Parity/Symbols.lean:51],
`theorem parity_increment_two : parity (increment 2) = 0 := by decide` [M2:TurmiteLean/Parity/Symbols.lean:52] and
`theorem add_increment_zero (a : Symbol) : a + increment 0 = a := by` [M2:TurmiteLean/Parity/Symbols.lean:48]:
parity (σ_{i+n} x) = parity (σ_i x) + #{k < n : c_{i+k}(x) = 1} (mod 2). At n = j − i, `field_eq_toggle` and
`parity_toggleOn` make the left side parity (σ_i x) + [M x].

**A.3 Proof of j + τ + 1 ≤ b_m (§4).** Suppose q := b_m + 1 − j ≤ τ + 1. Then 1 ≤ q (from j ≤ b_m; the natural subtraction is exact) and j + q = b_m + 1.
Positivity: i ≥ a_m = tour (H4 m) + 1 ≥ 1, so i + q and j + q are positive. Membership of i + q:
a_m ≤ i ≤ i + q, and i + q = i + b_m + 1 − j ≤ b_m because i + 1 ≤ j. Forward direction of the third conjunct at
i + q: D_m presents V_{i+q}. J(q) (q ≤ τ + 1): V_{j+q} = V_{i+q}, so D_m presents V_{j+q}. Backward direction at
j + q: j + q ≤ b_m, against j + q = b_m + 1. Hence q ≥ τ + 2, i.e. j + τ + 1 ≤ b_m.

**A.4 Proof of i + τ + 2 ≤ j (§4).** From the label update, h_j = h_i + Σ_{k<j−i} gammaParity
σ_{i+k} at every half-edge, so δ(q) is the parity of the number of laps i, …, j − 1 whose origin curve contains q.
δ vanishes on Γ_{i+k} for k ≤ τ (§3.2) and supp δ ≠ ∅ (M ≠ ∅), so every half-edge of supp δ lies on an odd number of
the curves Γ_{i+τ+1}, …, Γ_{j−1}: in particular j − 1 ≥ i + τ + 1.

**A.5 Proof of the shifted-data criterion (§5.3).** (⇐) `theorem stageRecord_toggleOn (σ : SymbolField) (T : Cell → Prop) (V : Cell → Bool)` [M2:TurmiteLean/Parity/ComponentToggle.lean:316] with its three hypotheses (count 0 at k and k + 1; the companion clause), I(k), J(k).
(⇒) `theorem parity_eq_on_piDom (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)) (hrec : stageRecord σ V = stageRecord σ' V)` [M2:TurmiteLean/Parity/ChangeClassification.lean:163], at a companion cell of M off both origin curves, against the parity flip on M.
