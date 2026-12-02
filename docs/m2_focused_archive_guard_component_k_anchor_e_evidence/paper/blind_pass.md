# Blind pass P1 — component K and anchor E (M2, base commit b6363a65)

Written by the Opus 5.5 subagent for Phase P1 of the commission's part 2, blind: the orchestrating session's note was
neither seen nor sought. Source reading and symbolic reasoning only (`The paper phase is source reading and symbolic reasoning only.`[C:45]):
no Lean, no Lake, no evaluation, no simulation.

Status words. KT: an inherited kernel-checked theorem or definition, its statement read at the cited line ("proof
read" where I also read the proof). EP: an earlier paper deduction, report line cited. NP: a new paper deduction of
this pass, not kernel-checked, numbered as in blind_claims.txt. OPEN: not derived. A paper deduction is never called
proved here. Every backticked string is a verbatim quotation followed by its tag; formulas of mine carry no
backticks. Throughout σ₀ = Parity.blank and hb = blank_blockAligned. "Under (H)" means under all hypotheses of §1.1 at
once; if they are inconsistent (the question at issue) such statements hold vacuously, and nothing here asserts
their consistency.

## 1. Setting

### 1.1 The hypotheses, and nothing else

`Work at a terminal pair of ordered odd blank LLRR returns u < v with BlankReturnDataEq u v, FirstSinglePass u v ρ and failure of the immediate +2 slide.`[C:25]
So (H) consists of: u % 2 = 1, v % 2 = 1, u < v, BlankReturnDataEq u v, FirstSinglePass u v ρ and
¬ BlankReturnDataEq (u + 2) (v + 2).

No predecessor is assumed. KT `theorem terminal_sliding (i j : Nat)`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:187]
reaches such a pair from any ordered odd collision, with `n = 0 permitted`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:21],
so the pair may be the starting collision (`terminal_sliding allows this pair to be the starting collision. Use only premises valid at that pair.`[C:25]).
Nothing below uses (u − 2, v − 2). The chain of terminal_sliding enters only in §4, to say which collisions an
exclusion would reach, through its invariance of δ (`labelDifference (i + 2 * r) (j + 2 * r) = labelDifference i j ∧`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:192])
and its offsets (`least offset τ_r with τ_r + 2r = τ`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:23]).

Two KT consequences of (H). First, ρ ≥ 3: `(hτ : FirstSinglePass i j τ) : 3 ≤ τ := by`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:169].
Second, u < v serves only to supply some ρ: `(h : BlankReturnDataEq i j) : ∃ τ, FirstSinglePass i j τ ∧ i + τ < j := by`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:140]
(EP `The order u < v enters only through firstSinglePass_exists`[M2:docs/m2_verifier_repair_terminal_contact_report.md:118]);
with ρ given, F3 is order-free: `theorem two_step_slide_fails_iff (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:64].

### 1.2 Notation (the commission's)

- σ_r = lapIter r σ₀ (`noncomputable def lapIter : Nat → SymbolField → SymbolField`[M2:TurmiteLean/Parity/Transport.lean:57]),
  and lapSymbols σ_r = σ_{r+1} (`theorem lapIter_succ' (k : Nat) (σ : SymbolField) : lapIter (k + 1) σ = lapSymbols (lapIter k σ) := by`[M2:TurmiteLean/Parity/Returns.lean:112]).
- T_r = tiling σ_r, a function of the rotors alone: `def tiling (σ : SymbolField) : Configuration := rotorConfiguration (fun c => rotorOf (σ c))`[M2:TurmiteLean/Parity/Symbols.lean:37].
- Γ_r, the origin curve of T_r, a function of T_r alone: `def OnGamma (σ : SymbolField) (p : LatticeHalfEdge) : Prop := (tiling σ).CurveConnected axisEdge p`[M2:TurmiteLean/Parity/Lap.lean:27].
- h_r = historyParity σ₀ hb r, the actual crossing count mod 2: `(W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters p % 2`[M2:TurmiteLean/Parity/DecisionDomains.lean:271].
- δ = labelDifference u v (`noncomputable def labelDifference (i j : Nat) : Labels :=`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:51]);
  it unfolds to h_u + h_v, as a KT proof displays (proof read): `show historyParity Parity.blank blank_blockAligned (i + k) p +`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:245].
- M = returnMask u v: `def returnMask (i j : Nat) : Cell → Prop := changeMask (labelDifference i j)`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:55],
  with `δ ⟨x, (entryPair (oddColour x)).1⟩ ≠ δ ⟨x, (entryPair (oddColour x)).2⟩`[M2:TurmiteLean/Parity/AdmissibleChange.lean:79],
  in its docstring's words, `the cells whose two entry sides (one per arc) carry different changes.`[M2:TurmiteLean/Parity/AdmissibleChange.lean:77]
- Companions. A site: `visitCount σ x = 1 ∧ Exchanged σ x ∧ ¬ OnGamma σ ⟨x, u⟩`[M2:TurmiteLean/Parity/Companions.lean:31],
  with `def Exchanged (σ : SymbolField) (x : Cell) : Prop := rotorOf (lapSymbols σ x) ≠ rotorOf (σ x)`[M2:TurmiteLean/Parity/Lap.lean:92];
  a companion half-edge: `∃ x u, AttachedAt σ x u ∧ (tiling σ).CurveConnected ⟨x, u⟩ p`[M2:TurmiteLean/Parity/Companions.lean:35],
  i.e. connected to a site's other arc in the attaching lap's own tiling T_r. "Lap-r companion" means OnCompanion σ_r;
  a half-edge is on a "common" companion at offset k when OnCompanion σ_{u+k} and OnCompanion σ_{v+k} both hold there.

### 1.3 The equal base data, unfolded

`def BlankReturnDataEq (i j : Nat) : Prop :=`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:57]
- (V) visited sets: `visitedIter i blank emptyVisited = visitedIter j blank emptyVisited ∧`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:58]
- (Rot) rotor fields: `(∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) ∧`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:59]
- (Rec) stored records: `stageRecord (lapIter i blank) (visitedIter i blank emptyVisited) =`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:60]
  the record at j, where `noncomputable def stageRecord (σ : SymbolField) (V : Cell → Bool) : StoredArcState where`[M2:TurmiteLean/Parity/StageRecord.lean:35]
  has the ten fields `arcs0 := arcsOf (tiling σ) (OnGamma σ)`[M2:TurmiteLean/Parity/StageRecord.lean:36],
  `c0 := visitCount σ`[M2:TurmiteLean/Parity/StageRecord.lean:37], `F0 := Exchanged σ`[M2:TurmiteLean/Parity/StageRecord.lean:38],
  `arcsAtt := arcsOf (tiling σ) (OnCompanion σ)`[M2:TurmiteLean/Parity/StageRecord.lean:39],
  `arcs1 := arcsOf (tiling (lapSymbols σ)) (OnGamma (lapSymbols σ))`[M2:TurmiteLean/Parity/StageRecord.lean:40],
  `c1 := visitCount (lapSymbols σ)`[M2:TurmiteLean/Parity/StageRecord.lean:41], `F1 := Exchanged (lapSymbols σ)`[M2:TurmiteLean/Parity/StageRecord.lean:42],
  `arcsFos := arcsOf (tiling (lapSymbols σ)) (OnCompanion (lapSymbols σ))`[M2:TurmiteLean/Parity/StageRecord.lean:43],
  `N := fun x => V x.val`[M2:TurmiteLean/Parity/StageRecord.lean:44] and `π := fun x => parity (σ x.val)`[M2:TurmiteLean/Parity/StageRecord.lean:45].

(NP1) From (Rot) and the definition of tiling: T_v = T_u. Hence Γ_v = Γ_u, the curve relations of T_u and T_v
coincide, and so does every property of the configuration, e.g. `def MeetsLine (T : Configuration) (p : LatticeHalfEdge) : Prop :=`[M2:TurmiteLean/Parity/AxisIncidence.lean:48].

### 1.4 The stopped shadow, and what passes through it

KT, statements read:
- field relation, k ≤ ρ: `∀ k, k ≤ τ → lapIter (j + k) Parity.blank = toggleOn (lapIter (i + k) Parity.blank) (returnMask i j) := by`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:72],
  with `fun x => if T x then flip0 (σ x) else σ x`[M2:TurmiteLean/Parity/ComponentToggle.lean:82];
- zero_below, STRICT, k < ρ: `∀ k, k < τ → ∀ x, returnMask i j x → visitCount (lapIter (i + k) Parity.blank) x = 0 := by`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:99];
- visited sets, `∀ k, k ≤ τ + 1 →`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:125]
  `visitedIter (j + k) Parity.blank emptyVisited = visitedIter (i + k) Parity.blank emptyVisited := by`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:126];
- label shift: `∀ k, k ≤ τ + 1 → labelDifference (i + k) (j + k) = labelDifference i j := by`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:242];
- the break at ρ + 1: `∀ x, rotorOf (lapIter (j + (τ + 1)) Parity.blank x) ≠ rotorOf (lapIter (i + (τ + 1)) Parity.blank x) ↔`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:176]
  (exactly at the SinglePass cells of offset ρ).

Toggle lemmas (KT): `rotorOf (toggleOn σ T x) = rotorOf (σ x) := by`[M2:TurmiteLean/Parity/ComponentToggle.lean:92];
`theorem tiling_toggleOn (σ : SymbolField) (T : Cell → Prop) : tiling (toggleOn σ T) = tiling σ := by`[M2:TurmiteLean/Parity/ComponentToggle.lean:105];
`theorem onGamma_toggleOn (σ : SymbolField) (T : Cell → Prop) : OnGamma (toggleOn σ T) = OnGamma σ := by`[M2:TurmiteLean/Parity/ComponentToggle.lean:217];
`theorem visitCount_toggleOn (σ : SymbolField) (T : Cell → Prop) : visitCount (toggleOn σ T) = visitCount σ := by`[M2:TurmiteLean/Parity/ComponentToggle.lean:229];
`parity (toggleOn σ T x) = parity (σ x) + (if T x then 1 else 0) := by`[M2:TurmiteLean/Parity/ComponentToggle.lean:99];
and, only under `(hT : ∀ x, T x → visitCount σ x = 0) :`[M2:TurmiteLean/Parity/ComponentToggle.lean:266],
`Exchanged (toggleOn σ T) = Exchanged σ := by`[M2:TurmiteLean/Parity/ComponentToggle.lean:254],
`AttachedAt (toggleOn σ T) = AttachedAt σ := by`[M2:TurmiteLean/Parity/ComponentToggle.lean:261] and
`OnCompanion (toggleOn σ T) = OnCompanion σ := by`[M2:TurmiteLean/Parity/ComponentToggle.lean:267].

(NP2) For every k ≤ ρ: T_{v+k} = T_{u+k}, Γ_{v+k} = Γ_{u+k} (the step inside a KT proof:
`rw [field_shadow_upto i j τ hi hj h hτ k hk, onGamma_toggleOn]`[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:98])
and equal visit counts. For k < ρ only (hT is zero_below at k): equal exchange sets, equal sites and equal
lap-(u + k) and lap-(v + k) companions (EP `For k < ρ both histories have the same lap-(u + k) companions`[M2:docs/m2_verifier_repair_terminal_contact_report.md:94]).
At k = ρ the companions are not given (EP `at ρ = 3 the mask has count 1 at the contact cells at u + 3, so the lap-(u + 3) and lap-(v + 3) companions are not known to agree there.`[M2:docs/m2_verifier_repair_terminal_contact_report.md:112]).

### 1.5 What terminality says

(NP3) At (u + 2, v + 2) the visited sets are equal (k = 2 ≤ ρ + 1) and the rotor fields are equal (field relation at
k = 2 ≤ ρ and rotorOf_toggleOn). So ¬ BlankReturnDataEq (u + 2) (v + 2) is exactly the inequality of the stored records
at u + 2 and v + 2. Besides selecting the witness (§2), this inequality is the only use of terminality; it is never
replaced by an equality (§5).

### 1.6 Symmetry of the hypotheses

(NP4) Every hypothesis of (H) except u < v is unchanged when u and v are exchanged: BlankReturnDataEq is three
equalities; labelDifference v u = labelDifference u v (commutativity of the sum, §1.2), hence returnMask v u =
returnMask u v; by NP2 the visit counts at v + k and u + k agree for k ≤ ρ, so the SinglePass cells (`returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:53])
agree for k ≤ ρ and FirstSinglePass v u ρ holds; terminality is symmetric. Nothing below uses u < v once ρ is given.

## 2. The witness and K

### 2.1 The witness, the companion side at its stated offset, and b

KT `theorem terminal_alternatives (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:63]:
under `¬ BlankReturnDataEq (i + 2) (j + 2) →`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:65] either
`(τ = 3 ∧ ∃ x, returnMask i j x ∧ CompanionCell (lapIter (i + 2) Parity.blank) x) ∨`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:66]
or `(4 ≤ τ ∧ ∃ x, returnMask i j x ∧ CompanionCell (lapIter (i + 3) Parity.blank) x) := by`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:67].

- ρ = 3. I select x as an actual contact cell, as F3's own proof does (`obtain ⟨x, hx, hpass⟩ := hρ.1`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:74]),
  from `(∃ x, SinglePass i j τ x) ∧ ∀ k, k < τ → ∀ x, ¬ SinglePass i j k x`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:58].
  KT contact_cell_on_companion gives `CompanionCell (lapIter (i + (τ - 1)) Parity.blank) x ∧`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:91]:
  the stated offset is u + (ρ − 1) = u + 2. Choose s with OnCompanion σ_{u+2} ⟨x, s⟩
  (`def CompanionCell (σ : SymbolField) (x : Cell) : Prop := ∃ s, OnCompanion σ ⟨x, s⟩`[M2:TurmiteLean/Parity/Companions.lean:41]).
  Every contact cell satisfies the first alternative's existential, so x is one of its witnesses; which mask cell
  the alternative itself names is not used.
- ρ ≥ 4. x is the second alternative's mask cell; s with OnCompanion σ_{u+3} ⟨x, s⟩: the stated offset is u + 3. At
  ρ = 4 every contact cell is such an x (Witnesses.lean:91 with τ − 1 = 3).
- b: `theorem exists_other_side (t : Tile) (a : Side) : ∃ b, b ≠ a ∧ b ≠ t.mate a := by`[M2:TurmiteLean/Parity/DecisionDomains.lean:251]
  for the tile of x at u + k (k = 2 resp. 3): b ≠ s and b is not the mate of s.

### 2.2 F2 with the appropriate terminal witness

KT `theorem returnMask_arcs_before_firstSinglePass (u v ρ k : Nat) (x : Cell) (s : Side)`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:135]
(proof read, lines 144 to 193), under `(hρ : FirstSinglePass u v ρ) (hk : k < ρ) (hx : returnMask u v x)`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:137]
and `(hs : OnCompanion (lapIter (u + k) Parity.blank) ⟨x, s⟩) :`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:138],
concludes `labelDifference u v ⟨x, s⟩ = 0 ∧`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:139],
`historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ = natParity k ∧`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:140]
and, for every b ≠ s with `b ≠ (tiling (lapIter (u + k) Parity.blank) x).mate s →`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:142],
`labelDifference u v ⟨x, b⟩ = 1) := by`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:143].
With k = 2 < 3 (ρ = 3) and k = 3 < ρ (ρ ≥ 4): δ⟨x, s⟩ = 0; h_u⟨x, s⟩ = natParity 2 = 0 resp. natParity 3 = 1;
δ⟨x, b⟩ = 1.

### 2.3 Tile transport to base u

F2's third conjunct names the arc in T_{u+k}; its proof carries the tile back:
`have htile : tiling (lapIter (u + k) Parity.blank) x = tiling (lapIter u Parity.blank) x := by`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:185],
from `have hunt : ∀ m, m < k → visitCount (lapIter (u + m) Parity.blank) x = 0 :=`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:168]
(zero_below; it uses the mask hypothesis: `fun m hm => zero_below u v ρ hu hv h hρ m (by omega) x hx`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:169])
and KT `theorem iter_tile (k : Nat) {σ : SymbolField} (x : Cell) (h : UntouchedDuring σ k x) :`[M2:TurmiteLean/Parity/Transport.lean:140].
So ⟨x, s⟩ and ⟨x, b⟩ lie on the two different arcs of x in T_u as well. The second conjunct is already at base u
(carried back inside the proof by KT historyParity_blank_const_off_gamma).

### 2.4 K, and δ = 1 on K by admissibility

K is the T_u curve through ⟨x, b⟩: the half-edges q with (tiling σ_u).CurveConnected ⟨x, b⟩ q. KT
`AdmissibleChange (lapIter i Parity.blank) (visitedIter i Parity.blank emptyVisited) (labelDifference i j) := by`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:60]
and KT `(h : (tiling σ).CurveConnected p q) : δ p = δ q := by`[M2:TurmiteLean/Parity/AdmissibleChange.lean:147] give
δ = 1 on every half-edge of K (EP, B2 of the earlier report, line 102).

### 2.5 K's half-edges in T_v

(NP5) By NP1, K is also exactly the T_v curve through ⟨x, b⟩. This is equality of the BASE tilings only: for k ≥ 1
the tiling T_{u+k} (= T_{v+k} for k ≤ ρ) may differ from T_u at cells touched by the laps u, …, u + k − 1, and K need
not be a curve of T_{u+k} (§3.4, Q4.8).

### 2.6 The disputed equality, at a named half-edge

`Write the disputed equality at a named half-edge before using h_u(K) or h_v(K).`[C:27] At the half-edge ⟨x, b⟩
named in §2.1:

(E_K) historyParity Parity.blank blank_blockAligned u ⟨x, b⟩ = historyParity Parity.blank blank_blockAligned v ⟨x, b⟩.

(NP6) Under (H), δ⟨x, b⟩ = h_u⟨x, b⟩ + h_v⟨x, b⟩ = 1 (§2.2 and §1.2), so (E_K) is false under (H); a derivation of
(E_K) from (H) would show that no such terminal pair exists (`Such equality at one identified half-edge of K would contradict its label difference 1.`[C:23]).
Only from here on: h_u(K) := h_u⟨x, b⟩ and h_v(K) := h_v⟨x, b⟩, well defined along K by KT historyParity_connected,
`{p q : LatticeHalfEdge} (h : (tiling (lapIter i σ₀)).CurveConnected p q) :`[M2:TurmiteLean/Parity/DecisionAnchor.lean:68],
at the odd return u and, K being a T_v curve (NP5), at the odd return v. The commission's question is whether (H)
forces (E_K).

### 2.7 K versus the mask M versus the support of δ

supp δ = {q : δ q = 1} is a union of whole T_u curves (§2.4), possibly many; K is one of them. M is a set of cells.
By arc constancy (`arc_constant : ∀ p, δ ((tiling σ).internal p) = δ p`[M2:TurmiteLean/Parity/AdmissibleChange.lean:67])
and one entry side per arc, a cell is in M exactly when its two T_u arcs carry different δ (mask ⟹ different is
KT inside F2, the private helper changeMask_other_arc_eq_one at MaskArcs.lean:108; the converse is NP from the same
entry-pair reading).

(NP7) A cell with exactly one arc on K is in M if and only if its other arc carries δ = 0. A cell with both arcs on K
is not in M (`(h₂ : δ ⟨x, (entryPair (oddColour x)).2⟩ = 1) : ¬ changeMask δ x :=`[M2:TurmiteLean/Parity/AdmissibleChange.lean:108]).
A cell of M may have its δ = 1 arc on a curve of supp δ other than K. A mask cell has exactly one δ = 0 arc. The
selected x is in M with exactly one arc on K. "On K" (one curve), "in M" (cells) and "in supp δ" (half-edges, a union
of curves) are three different sets.

## 3. The four obligations

### 3.1 Locate the witness

Q1.1 What F3 gives. KT `((¬ BlankReturnDataEq (u + 2) (v + 2)) ↔`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:66]
`∃ x : Cell, returnMask u v x ∧`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:67]
`(Node7Domain Parity.blank u x ∨ Node11Domain Parity.blank u x)) := by`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:68]
(proof read, lines 69 to 103), with `passCount σ₀ (i + 3) y = 1 ∧ ¬ GammaCells σ₀ (i + 2) y ∧ ¬ K2 σ₀ i y`[M2:TurmiteLean/Parity/DecisionDomains.lean:190],
`def Node11Domain (i : Nat) (z : Cell) : Prop := PiDomain σ₀ (i + 2) z ∧ ¬ K2 σ₀ i z`[M2:TurmiteLean/Parity/DecisionDomains.lean:193]
and `AttachedCells σ₀ (i + 1) x ∧ ¬ GammaCells σ₀ i x ∧ ¬ GammaCells σ₀ (i + 1) x`[M2:TurmiteLean/Parity/DecisionDomains.lean:65].
The F3 witness is existential; identifying it with a selected cell needs an argument per case.

Q1.2 ρ = 3. (NP8) Node-7 F3 witnesses exist only when ρ = 3, and they are then exactly the contact cells. One way:
`have hs : SinglePass u v 3 x := ⟨hx, h7.1⟩`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:93] and then
`have e3 : ρ = 3 := Nat.le_antisymm le3 (firstSinglePass_three_le u v ρ hu hv h hρ)`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:95].
The other: a contact cell has pass count 1 at u + 3, is off Γ_{u+2} (`¬ GammaCell (lapIter (i + 2) Parity.blank) x ∧ ¬ CompanionCell (lapIter (i + 1) Parity.blank) x := by`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:112])
and off K2_u (`∀ x, returnMask i j x → ¬ K2 Parity.blank i x := by`[M2:TurmiteLean/Highways/PlateauTerminalSliding/ShiftedData.lean:257]):
F3's forward branch, `refine ⟨x, hx, Or.inl ⟨hpass, ?_, original_mask_avoids_K2 u v hu hv h x hx⟩⟩`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:76].
So the selected x of §2.1 is a node-7 F3 witness, and every node-7 witness is a contact cell. An F3 witness at
ρ = 3 may instead be a node-11 witness; nothing here identifies such a cell with a contact cell, and F2 does not
reach it at k = 3 = ρ (its hk : k < ρ). It is not used.

Tilings and offsets at ρ = 3. x is untouched by the laps u, u + 1, u + 2 (zero_below), so its tile is the same in
T_u, T_{u+2} and T_{u+3} (`tiling (lapIter (i + 3) σ₀) y = tiling (lapIter i σ₀) y := by`[M2:TurmiteLean/Parity/DecisionDomains.lean:246]).
Its role arc a, the arc on Γ_{u+3} (`∃ a, OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩ ∧`[M2:TurmiteLean/Parity/DecisionDomains.lean:209]),
lies on a lap-(u + 2) companion (`∃ x u, SiteAt σ₀ (i + 2) x u ∧ (tiling (lapIter (i + 2) σ₀)).CurveConnected ⟨x, u⟩ ⟨y, a⟩ := by`[M2:TurmiteLean/Parity/DecisionDomains.lean:210],
with `def SiteAt (j : Nat) (x : Cell) (u : Side) : Prop := AttachedAt (lapIter j σ₀) x u`[M2:TurmiteLean/Parity/DecisionDomains.lean:54])
and carries δ = 0 by KT `∀ k, k ≤ τ → ∀ q : LatticeHalfEdge, OnGamma (lapIter (i + k) Parity.blank) q → labelDifference i j q = 0 := by`[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:95]
at k = 3 = ρ, the endpoint. (NP9) The contact side s of §2.1 lies on the same arc as a: both carry δ = 0, and x has
exactly one δ = 0 arc (NP7). So the companion side at its stated offset (in T_{u+2}) and the role arc (in T_{u+3})
are one T_u arc of x, and F2 at k = 2 agrees with KT node7_role_history at i = u,
`historyParity σ₀ hb i ⟨y, a⟩ = 0 := by`[M2:TurmiteLean/Parity/DecisionAnchor.lean:76].

Q1.3 ρ = 4. Every contact cell c (SinglePass u v 4 c) lies on a lap-(u + 3) companion, off Γ_{u+2} and Γ_{u+3}
(`¬ GammaCell (lapIter (i + (τ - 2)) Parity.blank) x ∧`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:92],
`¬ GammaCell (lapIter (i + (τ - 1)) Parity.blank) x := by`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:93])
and off K2_u: a node-11 F3 witness (EP B2, with `the pass at u + 4 runs along f (NP, subagent)`[M2:docs/m2_verifier_repair_terminal_contact_report.md:98]).
(NP10) For every ρ ≥ 4: M ∩ Node11Domain(u) = M ∩ CompanionCell σ_{u+3}. The inclusion ⊇ is F3's forward branch
(`(zero_below u v ρ hu hv h hρ 2 (by omega) x hx)`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:85] and
`(zero_below u v ρ hu hv h hρ 3 (by omega) x hx)`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:89] with
original_mask_avoids_K2); ⊆ is the definition. Every F3 witness is then node-11 (a node-7 witness forces ρ = 3,
Q1.2), and a node-11 witness need not be a contact cell (the domain asks no pass at u + 4). So at ρ = 4 the selected
x may be a contact cell or any mask cell on a lap-(u + 3) companion; everything below holds for every such choice.

Q1.4 ρ ≥ 5: the contact-cell distinction, and what the parity of ρ establishes.
`In the last case track the contact-cell distinction, including what parity of ρ establishes.`[C:31]
(NP11) Let c be a contact cell (SinglePass u v ρ c) and y an F3 witness. By Witnesses.lean:91, c lies on a
lap-(u + ρ − 1) companion; F2 at k = ρ − 1 < ρ: c's δ = 0 arc carries h_u = natParity (ρ − 1). By F2 at k = 3 < ρ,
y's δ = 0 arc, its fossil arc, carries h_u = natParity 3 = 1. If y = c these are one arc (NP7) with one value of
h_u (historyParity_connected along the arc), so natParity (ρ − 1) = 1: ρ is even. Hence for odd ρ ≥ 5 no F3 witness
is a contact cell; for even ρ ≥ 6 the parity is consistent with y = c and nothing here decides it (OPEN). This
re-derives EP `**For odd ρ ≥ 5 the terminal witness is not a first-contact cell.**`[M2:docs/m2_verifier_repair_terminal_contact_report.md:133]
by another route (F2's second conjunct, now KT, in place of gamma_label) and agrees with its
`For even ρ ≥ 6 the class does not separate them (OPEN)`[M2:docs/m2_verifier_repair_terminal_contact_report.md:133].
At ρ = 4 the same computation gives natParity 3 on both sides, consistent with Q1.3. Every comparison is of h_u at
base u on arcs of T_u; the companions are in T_{u+3} resp. T_{u+ρ−1}; no two tilings are identified.

### 3.2 Test the anchors

Q2.1 The anchors of the library. The core anchors: `at an odd return i, for a T_i curve K ≠ Γ_i through an`[M2:TurmiteLean/Parity/Anchors.lean:6]
`anchor cell w, the crossing parity τ_i(K) is a function of the stored state at w.`[M2:TurmiteLean/Parity/Anchors.lean:7]
They are `* (B1) w ∈ cells(Γ_i): τ_i(K) = [w ∉ F_i]`[M2:TurmiteLean/Parity/Anchors.lean:13],
`* (B2) w ∈ cells(Γ_{i+1}) ∖ cells(Γ_i): 0 if K's named arc is on Γ_{i+1}, else [w ∈ F_{i+1}]`[M2:TurmiteLean/Parity/Anchors.lean:15],
`* (B3) w ∈ Π_i: 1 if K's named arc is a stored fossil arc, else π(w) + 1`[M2:TurmiteLean/Parity/Anchors.lean:18] and
`* (C) w unvisited at T_i: 0`[M2:TurmiteLean/Parity/Anchors.lean:20], and `These are sufficiency results: a curve without a recognised anchor is simply not decided`[M2:TurmiteLean/Parity/Anchors.lean:28].
Beside them the decision-cell anchor E (§3.3) and the axis anchor D; the tracer's order is
`(1) the cache lookup — a hit returns the cached label; (2) the E test; (3) the core probe (B1–B3, C);`[M2:TurmiteLean/Parity/TracingD.lean:11]
then `(4) **the local D detector**: the midpoint of e itself is on the mirror line`[M2:TurmiteLean/Parity/TracingD.lean:12].
A cache hit returns a label whose soundness the tracer presupposes (an earlier trace, or a sound initial cache); it is no independent anchor.

Q2.2 The known B1–B3 and C exclusions, recovered. At u: EP `the zero fields (gamma_zero, next_gamma_zero, companion_zero, unvisited_zero) forbid K every cell of Γ_u, Γ_{u+1}, Comp(u + 1) and every unvisited cell`[M2:docs/m2_verifier_repair_terminal_contact_report.md:102],
from KT `unvisited_zero : ∀ x, V x = false → ∀ s, δ ⟨x, s⟩ = 0`[M2:TurmiteLean/Parity/AdmissibleChange.lean:69],
`gamma_zero : ∀ x, GammaCell σ x → ∀ s, δ ⟨x, s⟩ = 0`[M2:TurmiteLean/Parity/AdmissibleChange.lean:71],
`next_gamma_zero : ∀ x, GammaCell (lapSymbols σ) x → ∀ s, δ ⟨x, s⟩ = 0`[M2:TurmiteLean/Parity/AdmissibleChange.lean:73] and
`companion_zero : ∀ x, CompanionCell (lapSymbols σ) x → ∀ s, δ ⟨x, s⟩ = 0`[M2:TurmiteLean/Parity/AdmissibleChange.lean:75],
lapSymbols σ_u being σ_{u+1}; and Π_u consists of cells of lap-(u + 1) companions
(`def PiDomain (i : Nat) (x : Cell) : Prop :=`[M2:TurmiteLean/Parity/DecisionDomains.lean:64] with
`def AttachedCells (j : Nat) (x : Cell) : Prop := CompanionCell (lapIter j σ₀) x`[M2:TurmiteLean/Parity/DecisionDomains.lean:61]).
K carries δ = 1 on every half-edge, so it passes no anchor cell of B1, B2, B3 or C at u. (NP12) The same at v: the
anchor cells at v are the same cells (Γ_v = Γ_u by NP1; Γ_{v+1} = Γ_{u+1} and the lap-(v + 1) companions are the
lap-(u + 1) companions by NP2 at k = 1 < ρ; the unvisited cells by (V)), so K passes none. (The earlier report reached
the v side through the symmetric premise: `with the symmetric premise (blankReturnDataEq_symm, parity_add_comm) the mask also avoids K2_v (NP, subagent)`[M2:docs/m2_verifier_repair_terminal_contact_report.md:85].)
Quantifier: every curve of supp δ, every anchor cell of the four kinds, both histories, every ρ.

Q2.3 Anchor D. KT `theorem blank_axis_zero (i : Nat) (p : LatticeHalfEdge) (hp : ¬ OnGamma (lapIter i blank) p)`[M2:TurmiteLean/Parity/AxisZero.lean:124],
`(hmeet : MeetsLine (tiling (lapIter i blank)) p) : historyParity blank blank_blockAligned i p = 0 :=`[M2:TurmiteLean/Parity/AxisZero.lean:125],
valid at every return (`The theorem holds at every return,`[M2:TurmiteLean/Parity/AxisZero.lean:13] `odd or even, INCLUDING i = 0`[M2:TurmiteLean/Parity/AxisZero.lean:14]),
with `∃ q, T.CurveConnected p q ∧ OnMirrorLine q`[M2:TurmiteLean/Parity/AxisIncidence.lean:49]. The half-edge ⟨x, b⟩
is off Γ_u (δ = 1 against gamma_zero) and off Γ_v = Γ_u (NP1). (NP13) If K met the mirror line, blank_axis_zero at u
and at v, in the one configuration T_u = T_v, would give h_u⟨x, b⟩ = 0 = h_v⟨x, b⟩, that is (E_K). So under (H) K
does not meet the mirror line; nor does any curve of supp δ. A strictly weaker necessary condition: an argument that
K meets the line would exclude the pair; nothing in (H) forces it (OPEN). (Reading of names: §7, item 7.)

Q2.4 The observation at u + 2. Retained from EP B5: `the anchored label is h_u(K) at the untouched x and differs between the histories: the terminal failure.`[M2:docs/m2_verifier_repair_terminal_contact_report.md:127],
by anchor (B2) at ρ = 3 (`theorem anchor_next_gamma_other (C : Certificate σ V 1) (w : Cell) (hw : ¬ GammaCell σ w)`[M2:TurmiteLean/Parity/Anchors.lean:102])
and (B3) for ρ ≥ 4 (`theorem anchor_fossil_other (C : Certificate σ V 1) (w : Cell) (hw : ¬ GammaCell σ w)`[M2:TurmiteLean/Parity/Anchors.lean:155]);
the correction of B5 and B7 kept it (`keep the record discrepancy at u + 2, the`[M2:docs/m2_audit_names_guard_identity_anchor_e_report.md:95]).
Both anchors read their value from the record at u + 2 (the F1 bit of B2, the π value of B3):
`R_{u+2} in F1, lap u + 3 exchanging x exactly when h_u(K) = 1, resp. h_v(K) = 1`[M2:docs/m2_verifier_repair_terminal_contact_report.md:123];
`R_{u+2} in π, π_{u+2}(x) = 1 + h_u(K), resp. 1 + h_v(K)`[M2:docs/m2_verifier_repair_terminal_contact_report.md:124].
By NP19 (§3.4) h_{u+2}⟨x, b⟩ = h_u(K) and h_{v+2}⟨x, b⟩ = h_v(K), as the EP states. These anchors decide the label
from successor data whose equality terminality denies; they cannot be carried back to the base record.

Q2.5 The fields available at u, and the successor fields terminality denies. Available and equal in both histories:
the visited sets, the rotor field, the ten fields of the base records (§1.3), and their KT consequences (the stopped
shadow, §1.4). None of the base fields sees K: EP `K passes no cell of K2_u, so π, F0 and F1 say nothing about K; both companion-arc fields carry δ = 0; N is the visited set.`[M2:docs/m2_verifier_repair_terminal_contact_report.md:129]
Denied: the equality of the records at u + 2 and v + 2 (NP3). It fails through F1 = Exchanged σ_{u+3} at the contact
cells when ρ = 3 (`(Exchanged (lapIter (i + τ) Parity.blank) x ↔ ¬ Exchanged (lapIter (j + τ) Parity.blank) x) := by`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:149])
and through π at the witnesses when ρ ≥ 4 (parity_toggleOn with the field relation at k = 2). The visited sets,
rotors and tilings at u + 2 and v + 2 are equal and may be used; the records may not.

Q2.6 At x. ρ = 3: x is a node-7 cell at u (and at v, NP30); its role arc carries δ = 0 and K holds its other arc.
An E anchor at x would need its role arc on the base-tiling curve through its other arc, that is on K, which is
impossible since δ = 1 on all of K. ρ ≥ 4: x is a node-11 cell at u (and at v, NP30); its fossil arc carries δ = 0
(F2's first conjunct at k = 3); same conclusion. In both cases x cannot supply both arcs on K (EP B5 for the selected
witness: `The selected witness x is no such cell`[M2:docs/m2_verifier_repair_terminal_contact_report.md:129]).

Q2.7 An arbitrary decision cell z on K, possibly ≠ x and outside M. Here "z on K" means that some half-edge of z lies
on K, and a decision cell is a cell of Node7Domain or Node11Domain of either history. Such a cell is untouched by the
laps i, i + 1, i + 2 (`UntouchedDuring (lapIter i σ₀) 3 y ∧`[M2:TurmiteLean/Parity/DecisionDomains.lean:208]), so its
arcs are the same in T_i and T_{i+3}.
- (NP14) Node 7. The role arc of z, on Γ_{i+3} = Γ_{u+3}, carries δ = 0 (Bounds.lean:95 at k = 3 ≤ ρ). So K holds only
  z's other arc, which then carries δ = 1, and z ∈ M (NP7); a node-7 cell in M is a contact cell at offset 3 and
  forces ρ = 3 (Q1.2). Hence for ρ ≥ 4 no node-7 cell is on K, and at ρ = 3 the node-7 cells on K are contact cells,
  met on their other arc.
- (NP15) Node 11, ρ ≥ 4. Every fossil arc of z, on a lap-(i + 3) companion that is common (NP2), carries δ = 0 (EP
  `For k < ρ, (L) at u + k and at v + k, of equal parity, gives equal labels on the common companions, so δ = 0 there (labelDifference_shift).`[M2:docs/m2_verifier_repair_terminal_contact_report.md:108];
  NP21). So K holds only a non-fossil arc of z, z ∈ M, and z is a node-11 F3 witness. Hence for ρ ≥ 4 every decision
  cell on K is a mask cell, met by K on its non-role arc only.
- Node 11, ρ = 3. A fossil arc may carry δ = 1: lap u + 3 is the contact lap and NP2 gives no agreement at k = ρ.
  Three cases are open to (H): (i) z ∈ M, K on the non-fossil arc, the fossil arc δ = 0; (ii) z ∈ M, K on a fossil
  arc, the other arc δ = 0; (iii) z ∉ M, both arcs δ = 1, both on K (the E configuration of §3.3) or on two different
  curves of supp δ. In (ii), and in (iii) with a fossil arc on K, K contains a half-edge on a companion attached by
  lap i + 3 in the history of z's domain, which forces that history's label on K to be 1 (NP24), the value node-11 E
  would give.
- (NP16) Both arcs of z on K. Then δ = 1 on both, so z ∉ M (AdmissibleChange.lean:108). F2 says nothing at z (its
  hypothesis hx fails), and z keeps its symbol in both histories through offset ρ
  (`theorem toggleOn_of_not (σ : SymbolField) {T : Cell → Prop} {x : Cell} (h : ¬ T x) : toggleOn σ T x = σ x :=`[M2:TurmiteLean/Parity/ComponentToggle.lean:87]
  with the field relation). By NP14 and NP15 this happens only for a node-11 cell at ρ = 3 with a fossil arc on K,
  case (iii). `If both arcs at z lie on K, determine what that implies for membership in M.`[C:33] Answer: z ∉ M.

Q2.8 (NP17) Do the base data force any such decision cell, context or encounter? No. (H) supplies the F3 and terminal
witnesses (mask cells, each met by its curve on one arc) and the contact cells. No premise asserts a decision cell
with both arcs on K, a fossil arc on K, a valid decision context whose start lies on K, or a traversal from K that
meets an anchor. For ρ ≥ 4 such a cell cannot exist under (H) (NP14, NP15); at ρ = 3 it can exist in one history at
most (NP26), and nothing forces it.

### 3.3 The exact E premises, per node kind and history

Here i ∈ {u, v}, σ₀ = Parity.blank, hb = blank_blockAligned, and hi is the oddness of i.

Node 7. KT `theorem node7_E_history (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (y : Cell)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:95],
`(h : Node7Domain σ₀ i y) (a : Side) (ha : OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩) (b : Side)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:96],
`(hab : (tiling (lapIter i σ₀)).CurveConnected ⟨y, b⟩ ⟨y, a⟩) : historyParity σ₀ hb i ⟨y, b⟩ = 0 :=`[M2:TurmiteLean/Parity/DecisionAnchor.lean:97].
The hypotheses one by one: hi; h, the node-7 domain at i (DecisionDomains.lean:190); ha, the specified origin-curve
side at i + 3; hab, connectivity in the base tiling T_i. No distinctness of b from a is assumed. Dependencies: KT
node7_role_history (DecisionAnchor.lean:74 to 76) and historyParity_connected (lines 67 to 68).
- History u: y ∈ Node7Domain(u), a on Γ_{u+3}, connectivity in T_u.
- History v: y ∈ Node7Domain(v) (= Node7Domain(u), NP30), a on Γ_{v+3} (= Γ_{u+3}, NP2), connectivity in T_v (= T_u, NP1).

Node 11. KT `theorem node11_E_history (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (z : Cell)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:102],
`(h : Node11Domain σ₀ i z) (f : Side) (hf : AttachedArcs σ₀ (i + 3) ⟨z, f⟩) (b : Side)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:103],
`(hfb : (tiling (lapIter i σ₀)).CurveConnected ⟨z, b⟩ ⟨z, f⟩) : historyParity σ₀ hb i ⟨z, b⟩ = 1 :=`[M2:TurmiteLean/Parity/DecisionAnchor.lean:104].
The hypotheses: hi; h, the node-11 domain at i (DecisionDomains.lean:193); hf, the specified attached fossil side at
i + 3, `def AttachedArcs (j : Nat) (p : LatticeHalfEdge) : Prop := OnCompanion (lapIter j σ₀) p`[M2:TurmiteLean/Parity/DecisionDomains.lean:58],
that is a companion attached by the lap i + 3 OF THAT HISTORY, connected in T_{i+3}; hfb, connectivity in the base
tiling. Dependency: KT node11_role_history, `historyParity σ₀ hb i ⟨z, f⟩ = 1 := by`[M2:TurmiteLean/Parity/DecisionAnchor.lean:86].
- History u: z ∈ Node11Domain(u), f on a lap-(u + 3) companion of history u, connectivity in T_u.
- History v: z ∈ Node11Domain(v), f on a lap-(v + 3) companion of history v, connectivity in T_v = T_u. For ρ ≥ 4 the
  domains and the companions coincide (NP2, NP30); at ρ = 3 they are not known to (EP, line 112, quoted in §1.4).

The role arc and the other arc in the decision context. `structure DecisionContext where`[M2:TurmiteLean/Parity/DecisionAnchor.lean:148],
`def DecisionContext.start (ctx : DecisionContext) : LatticeHalfEdge := ⟨ctx.cell, ctx.other⟩`[M2:TurmiteLean/Parity/DecisionAnchor.lean:154];
the role sides `| .node7 => OnGamma (lapIter (i + 3) σ₀) ⟨ctx.cell, r⟩`[M2:TurmiteLean/Parity/DecisionAnchor.lean:165] and
`| .node11 => AttachedArcs σ₀ (i + 3) ⟨ctx.cell, r⟩`[M2:TurmiteLean/Parity/DecisionAnchor.lean:166]; the other arc
`ctx.other ≠ r ∧ ctx.other ≠ (tiling (lapIter (i + 3) σ₀) ctx.cell).mate r`[M2:TurmiteLean/Parity/DecisionAnchor.lean:170];
validity `ctx.Domain σ₀ i ∧ ∃ r, ctx.RoleSide σ₀ i r ∧ ctx.OtherArc σ₀ i r`[M2:TurmiteLean/Parity/DecisionAnchor.lean:175].
The start is the named side of the other arc; the role side is existential in validity.

ValidContext.E_history. KT `theorem E_history (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hv : ValidContext σ₀ i ctx) (r : Side)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:229],
`(hr : ctx.RoleSide σ₀ i r) (hab : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, r⟩) :`[M2:TurmiteLean/Parity/DecisionAnchor.lean:230],
`historyParity σ₀ hb i ctx.start = ctx.kind.eValue := by`[M2:TurmiteLean/Parity/DecisionAnchor.lean:231], with
`| .node7 => 0`[M2:TurmiteLean/Parity/DecisionAnchor.lean:143] and `| .node11 => 1`[M2:TurmiteLean/Parity/DecisionAnchor.lean:144]:
under valid E the base history label of the start's curve is 0 at node 7 and 1 at node 11.

The decision bit. KT `decisionParity σ₀ i ctx = ctx.kind.bitOf (historyParity σ₀ hb i ctx.start) := by`[M2:TurmiteLean/Parity/DecisionAnchor.lean:216],
bitOf being the identity at node 7 and `| .node11, v => 1 + v`[M2:TurmiteLean/Parity/DecisionAnchor.lean:139]; KT E_bit
concludes `decisionParity σ₀ i ctx = 0 := by`[M2:TurmiteLean/Parity/DecisionAnchor.lean:245] for both kinds. A bit 0
is thus the E value of either kind, with label 0 at node 7 and label 1 at node 11:
`The decision bit can be 0 in both kinds and so cannot by itself identify the history label.`[C:35]

Recognition. KT `theorem E_recognised {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:287],
`(hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:288],
`(ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (e : LatticeHalfEdge)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:289],
`(he : TruchetOrientation.isEntry e = true) (hcell : e.cell = ctx.cell)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:290],
`(hne : e ≠ normalise R o ctx.start) (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start e) :`[M2:TurmiteLean/Parity/DecisionAnchor.lean:291],
concluding `∃ r, ctx.RoleSide σ₀ i r ∧ ctx.OtherArc σ₀ i r ∧`[M2:TurmiteLean/Parity/DecisionAnchor.lean:292] with connectivity to
⟨ctx.cell, r⟩ in T_i. The premises one by one: hR, the record realises the return
(`structure RealisesArcs (R : StoredArcState) (σ₀ : SymbolField) (i : Nat) : Prop where`[M2:TurmiteLean/Parity/StoredArcs.lean:372],
fields for the returns i and i + 1 down to `π : ∀ (x : Cell) (hx : R.erase.PiDom x), R.π ⟨x, hx⟩ = parity (lapIter i σ₀ x)`[M2:TurmiteLean/Parity/StoredArcs.lean:382]);
ho, the permitted rotor oracle is correct, `∀ c, o c = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols c.val)`[M2:TurmiteLean/Parity/Lookups.lean:151];
hv, validity — a premise, not a conclusion; he and hcell, an entry half-edge at the decision cell; hne, the distinct
normalised entry, with `if TruchetOrientation.isEntry p = true then p else (lookupTiling R o).internal p`[M2:TurmiteLean/Parity/Tracing.lean:96];
hconn, connectivity from the start in the base tiling. The role side produced is the one inside hv
(`obtain ⟨_, r, hr, ho'⟩ := hv`[M2:TurmiteLean/Parity/DecisionAnchor.lean:295]).
(NP18) Recognition adds connectivity, never validity. With T_u = T_v its traversal premises he, hcell, hne and hconn
read the same for i = u and i = v once one R and one o serve both returns. Whether the base record realises the return
v as well and whether one oracle is correct at both returns: the fields of RealisesArcs match those of stageRecord
(StageRecord.lean:36 to 45 against StoredArcs.lean:373 to 382) and transfer by NP2 at k = 0 and 1 < ρ, but I did not
check the N and π domains field by field, nor how the symbols of W σ₀ (returnTime …) relate to lapIter i blank — not
established (§7). No verdict depends on it: recognition leads only into E_history, whose premises are tested directly
in §3.4.

### 3.4 Which premises transfer

Q4.1 (NP19) Label persistence along K. For every half-edge q of K and every m ≤ ρ + 1: h_{u+m} q = h_u(K) and
h_{v+m} q = h_v(K). Chain: δ q = 1 and Bounds.lean:95 at every k ≤ ρ (the endpoint included) put q off Γ_{u+k} for
k ≤ ρ; Γ_{v+k} = Γ_{u+k} (NP2); then KT `(hoff : ∀ m, m < n → ¬ OnGamma (lapIter (i + m) Parity.blank) p) :`[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:70]
`historyParity Parity.blank blank_blockAligned (i + n) p = historyParity Parity.blank blank_blockAligned i p := by`[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:71]
at the bases u and v. This is persistence of labels at fixed half-edges; it says nothing about curves of T_{u+m}.

Q4.2 labelDifference_zero_on_gamma with its endpoint: the node-7 role sides. Bounds.lean:95 holds for k ≤ τ,
INCLUDING k = ρ; at ρ = 3 the node-7 role sides at i + 3 sit exactly at that endpoint. (NP20) For every ρ ≥ 3, every
node-7 role side of either history (Γ_{u+3} = Γ_{v+3}) carries δ = 0 and so is off K. Hence no node7_E_history
instance of either history has ⟨y, b⟩ on K (its hab would put ⟨y, a⟩ on K); likewise no node-7 ValidContext.E_history
and no node-7 E_recognised instance has its start on K. Quantifier: every node-7 E anchor — every y, a and b, i = u and
i = v, every ρ ≥ 3.

Q4.3 The strict pre-contact conditions: the node-11 role sides. zero_below is strict (k < ρ) and is the hT of
onCompanion_toggleOn, so agreement of the companions at offset 3 needs ρ ≥ 4. (NP22) For ρ ≥ 4, every fossil side of
either history lies on a common lap-(u + 3) companion, where δ = 0 (EP, line 108, quoted in Q2.7; NP21). So no
node-11 role side is on K, and no node11_E_history, node-11 ValidContext.E_history or node-11 E_recognised instance of
either history has its start on K. Quantifier: every node-11 E anchor, both histories, every ρ ≥ 4.

Q4.4 F2's mask hypothesis for a general z. `F2's mask hypothesis matters for a general z.`[C:37] (NP21) F2's first
conjunct holds for every half-edge on a lap-(u + k) companion, k < ρ, whatever its cell: its proof uses the field
relation, zero_below for ALL mask cells (`have hzero : ∀ y, returnMask u v y → visitCount (lapIter (u + k) Parity.blank) y = 0 :=`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:147]),
the companion transfer (`rw [hfield, onCompanion_toggleOn (lapIter (u + k) Parity.blank) (returnMask u v) hzero]`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:151]),
F1 at u + k and v + k and the label shift — never hx. This is the EP of line 108. The second conjunct extends to any
cell untouched by the laps u, …, u + k − 1 (the same transport, MaskArcs.lean:171 to 178), decision cells among them.
The third conjunct is the mask property itself and does not extend: at z ∉ M the two arcs carry equal δ (§2.7), and
nothing selects a δ = 1 arc. The facts used for decision cells in §3.2 rest on where their role arcs lie, not on F2's
third conjunct.

Q4.5 At ρ = 3, lap u + 3 is the contact lap (`At ρ = 3, lap u + 3 is the contact lap.`[C:37]). The field relation
holds at k = 3 (T_{v+3} = T_{u+3}, Γ, visit counts); zero_below does not. (NP23) The sites of the two laps: at a cell y
passed once, KT exchanged_single_iff gives `Exchanged σ x ↔ parity (σ x) = 1 := by`[M2:TurmiteLean/Parity/Lap.lean:168],
and σ_{v+3} y = σ_{u+3} y off M (ComponentToggle.lean:87); so off M the sites agree, with the same sides (Γ agrees),
while a mask cell passed once is a contact cell and is a site in exactly one history (Witnesses.lean:149). The
lap-(u + 3) and lap-(v + 3) companions, both curves of T_{u+3}, differ only through sites at contact cells.

(NP24) The companion anchor. For a half-edge q of K and m ≤ ρ + 1: if OnCompanion σ_{u+m} q then h_u(K) = natParity m;
if OnCompanion σ_{v+m} q then h_v(K) = natParity m. Chain: KT F1, `historyParity Parity.blank blank_blockAligned r p = natParity (r + 1) := by`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:83]
(`Private helper, the report's F1 (no collision hypothesis): at every return index`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:76]),
at r = u + m, with natParity (u + m + 1) = natParity m since u is odd (likewise v), and NP19. Consequences under (H):
(i) for m < ρ the companions are common (NP2), which would force h_u(K) = h_v(K), so K meets no lap-(u + m)
companion for m < ρ (agreeing with EP `(d) such a companion meets no cell with both arcs in supp δ and meets a mask cell once.`[M2:docs/m2_verifier_repair_terminal_contact_report.md:94]);
(ii) for every m ≤ ρ + 1, no half-edge of K lies on companions attached at offset m in both histories; (iii) K does not
meet both a lap-(u + ρ) and a lap-(u + ρ + 1) companion of one history (natParity ρ ≠ natParity (ρ + 1)). One-sided
contacts at the offsets ρ and ρ + 1 are consistent with δ(K) = 1.

(NP25) At every contact cell c exactly one history exchanges c at offset ρ (Witnesses.lean:149). In that history the
half-edge ⟨c, b_c⟩, b_c on c's arc off Γ_{u+ρ} (the arc that carries δ = 1), is itself a site side, so the T_u curve
K_c through it has label natParity ρ in that history (NP24 at m = ρ) and natParity ρ + 1 in the other. Which history
exchanges c is fixed by the parity of σ_u at c, which the base data do not contain (it is what M toggles). At ρ = 3,
K = K_x: the selected witness itself carries a one-sided companion anchor. This is the earlier reading
`at ρ = 3 from exchange_decisions_opposite with node7_exchange_history`[M2:docs/m2_verifier_repair_terminal_contact_report.md:108]
seen through F1.

Q4.6 Some fossil side in each history, a common side, recognition in both.
`Separate existence of some fossil side in each history from existence of a common side and from recognition of E in both.`[C:37]
- Some fossil side in each history: KT `∃ f, AttachedArcs σ₀ (i + 3) ⟨z, f⟩ := by`[M2:TurmiteLean/Parity/DecisionDomains.lean:322]
  at a cell of Node11Domain(u) and at a cell of Node11Domain(v) gives one in each history separately (as B5 says).
  Node11Domain(v) = Node11Domain(u) for ρ ≥ 4 (NP30); at ρ = 3 this is not established. Existence bears on K only if a
  fossil side lies ON K: for ρ ≥ 4 none does (NP22); at ρ = 3 see NP26.
- A common side: `A common side is one sufficient route.`[C:37] (NP27) Under (H), no common fossil half-edge lies on K,
  for every ρ ≥ 3: F1 at u + 3 and at v + 3 with the label shift (k = 3 ≤ ρ + 1) give δ = 0 there (NP24 (ii)) — E is
  not even needed. The route is sound, but its premise contradicts (H): establishing it from the base data would
  already exclude the pair, and nothing in the data supplies it.
- Recognition in both: it needs validity in both histories (hv) and connectivity to a role side ON K in each, which is
  impossible for node 7 (NP20), for node 11 when ρ ≥ 4 (NP22), and for node 11 at ρ = 3 in both histories at once
  (NP26). The traversal premises are shared (NP18); the difference lies wholly in validity and in where the role side
  lies.

(NP26) ρ = 3, node 11. Suppose a node11_E_history instance of history u has ⟨z, b⟩ on K. Then ⟨z, f⟩ is on K (by
hfb), so by NP24 (ii) ⟨z, f⟩ lies on no lap-(v + 3) companion. Every site (y, w) witnessing hf — AttachedAt σ_{u+3} y w
with ⟨y, w⟩ connected to ⟨z, f⟩ in T_{u+3} — is then a contact cell exchanged by lap u + 3 and not by lap v + 3
(otherwise, by NP23, it is a site of history v with the same side, and ⟨z, f⟩ is on a lap-(v + 3) companion). By KT
node7_exchange_history, `ExchangeSet σ₀ (i + 3) y ↔ historyParity σ₀ hb i ⟨y, b⟩ = 1 := by`[M2:TurmiteLean/Parity/DecisionDomains.lean:299],
at the node-7 cell y (NP8), these are the contact cells whose curve K_y has h_u(K_y) = 1. The instance gives
h_u(K) = 1, hence h_v(K) = 0, and no node-11 E instance of history v has its start on K (it would give h_v(K) = 1). The
same holds with u and v exchanged.

Q4.7 Distinct role sides or sites. (NP28) E instances of history u at (z, f) and of history v at (z′, f′) — same or
different cells, sides or kinds — would fix h_u(K) and h_v(K) at their E values. A node-7 instance cannot have K as
its curve (NP20); two node-11 instances would force 1 = 1, i.e. (E_K); a mixture of the kinds is therefore impossible
as well. Under (H), at most one history carries E instances on K, all of node kind 11, all at ρ = 3, all of value 1.
No combination of E instances forces (E_K) without (H) being contradicted first.

Q4.8 Base-tiling equality versus persistence. `Keep base-tiling equality distinct from persistence to a later tiling.`[C:37]
The connectivity premises hab, hfb and hconn are in the base tilings T_u = T_v (NP1, NP5); the role sides live in
T_{i+3}. Nowhere is K taken to be a curve of T_{u+3}, nor T_{u+3} to agree with T_u beyond the untouched cells. What
crosses offsets is: the tiles of untouched cells (KT iter_tile; tile_unchanged_of_untouched), labels at half-edges off
the intervening origin curves (NP19), and δ itself through the label shift. T_{v+k} = T_{u+k} for k ≤ ρ comes from the
field relation, not from base-tiling equality.

(NP29) For m ≤ ρ, the T_{u+m} curve through any half-edge of K misses the mirror line: otherwise blank_axis_zero at
u + m and v + m (one configuration, the half-edge off Γ_{u+m} = Γ_{v+m}) and NP19 would give h_u(K) = 0 = h_v(K). At
m = ρ + 1 the tilings differ (StoppedShadow.lean:176) and the condition is one-sided.

(NP30) Domain transfer. Node7Domain(v) = Node7Domain(u) at every cell, for every ρ ≥ 3: the pass counts at v + 3 by
the field relation at k = 3 ≤ ρ; Γ_v, Γ_{v+1}, Γ_{v+2} by NP1 and NP2; Π_v = Π_u by companion agreement at k = 1 < ρ.
Node11Domain(v) = Node11Domain(u) for ρ ≥ 4, using in addition companion agreement at k = 3 < ρ. At ρ = 3 the node-11
transfer is not established (EP `The witness of each case lies in its domain at u (both) and at v (subagent), established for these witnesses only`[M2:docs/m2_verifier_repair_terminal_contact_report.md:112]).

## 4. Verdict by case

In every case the chain ends in the first unsupported implication retained from the earlier audit,
`First unsupported implication (OPEN; both): BlankReturnDataEq u v ⟹ h_u(K) = h_v(K), which would contradict δ(K) = 1.`[M2:docs/m2_verifier_repair_terminal_contact_report.md:137]
written exactly as (E_K) at the named half-edge ⟨x, b⟩ (§2.6): (H) ⟹ (E_K) is not established.
`State the quantifiers for any exclusion.`[C:39] `Identify precisely which terminal pairs a successful argument excludes.`[C:23]

### ρ = 3

Chain. (H) (§1) → x a contact cell, the node-7 F3 witness (NP8); its role arc is its contact side (NP9) → F2 at k = 2:
δ⟨x, a⟩ = 0, h_u⟨x, a⟩ = 0, δ⟨x, b⟩ = 1 → K, δ = 1 on K (§2.4) → anchors: B1 to B3 and C off K at u and at v (Q2.2,
NP12); D off K (NP13); every node-7 E anchor off K (NP20); node-11 E on K at most in one history, with value 1 there
(NP26); a one-sided companion anchor at x itself, in the history that exchanges x (NP25).
End. The first unsupported implication (E_K), and the strictly weaker necessary conditions: K misses the mirror line,
as do the T_{u+m} curves through K for m ≤ 3 (NP13, NP29); K avoids Γ_{u+k} for k ≤ 3, every lap-(u + k) companion for
k ≤ 2, and every companion attached at one offset m ≤ 4 in both histories (NP24); every node-11 E instance on K lies in
the history whose label on K is 1 (NP26); the decision cells on K are contact cells met on their other arc, or
node-11 cells as in Q2.7 (NP14).
Exclusions and their quantifiers. Kind level: every node-7 E anchor, of either history, has a curve other than K
(NP20). Class level: every common fossil half-edge is off K (NP27); no pair of E instances from the two histories lies
on K (NP28). These exclude configurations, quantified over every terminal pair with ρ = 3 and every K built as in §2;
they exclude no pair. Which pairs a successful argument would exclude: an argument proving from (H) any one of — K
meets the mirror line; K contains a half-edge of Γ_{u+k} (k ≤ 3) or of a companion attached at one offset m ≤ 4 in
both histories; K carries node-11 E instances in both histories; K passes an anchor cell of B1, B2, B3 or C — excludes
every terminal pair with ρ = 3 for which it is proved. As every collision with ρ ≤ 4 is terminal (EP
`every collision with ρ ≤ 4 is terminal`[M2:docs/m2_verifier_repair_terminal_contact_report.md:84]; KT
`BlankReturnDataEq (i + 2) (j + 2) → 5 ≤ τ := by`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Slide.lean:74]), an
argument for all ρ = 3 pairs excludes every ordered odd collision with least offset 3 and, through terminal_sliding
(δ and M kept, τ_r + 2r = τ), every collision whose terminal pair has least offset 3. None is established: no terminal
pair is excluded.

### ρ = 4

Chain. x a node-11 witness, contact cells included (NP10); s on a lap-(u + 3) companion → F2 at k = 3: δ⟨x, s⟩ = 0,
h_u⟨x, s⟩ = 1, δ⟨x, b⟩ = 1 → K → B1 to B3 and C off K at u and v; D off K; node-7 E off K (NP20); node-11 E off K in
both histories (NP22). (NP31) No anchor of the library — B1, B2, B3, C, D or E — applies to K at u or at v (a cache hit returns a label whose soundness is presupposed). No node-7 cell is on K, and every decision cell on K is a node-11 witness met on
its other arc (NP14, NP15). K meets no companion of offset ≤ 3; if x is a contact cell, K carries the one-sided
companion anchor of NP25 at offset 4 (value 0 in the history that exchanges x).
End. The first unsupported implication (E_K). Under (H) no base-return anchor can supply it; a proof would need
information of another kind (anchors or records at later returns, which involve data whose equality terminality
denies, or a non-local argument), none of which is in hand.
Exclusions: as at ρ = 3, quantified over every node-11 witness x and every admissible b (indeed over every curve of
supp δ); no terminal pair is excluded. A successful argument for all ρ = 4 pairs would exclude every collision with
least offset 4 (terminal by Slide.lean:74) and every collision whose terminal pair has least offset 4.

### ρ ≥ 5

Chain as for ρ = 4 (F2 at k = 3 < ρ; NP22 needs only ρ ≥ 4), with the same anchor statement (NP31). The witness: for
odd ρ it is not a contact cell (NP11, EP line 133); for even ρ ≥ 6 OPEN. The contact cells carry one-sided companion
anchors on their own curves K_c (NP25); none is known to meet K.
End. The first unsupported implication (E_K). No exclusion. A successful argument for every terminal pair of all three
cases would exclude every terminal pair and hence, through terminal_sliding, every ordered odd collision with equal
data: it would settle odd blank-return data injectivity (as the earlier report notes, line 141).

### Overall

Inconclusive (`An inconclusive result with a precise missing implication is a complete hand-back.`[C:23]). Retained
from the corrected B5 and B7: `**The audit derives no shared anchor E that forces h_u(K) = h_v(K) from the equal base records**`[M2:docs/m2_verifier_repair_terminal_contact_report.md:129],
and the first unsupported implication (`Retain the corrected B5/B7 conclusion wherever the argument gives no stronger result.`[C:39]).
Stronger, NP: B7's `and it does not show that route closed`[M2:docs/m2_verifier_repair_terminal_contact_report.md:139]
is superseded for ρ ≥ 4 — under (H) no anchor of any kind applies to K at the base returns (NP31) — and at ρ = 3 the E
route is one-sided (NP26, NP28). B5's `At ρ = 3 the lap-(u + 3) and lap-(v + 3) companions are not known to agree (B4), so a side f satisfying hf in both histories is not given.`[M2:docs/m2_verifier_repair_terminal_contact_report.md:129]
is sharpened: a side f satisfying hf in both histories with ⟨z, f⟩ on K is impossible under (H) (NP27). Closing a
route is not an exclusion.

## 5. Circularity

- Against the desired equality. (E_K) is written in §2.6 and never assumed. Every exclusion above has the form
  "configuration P, together with (H), gives (E_K) or δ = 0 on a half-edge of K"; the conclusion "not P" is
  conditional on (H).
- Against injectivity or determination. No step assumes either (as the earlier audit: `no step assumes injectivity or determination`[M2:docs/m2_verifier_repair_terminal_contact_report.md:141]);
  in particular nothing assumes that equal data determine the labels — that is the open question.
- Against using the unequal successor data as equal. The only successor facts used are KT consequences of the base
  data — the field relation (k ≤ ρ), equal visited sets (k ≤ ρ + 1), the label shift (k ≤ ρ + 1), agreement of
  companions, sites and exchange sets (k < ρ) — and, per history separately, node7_exchange_history and F1. The
  equality of the records at u + 2 and v + 2, which terminality denies, is never used; the equal tilings, visited sets
  and rotors at u + 2 and v + 2 are true and are used (NP3).
- One-history values. By NP4, a derivation from (H) without u < v of a value of h_u on K would, applied to the
  exchanged pair, give the same value of h_v, i.e. (E_K). The one-sided anchors of NP25 and NP26 are not derived to
  hold; they describe what (H) allows, and in each the history is fixed by data (the parity of σ_u at a mask cell)
  that the base records do not contain.
- No freely labelled configuration is presented. The ρ = 3 node-11 configuration of NP26 is a description of what the
  hypotheses permit, not a construction, and no reachability from blank is claimed.

## 6. New deductions and candidate lemmas

All of NP1 to NP31 are NP (paper deductions of this pass, not kernel-checked); each is stated where it is derived and
listed in blind_claims.txt. NP1–NP4: §1; NP5–NP7: §2; NP8–NP11: §3.1; NP12–NP17: §3.2; NP18: §3.3; NP19–NP30: §3.4; NP31: §4. Among them, NP21 is the
EP of the earlier report's line 108 made explicit as a reading of F2's kernel-checked proof; NP11 re-derives EP B6 by
another route; NP12 re-derives the v side of the B1–B3 and C exclusions without the symmetric premise.

Candidate lemmas (prose only, no Lean written). Common hypotheses: u % 2 = 1, v % 2 = 1, BlankReturnDataEq u v,
FirstSinglePass u v ρ; no terminality is needed for CL1 to CL5.
- CL1 (companion contact on the support; NP24). If labelDifference u v q = 1 and m ≤ ρ + 1, then OnCompanion
  (lapIter (u + m) Parity.blank) q implies historyParity Parity.blank blank_blockAligned u q = natParity m, and q is not
  on companions attached at offset m in both histories. Dependencies: companion_history_label (private in MaskArcs:
  export it or restate it), labelDifference_zero_on_gamma, historyParity_blank_const_off_gamma, field_shadow_upto,
  onGamma_toggleOn, labelDifference_shift.
- CL2 (the support avoids the E role arcs; NP20, NP22). For i ∈ {u, v} and every instance of the premises of
  node7_E_history at i, labelDifference u v ⟨y, b⟩ = 0; if moreover 4 ≤ ρ, the same for node11_E_history.
  Dependencies: labelDifference_zero_on_gamma, field_shadow_upto, onGamma_toggleOn, onCompanion_toggleOn, zero_below,
  CL1, AdmissibleChange.constant_on_connected.
- CL3 (the support misses the mirror line; NP13). labelDifference u v q = 1 implies ¬ MeetsLine (tiling (lapIter u
  Parity.blank)) q. Dependencies: blank_axis_zero, gamma_zero of labelDifference_admissible, NP1.
- CL4 (domain transfer; NP30). Node7Domain Parity.blank v = Node7Domain Parity.blank u; if 4 ≤ ρ,
  Node11Domain Parity.blank v = Node11Domain Parity.blank u. Dependencies: field_shadow_upto, zero_below, the toggle
  lemmas of §1.4, the rotor equality of BlankReturnDataEq.
- CL5 (label persistence on the support; NP19). labelDifference u v q = 1 and m ≤ ρ + 1 imply
  historyParity … (u + m) q = historyParity … u q, and the same at v.
- CL6 (no base anchor on the support, ρ ≥ 4; NP31): the conjunction of CL2, CL3 and the B1–B3/C exclusions at u and v.
  It would state a negative fact about sufficiency results, not an exclusion of any pair.

## 7. What I could not establish, and where I was unsure of a source

1. Whether (H) forces any configuration of §4's lists (K meeting the mirror line; a half-edge of K on a companion
   common at one offset; node-11 E instances on K in both histories; an anchor cell of B1–B3/C on K): OPEN — each is
   the original problem in another form. What would settle it: a proof that the base data determine, at a cell of K,
   a property that differs between the histories exactly when the labels on K differ.
2. Node11Domain(v) = Node11Domain(u) at ρ = 3: not established.
3. Whether, at ρ = 3, a node-11 E instance on K actually occurs (in the history whose label on K is 1): neither shown
   nor excluded; consistent with (H).
4. Even ρ ≥ 6: whether an F3 witness can be a contact cell: OPEN (as in EP B6).
5. Anchors at returns u + k with 0 < k ≤ ρ + 1, other than the observation at u + 2, D in the tilings T_{u+m}, and the
   F1 companion contacts: not examined. Their premises involve laps beyond offset ρ, where the stopped shadow ends; what
   would settle them is a case analysis of B1–B3, C and E at the odd returns u + 2j ≤ u + ρ + 1, with NP19 carrying
   values back to base u.
6. Whether the base record realises the return v and whether one rotor oracle is correct at both returns (NP18): not
   established — I did not read how W σ₀ (returnTime …) relates to lapIter i blank (Lookups.lean:151), nor check the N
   and π domains of RealisesArcs field by field. No verdict depends on it.
7. Names. I read Parity.blank in the Highways modules and blank inside the namespace TurmiteLean.Parity (AxisZero,
   the blank theorems of DecisionDomains) as the same constant; a Lean run would confirm it and was not permitted. The
   F2 and F3 statements apply the DecisionDomains definitions at Parity.blank, consistent with this reading.
8. companion_history_label (F1) is private in MaskArcs.lean. It is kernel-checked as part of that module, but my uses
   at offsets other than F2's (u + m and v + m for m = ρ and ρ + 1) rest on its statement, which has no collision
   hypothesis and holds at every return index; a Lean step would need it exported or restated.
9. Reflection symmetry of δ (whether K comes with a mirror twin) was not examined.
10. Sources. After the compaction of my context I did not re-open docs/m2_plateau_mask_arcs_slide_failure_report.md,
    and no claim here rests on it. The reports m2_plateau_first_contact_report.md and
    m2_plateau_terminal_sliding_report.md were not opened; the earlier paper results are cited through the reviewed B
    part. The equivalence "two arcs carry different δ ⟹ mask" (§2.7) rests on the docstring
    `the cells whose two entry sides (one per arc) carry different changes.`[M2:TurmiteLean/Parity/AdmissibleChange.lean:77]
    and on the entry-pair reading of a kernel-checked proof, not on a stated theorem.
