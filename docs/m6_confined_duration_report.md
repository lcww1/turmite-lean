# Strict duration bounds for confined actual-walk intervals, with a corner-excluded carrier (m6-confined-duration)

Status: **COMPLETE within its bounded scope** (written 2026-11-12 from 21:38 GMT). Every commissioned statement closed
EXACTLY as stated — the definitions [D1] `symbolBits`, [D2] `arrivalHeadingBit`, [D3] `carrierCode`, [D4]
`CornerExcludedCarrier` and the theorems [S1]–[S29] of the brief's §9, inserted into the modules by script from the
brief and checked by the layer-(i) conformance — with no added or dropped hypothesis, no weakening, no helper lemma and
no further definition. **KERNEL-CHECKED**: a declaration of this milestone, verified by its single verifier run
(21:26:53–21:29:14, exit 0); **CANDIDATE**: unproved. `OddBlankReturnDataInjective` is neither proved nor refuted.

Provenance. The commission and the orchestrating session's facts (its first clock reading 20:32:52 with its preflight,
the commission file written 20:33:16, the baseline hashed by 20:33:37) are recorded in
`docs/m6_confined_duration_instruction_verbatim.md`. The branch `lean/m6-confined-duration-2026-11-12` was created by
the orchestrating session from 25ce4bea… at 20:33:47 GMT (reflog `branch: Created from HEAD`), alone in its own
command; the brief assigned no branch command to this agent. The orchestrating session's scratch probes (`lake env lean`
inside the repository; nothing written into it) were two statements-only probes (20:41:14–20:41:17 and
20:51:47–20:51:51; exit 0, no diagnostic; 29 propositions, the four definition texts as scratch definitions) and one
finite-table probe (20:41:43–20:41:44) in which it checked the three finite tables [S1], [S2], [S3] and the power
identity `∀ m, 2 ^ (2 * m) = 4 ^ m` in scratch `example`s; no walk-level statement ([S4]–[S29]) was proved by it. This
agent's preflight, 20:53:19 GMT: toplevel `/Users/liamwelsh/Claude/turmite-lean`, HEAD 25ce4bea… on the branch, the
unfiltered porcelain exactly 17 lines, all `??`, `lean --version` `Lean (version 4.34.1, …)`; by 20:54:57 the
destinations absent, the inputs confirmed by size and sha256, the baseline confirmed (6,107 signatures, 10,740 kernel
records, 60 archives with 555 files OK, 4,782 tracked files OK). The record was written at 20:55:36 and placed with one
`cp` at 20:55:44 (its 122-line tail byte-identical to the commission file). Protected trees:
`/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` are no input of this milestone; no file
there is cited or used by this report or its evidence. Toolchain: the pin is `leanprover/lean4:v4.34.1`;
`lean --version` printed 4.34.1 inside the repository (20:53:19) and inside the `scripts/verify.sh` replica (21:32:12),
and `toolchain.txt` records Lean 4.34.1 and Lake 5.0.0. Conduct (one Bash call per message, the leading `cd`, `git -C`,
`python3 -I`) is audited by the orchestrating session from the transcript; this report makes no self-assessment of it.

## §0 The correction (item 1, done first)

`docs/m6_corner_avoidance_report.md` received one `cat … >>` of a 30-line, 2,997-byte scratch text (a blank line, then
the section; sha256 b819bb5f…2a3a), alone in its command, after 21:00:38 and before 21:00:50 (it printed no time):
34,317 → 37,314 bytes, 378 → 408 lines, sha256 ff978ada…b8a0 → eaf71737…06a4. At 21:00:38 the file was identical to
the baseline blob (`git -C … show 25ce4bea…:docs/m6_corner_avoidance_report.md`); at 21:00:50 `head -c 34317` was
`cmp`-identical to that blob and `tail -c +34318` to the checked text (30 insertions, no deletion). The heading is the
prescribed one; the section has 26 non-blank lines, each of at most 120 characters (counted with `python3 -I`).

What it records, verified by this agent's own reading (`transcript_item1.py`, `python3 -I`) of the orchestrating
session's byte copy of the previous agent's transcript (sha256 e9c59265…6d0a; 207 Bash calls numbered from #0; times
GMT 2026-11-11, as submitted unless a call's own `date -u` line is named):
1. The failed output redirection at 22:49:42 (#137, submitted 22:49:34) prevented the verifier from starting: its target
   lay in a directory `scratch` that did not exist; the result reads `(eval):1: no such file or directory` and
   `exit=1`; at 22:49:56 (#138) the destination was absent and the statements file unchanged; the verifier then ran
   (#140). "Typing error" (and "mistyped") describe the agent's explanation — its clock entry (#139) says "my typo" and
   names another path — not something the transcript shows. The hand-back disclosed this failure ("a typo").
2. The failed patch-script attempt at 23:09:44 (#178) stopped on an assertion at its line 8, before its first write
   (line 12); the corrected patch ran at 23:10:11 (#180). The hand-back disclosed it (without a time); the report did
   not.
3. The citation-check failures at 23:10:22 (#181) and 23:10:42 (#182), with the checker edited by script between them
   (inside #182), each `CITATION CHECK FAIL` with exit 1 on the scratch draft; the cited run passed at 23:12:41 (#190).
   Neither the report nor the hand-back mentions them (the hand-back has no `23:10` and no failed citation run); the
   orchestrating session's review of the transcript found them.
4. `origin_not_corner_of_common_visited` (CornerAvoidance.lean:133) is an additional corollary beyond the original
   commission: item 5 of `docs/m6_corner_avoidance_instruction_verbatim.md` asks for the corner theorem and the
   `BlankReturnDataEq` corollary, and that record contains no `origin` (a `grep -c` count 0); the orchestrating
   session's brief (sha256 d796df20…dc4b) added it as [S28]. It is valid, kernel-checked, and retained unchanged.
Each point agrees with the orchestrating session's review as relayed in the brief. The commission calls all four the
hand-back's disclosures; the correction states that the hand-back contains items 1 and 2 only.

This agent's own chronology (`clock.txt`, `rounds.txt`): before the append it ran Lean only as `lean --version` at the
preflight (20:53:19); no `#check` probe, no Lean text. The first Lean text of items 2–5 is the hand-written template
`templates/CarrierCode.lean.tmpl` (module text, docstrings and proofs; `@@D1@@`–`@@D3@@`, `@@S1@@`–`@@S8@@`
placeholders), written at 21:10:21; the other three templates followed by 21:10:54, 21:11:12 and 21:11:39;
`gen_modules.py` wrote the four modules and the combined draft `combined_r01.lean` at 21:11:56; the first compilation,
round r01, ran 21:12:05–21:12:08. All of it followed the append.

## §A The finite encoding (item 3; `CarrierCode.lean`)

Printed forms below are the layer-(i) `#check` output (`TurmiteLean` and `TurmiteLean.Parity` open), each after its
label, whitespace re-wrapped to this report's width; `theorem_statements.txt` carries the same statements with full
names (check (a)). The definitions, as in the module and in §9:

```lean
def symbolBits (w : WalkerState) (x : Cell) : List Nat :=
  [(w.symbols x).val, (w.symbols x).val / 2].map (· % 2)

def arrivalHeadingBit : Side → Nat
  | Side.north => 0
  | Side.east => 0
  | Side.south => 1
  | Side.west => 1

def carrierCode (L : List Cell) (w : WalkerState) : Nat :=
  L.idxOf w.cell + L.length * (arrivalHeadingBit w.heading + 2 * bitValue (L.flatMap (symbolBits w)))
```

The code of a state w relative to a list L (m = L.length) is the head's position in L, plus m times the sum of one
heading bit and twice the binary value of the 2m symbol bits of the entries of L: below 2 * m * 4 ^ m when the head is
in L (m positions, two headings, 4 ^ m symbol patterns). The code counts the head's position, two headings and
four-valued symbols on L: it contains no visited bit and no crossing-counter bit. It is not the reviewed `projCode`
(FiniteProjection.lean:127, two heading bits and seven bits per cell, bound m * 2 ^ (7 * m + 2)), which no proof here
uses. The three definitions are plain functions used inside proofs as a counting device, not an interface, a generator
or a procedure.

```
[S1] ∀ (odd : Bool) (h : Side), entryB odd h.opposite = true → (h = if odd = true then Side.east else Side.north) ∨ h =
  if odd = true then Side.west else Side.south
[S2] ∀ (odd : Bool) (h h' : Side), entryB odd h.opposite = true → entryB odd h'.opposite = true → arrivalHeadingBit h =
  arrivalHeadingBit h' → h = h'
[S3] ∀ (h : Side), arrivalHeadingBit h < 2
[S4] ∀ (σ₀ : SymbolField) (n : Nat), ((W σ₀ n).heading = if oddColour (W σ₀ n).cell = true then Side.east else
  Side.north) ∨ (W σ₀ n).heading = if oddColour (W σ₀ n).cell = true then Side.west else Side.south
[S5] ∀ (w : WalkerState) (L : List Cell), (List.flatMap (symbolBits w) L).length = 2 * L.length
[S6] ∀ (w : WalkerState) (L : List Cell), bitValue (List.flatMap (symbolBits w) L) < 4 ^ L.length
[S7] ∀ (L : List Cell) (w : WalkerState), w.cell ∈ L → carrierCode L w < 2 * L.length * 4 ^ L.length
[S8] ∀ (L : List Cell) (w w' : WalkerState), w.cell ∈ L → w'.cell ∈ L → carrierCode L w = carrierCode L w' → w.cell =
  w'.cell ∧ arrivalHeadingBit w.heading = arrivalHeadingBit w'.heading ∧ ∀ (x : Cell), x ∈ L → w.symbols x = w'.symbols
  x
```

- `arrival_heading_cases` (CarrierCode.lean:53), `arrivalHeadingBit_injective` (CarrierCode.lean:59) and
  `arrivalHeadingBit_lt_two` (CarrierCode.lean:65): closed finite tables over `Bool` and `Side`, by
  `cases … <;> decide` (8, 32 and 4 cases): at each colour the two Arrival-compatible headings get the bits 0 and 1.
- `W_heading_cases` (CarrierCode.lean:71): [S1] at the head cell's colour, with Arrival DERIVED on the actual walk by
  `arrival_W` (NonRepetition.lean:54) — two headings, not four unrestricted ones.
- `symbolBits_flatMap_length` (CarrierCode.lean:79) and `symbolBits_value_lt` (CarrierCode.lean:89): 2m bits, value
  below 4 ^ m by `bitValue_lt` (FiniteProjection.lean:74) and `Nat.pow_mul`.
- `carrierCode_lt` (CarrierCode.lean:101): the bound 2 * m * 4 ^ m (`Nat.mul_le_mul_left` and `omega`).
- `carrierCode_decode` (CarrierCode.lean:117): equal codes of two states with heads in L give equal cells, equal heading
  bits and equal symbols on L — the reviewed `projCode_injective` route (`% L.length` and `/ L.length`,
  `bitValue_injective` (FiniteProjection.lean:84), blockwise `List.append_inj`, `Fin.ext` with `omega`); no walk.

## §B The finite-carrier duration theorem (items 2–3; `ConfinedDuration.lean`)

The start field σ₀ is arbitrary; the only hypothesis on [a, b] is confinement on the CLOSED interval,
`∀ n, a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L`. No closed pose, endpoint rotor equality, block alignment, finite initial
support, visited-set equality or oddness is assumed.

```
[S9] ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), (∀ (n : Nat), a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) → ∀ (x : Cell),
  ¬x ∈ L → ∀ (k : Nat), a + k ≤ b → departureCount σ₀ a k x = 0
[S10] ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), (∀ (n : Nat), a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) → ∀ (x : Cell),
  ¬x ∈ L → ∀ (n : Nat), a ≤ n → n ≤ b → (W σ₀ n).symbols x = (W σ₀ a).symbols x
[S11] ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), (∀ (n : Nat), a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) → ∀ (p q :
  Nat), a ≤ p → p ≤ b → a ≤ q → q ≤ b → carrierCode L (W σ₀ p) = carrierCode L (W σ₀ q) → (W σ₀ p).cell = (W σ₀ q).cell
  ∧ (W σ₀ p).heading = (W σ₀ q).heading ∧ (W σ₀ p).symbols = (W σ₀ q).symbols
[S12] ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), (∀ (n : Nat), a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) → ∀ (p q :
  Nat), a ≤ p → p < q → q ≤ b → carrierCode L (W σ₀ p) ≠ carrierCode L (W σ₀ q)
[S13] ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), a ≤ b → (∀ (n : Nat), a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) → 0 <
  L.length
[S14] ∀ (σ₀ : SymbolField) (a b : Nat), a ≤ b → ¬∀ (n : Nat), a ≤ n → n ≤ b → (W σ₀ n).cell ∈ []
[S15] ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), a ≤ b → L.Nodup → (∀ (n : Nat), a ≤ n → n ≤ b → (W σ₀ n).cell ∈
  L) → b - a + 1 ≤ 2 * L.length * 4 ^ L.length
[S16] ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), a ≤ b → L.Nodup → (∀ (n : Nat), a ≤ n → n ≤ b → (W σ₀ n).cell ∈
  L) → b - a < 2 * L.length * 4 ^ L.length
[S17] ∀ (σ₀ : SymbolField) (a : Nat) (L : List Cell), L.Nodup → (W σ₀ a).cell ∈ L → a - a + 1 ≤ 2 * L.length * 4 ^
  L.length
```

- `outside_carrier_no_departure` (ConfinedDuration.lean:37): by induction on k with `departureCount_succ_of_ne`
  (IntervalVisits.lean:54) — the head at a + k lies in L, hence not at x: the actual absence of departures.
- `outside_carrier_symbols_stable` (ConfinedDuration.lean:54): that absence and VISITS, `W_symbols_interval`
  (IntervalVisits.lean:103). The stability outside L is DERIVED; nothing about the field outside L is assumed.
- `carrierCode_eq_core_state` (ConfinedDuration.lean:69): [S8] gives the cells, the heading bits and the symbols on L;
  the headings are equal by [S2] with `arrival_W` at both times; the FULL symbol fields by `funext`, on L from [S8] and
  outside L from [S10] (both sides equal the value at time a).
- `confined_codes_distinct` (ConfinedDuration.lean:90): [S11] against `core_state_no_repeat` (NonRepetition.lean:235).
- `confined_carrier_length_pos` (ConfinedDuration.lean:98): m > 0, derived from confinement;
  `empty_carrier_not_confining` (ConfinedDuration.lean:104): the impossible empty carrier, explicitly.
- `confined_interval_states_le` (ConfinedDuration.lean:112): the b − a + 1 states at the times a, …, b — both endpoint
  states — have pairwise different codes ([S12]) below N = 2 * m * 4 ^ m ([S7]); if N ≤ b − a, `bounded_pigeonhole`
  (FiniteProjection.lean:441) applied to k ↦ the code at a + k gives two equal codes at a + p < a + q ≤ b, against
  [S12]. `confined_interval_duration_lt` (ConfinedDuration.lean:124): the strict bound b − a < N;
  `confined_single_time` (ConfinedDuration.lean:131): the case a = b.

The general theorem holds for an arbitrary start field and counts the states at both endpoints. The hypothesis
`L.Nodup` belongs to the commissioned statements but is not used by the proof (bound as `_` in [S15]): a list with
repetitions satisfies the same inequality with its own, larger length, so duplicate-freeness only makes m the number of
cells. No finite-state cardinality, code injectivity or outside-field equality is assumed: each is proved.

## §C Equal-visited-set blank returns (item 4; `EqualVisitedDuration.lean`)

T_k is `returnTime blank blank_blockAligned.finiteRotorSupport k` (printed `returnTime blank ⋯ k`) and V_k is
`visitedIter k blank emptyVisited`; L presents V_i when `∀ x, visitedIter i blank emptyVisited x = true ↔ x ∈ L`.

```
[S18] ∀ (j : Nat), 0 < j → ∀ (n : Nat), n ≤ returnTime blank ⋯ j → visitedIter j blank emptyVisited (W blank n).cell =
  true
[S19] ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited → 0 < i
[S20] ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited → ∀ (L : List Cell), (∀
  (x : Cell), visitedIter i blank emptyVisited x = true ↔ x ∈ L) → ∀ (n : Nat), returnTime blank ⋯ i ≤ n → n ≤
  returnTime blank ⋯ j → (W blank n).cell ∈ L
[S21] ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited → ∀ (L : List Cell),
  L.Nodup → (∀ (x : Cell), visitedIter i blank emptyVisited x = true ↔ x ∈ L) → returnTime blank ⋯ j - returnTime blank
  ⋯ i < 2 * L.length * 4 ^ L.length
[S22] ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited → ∃ L, L.Nodup ∧ (∀ (x
  : Cell), visitedIter i blank emptyVisited x = true ↔ x ∈ L) ∧ returnTime blank ⋯ j - returnTime blank ⋯ i < 2 *
  L.length * 4 ^ L.length
```

- `blank_head_visited_upto_return` (EqualVisitedDuration.lean:34): `head_visited_upto_return` (BoundedReturns.lean:189)
  rewritten by `W_returnTime_visited` (Returns.lean:203), 0 < T_j by `returnTime_pos_iff` (BoundedReturns.lean:91); the
  closing arrival n = T_j is included.
- `equal_visited_returns_index_pos` (EqualVisitedDuration.lean:44): the zero-return issue, through the existing
  visitedness facts — at i = 0 the head cell at time 0 would lie in V_j = V_0, against `not_visited_at_zero`
  (ContactIndex.lean:56). No theorem here assumes 0 < i.
- `equal_visited_returns_confined` (EqualVisitedDuration.lean:54): confinement on the CLOSED interval [T_i, T_j],
  derived (membership needs only n ≤ T_j; the lower bound T_i ≤ n is carried, unused).
- `equal_visited_returns_duration_lt` (EqualVisitedDuration.lean:65): [S16] at the blank start with a := T_i and
  b := T_j (`returnTime_lt_of_lt`, BoundedReturns.lean:72) and the confinement of [S20]; no rotor equality, oddness
  or stored-record equality. `equal_visited_returns_duration_bound` (EqualVisitedDuration.lean:77): the presentation
  exists by the reviewed visited-finiteness result `exists_nodup_visited_list` (CriterionFinite.lean:68).

This bounds the actual duration T_j − T_i of a hypothetical interval between two returns with one visited set; it does
not bound T_i, T_j or the return indices, and it says nothing about whether such i < j exist. It is not the older
bounded-representative theorem `bounded_representative` (BoundedReturns.lean:266):

| | this milestone, [S21] | `bounded_representative` |
|---|---|---|
| hypotheses | i < j, V_i = V_j; L duplicate-free, presenting V_i | one return j; L presenting its visited set |
| counted | head position, two headings, symbols on L | symbols, visited bits, crossing parities on L; heading |
| bound | T_j − T_i < 2 * m * 4 ^ m | T_j' < m * 2 ^ (7 * m + 2) + 1 |
| bounded | the actual duration between returns i and j | the time of a representative return j' ≡ j (mod 2) |

## §D The corner-excluded carrier (item 5; `CornerExcludedDuration.lean`)

Assume in addition the equality of the full rotor fields at i and j. The carrier A is the semantic predicate [D4]
applied to V_i:

```lean
def CornerExcludedCarrier (D : Cell → Bool) (c : Cell) : Prop :=
  D c = true ∧ ¬ IsCornerCell D c
```

```
[S23] ∀ (D : Cell → Bool) (c : Cell), CornerExcludedCarrier D c ↔ D c = true ∧ ¬IsCornerCell D c
[S24] ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited → (∀ (x : Cell),
  rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) → ∀ (n : Nat), returnTime blank ⋯ i ≤ n → n ≤ returnTime
  blank ⋯ j → CornerExcludedCarrier (visitedIter i blank emptyVisited) (W blank n).cell
[S25] ∀ (i : Nat), ∃ K, K.Nodup ∧ ∀ (x : Cell), CornerExcludedCarrier (visitedIter i blank emptyVisited) x ↔ x ∈ K
[S26] ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited → (∀ (x : Cell),
  rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) → ∀ (K : List Cell), (∀ (x : Cell), CornerExcludedCarrier
  (visitedIter i blank emptyVisited) x ↔ x ∈ K) → K ≠ []
[S27] ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited → (∀ (x : Cell),
  rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) → ∀ (K : List Cell), K.Nodup → (∀ (x : Cell),
  CornerExcludedCarrier (visitedIter i blank emptyVisited) x ↔ x ∈ K) → returnTime blank ⋯ j - returnTime blank ⋯ i < 2
  * K.length * 4 ^ K.length
[S28] ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited → (∀ (x : Cell),
  rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) → ∃ K, K.Nodup ∧ (∀ (x : Cell), CornerExcludedCarrier
  (visitedIter i blank emptyVisited) x ↔ x ∈ K) ∧ K ≠ [] ∧ returnTime blank ⋯ j - returnTime blank ⋯ i < 2 * K.length *
  4 ^ K.length
[S29] ∀ (i j : Nat), i < j → BlankReturnDataEq i j → ∀ (K : List Cell), K.Nodup → (∀ (x : Cell), CornerExcludedCarrier
  (visitedIter i blank emptyVisited) x ↔ x ∈ K) → K ≠ [] ∧ returnTime blank ⋯ j - returnTime blank ⋯ i < 2 * K.length *
  4 ^ K.length
```

- `cornerExcludedCarrier_iff` (CornerExcludedDuration.lean:41): a member of V_i that is not a corner of V_i
  (`IsCornerCell` (CornerCells.lean:28)), by `Iff.rfl`.
- `collision_head_mem_carrier` (CornerExcludedDuration.lean:47): every head position throughout the CLOSED interval
  [T_i, T_j] lies in A. Membership in V_i by [S18] and V_i = V_j. For n < T_j the head is not at a corner by the
  reviewed `corner_avoidance` (CornerAvoidance.lean:87). n = T_j is handled separately: `atOrigin_W_returnTime`
  (Returns.lean:225) at j and at i (the common return pose) makes the head cell at T_j the head cell at T_i, an already
  covered time (T_i ≤ T_i < T_j). Not through `origin_not_corner_of_common_visited`. The closing arrival is included in
  this state-counting result although it stays excluded from departure counts.
- `exists_cornerExcludedCarrier_presentation` (CornerExcludedDuration.lean:76): a duplicate-free K presenting A, by
  `exists_nodup_visited_list`, `exists_exact_list_of_cover` (CriterionFinite.lean:50) and `exists_nodup_presentation`
  (FiniteProjection.lean:482): a classical existence proof, not a carrier generator.
- `corner_excluded_carrier_nonempty` (CornerExcludedDuration.lean:86): the head cell at T_i lies in A, so K ≠ [].
- `corner_excluded_duration_lt` (CornerExcludedDuration.lean:99): [S16] with the confinement from [S24];
  `corner_excluded_duration_bound` (CornerExcludedDuration.lean:111): [S25]–[S27];
  `corner_excluded_duration_of_blankReturnDataEq` (CornerExcludedDuration.lean:123): `obtain ⟨hV, hrot, _⟩`, the
  stored-record conjunct unused.

A is a finite confinement carrier, not an asserted authentic visited set. Corners are deleted once: no statement nests
the predicate and corner deletion is not iterated; no blank-return corner-symbol theorem is applied to A. These are
semantic existence and duration theorems, not an executable carrier generator, an index-recovery procedure or a
modification of the oracle interface.

| audit point (commission) | settled by |
|---|---|
| arbitrary start fields in the general theorem | [S4], [S9]–[S17] for every σ₀; check (b); Lean control L3 |
| deriving outside-carrier stability | [S9], [S10] (confinement and ¬x ∈ L only), used by [S11]; check (c); L5 |
| two headings from Arrival | [S1]–[S4], [D2]; the bound 2 * m * 4 ^ m; check (d); L2; checker controls 1, 6 |
| both endpoint states and the strict bound | [S15] b − a + 1 ≤, [S16] b − a <, [S17]; check (e); L1, L4; control 2 |
| confinement derived in both return applications | [S20], [S24] proved; [S21], [S27] assume none; check (f); L6, L9 |
| authentic visited set versus reduced carrier | [D4], [S23]–[S29]; check (g); L8; checker control 5 |
| no unnecessary oddness, record or rotor hypotheses | exact hypotheses of [S21], [S27], [S29]; (h); L7; controls 3, 4 |

## §E Proved and open

PROVED (KERNEL-CHECKED, in plain words): for every start field and every interval [a, b] on which the actual head stays
in a duplicate-free finite list of m cells, the cells outside the list keep their symbols, equal codes at two times give
equal head cells, headings and full symbol fields, the b − a + 1 states are pairwise distinct and number at most
2 * m * 4 ^ m, so b − a < 2 * m * 4 ^ m (m > 0; the empty list confines nothing; a = b included). For blank returns
i < j with one visited set: 0 < i, the head stays in that set on [T_i, T_j], and T_j − T_i < 2 * m * 4 ^ m for every
duplicate-free presentation, one of which exists. With equal rotor fields as well, the head stays in the carrier A on
[T_i, T_j], a duplicate-free presentation K of A exists and is nonempty, and T_j − T_i < 2 * |K| * 4 ^ |K|; the same
holds under `BlankReturnDataEq`.

OPEN: whether two distinct odd blank returns with equal permitted data exist (`OddBlankReturnDataInjective`, neither
proved nor refuted; K14 remains a CANDIDATE); whether any i < j with V_i = V_j exists at all; K12; U1. Stop line, in the
commission's terms: no collision is constructed or excluded; corner deletion is not iterated; the C2 and replay budgets
are unchanged; no anchor is implemented; no recovery is integrated into M6/M7; no residual input is eliminated; no
return index is recovered; nothing is evaluated; U1 is unresolved; no Addendum 4 work.

## §Verification

Compile rounds (`rounds.txt`): r01, 21:12:05–21:12:08, the combined draft `combined_r01.lean` with the deliberately
failing `example : ¬ (0 : Nat) = 0 := by decide`: exit 1 with exactly that one error (534:32) — every §9 text
elaborated and every proof closed in this first round; r02, 21:12:36, without it: exit 0, silent; the modules placed
21:12:55; `lake build TurmiteLean.Parity.All` 21:13:03–21:13:05, 227 jobs; `lake env lean` of each module silent
(21:13:24–21:13:26); tail probes, one error each at the probe line (21:13:26–21:13:27; rerun 21:13:42–21:13:43 to
record lean's own exit status, 1). No Lean text needed a fix.

Pre-checks (21:15:12–21:15:47): PASS — no keyword-start continuation line, none of the six forbidden words, no
`if_pos`, `if_neg`, `#eval`, `#reduce` or `example`, no `Decidable`, no `instance`, no `Classical.`, no import of
`TurmiteLean.Parity.All`, none of the older-projection, corner-symbol or record names outside comments;
`BlankReturnDataEq` only in [S29]; the 33 names clash with nothing in the 749 other `.lean` files of the repository
tree (outside `.lake`) nor in the 6,107 prior printed signatures; `#check @` of the 33 names: no diagnostic. `% 2`
occurs outside comments only in [D1] (CarrierCode.lean:36) and in two proof lines of [S8] (CarrierCode.lean:172–173)
decoding the two symbol bits. `decide` occurs at CarrierCode.lean:56 (the 8 goals of [S1]), :62 (the 32 goals of
[S2]) and :67 (the 4 goals of [S3]), closed tables over `Bool` and `Side`, and nowhere else.

Verifier edits 21:16:15 (§Edits); archive baseline 21:16:36: `git -C … ls-files` 555, 555 OK. Refusal rehearsal
(21:17:36–21:17:41, scratch replica, `lake` and `lean` shimmed): `total: 73 ok, 0 failed` — 72 refusals exit 2, the
dangling symlink among them, the newly protected archive in seven spellings, the 59 earlier archives; the control
passed the guard and was stopped by the shim; the replica's docs-tree snapshot 94b2aeb4… unchanged. Dry audit
(21:18:53–21:19:26, scratch root, nothing written to the repository): 6,140 signatures, 10,799 records, the dry
inclusion check PASS; dry layer (i), dry checker and its six controls (21:21:06–21:26:28) as below.

The verifier, ONCE (21:26:53–21:29:14): exit 0, last line `verify_parity: PASS`, zero warning or error lines, 204
`Compiled` lines, `Proof-source scan passed for 206 Lean files.`, signatures 6,107 → 6,140, kernel records 10,740 →
10,799, `Preserved all 548 baseline named signatures and 1198 kernel dependency records.`; its outputs are
byte-identical to the dry run's. The 59 new records: the 33 new declarations, 25 abstracted proofs (such as
`carrierCode_decode._proof_1_1`, inside 12 of the proofs) and the matcher `arrivalHeadingBit.match_1` of [D2]; no
record of an existing name; axiom sets within {`propext`, `Classical.choice`, `Quot.sound`}. Archives after the run
(21:29:33): 555 OK, porcelain and `diff --stat HEAD` over them empty.

Inclusion check (21:29:53, `inclusion_check.py` in the evidence): exit 0 — all 6,107 prior signatures present and
unchanged, the 33 added exactly the new declarations (CarrierCode 3 def + 8 theorem, ConfinedDuration 9,
EqualVisitedDuration 5, CornerExcludedDuration 1 def + 7 theorem), all 10,740 prior records identical; failure test
(21:30:26, one record altered in a scratch copy): exit 1. Layer (i) (21:31:07): the conformance file of the 29 extracted
statements and the four `rfl`-level definition examples, exit 0, 29 printed types, no diagnostic; the Lean-level
negative controls, exit 1 with exactly nine `Type mismatch` errors: L1 [S15] with `b - a + 2 ≤`, L2 [S15] with bound
`L.length * 4 ^ L.length`, L3 [S15] for the blank start only, L4 [S16] with `b - a + 1 <`, L5 [S11] with symbols on L
only, L6 [S21] bounding T_j, L7 [S21] with a rotor hypothesis, L8 [S27] with the visited set as carrier, L9 [S24] with
n < T_j. Layer (ii), `statement_correspondence_check.py` on the repository with this report placed: exit 0, 104 passed,
0 failed (output file statement_correspondence_check_output.txt). Layer (iii), the checker's six negative controls on
scratch copies, each exit 1 with its targeted FAIL lines, the evidence files unchanged: 1 [D2] with
`Side.south => 0`; 2 [S15] with `b - a ≤`; 3 [S15] with a closed-pose hypothesis; 4 [S21] with `i % 2 = 1 →`; 5 [S27]
with the carrier nested; 6 [S16] with the older projection bound (outputs statement_correspondence_negative_control_*).

`scripts/verify.sh` on a fresh replica (21:32:02–21:32:52, both `.lake` excludes, `.lake/build` copied): exit 0, 738
named declarations, 36 Lean files, 1552 audited, 548/1198 preserved; its three regenerated files `cmp`-identical to the
tracked copies. Kernel footprint (21:33:11–21:33:22): no axioms for [D1]–[D4], [S1]–[S3], [S23]; `propext` for [S13],
[S14]; `propext`, `Quot.sound` for [S4]–[S6], [S9], [S10]; all three for the other 18. Tracked baseline (21:33:35):
4,778 of 4,782 OK; exactly four differ — `TurmiteLean/Parity/All.lean`, `docs/m6_corner_avoidance_report.md`
(append-only, §0), `scripts/parity/TheoremStatements.lean`, `scripts/verify_parity.sh`.

Failures and fixes (each logged in `clock.txt` when it happened): 20:58:50, the item-1 draft failed this agent's own
line-length check (one line of 125 characters; rewrapped); 20:59:59, a revised draft failed the same check's line count
(28 non-blank lines; compressed; passed at 21:00:26); 21:16:36, a `cmp` of this agent's archive hash list with the
orchestrating session's reported a difference, in order only (sorted, identical); 21:29:53, a scratch comparison of the
inclusion output with the dry run's used `sed 1,0d`, which drops a line, and exited 1 (rerun with `cmp`: identical);
21:31:08, a `cmp` of the final negative-control output with the dry one reported a difference, in the file path only;
21:40:58, 21:41:35, 21:42:46 and 21:43:08, the report assembler `assemble_report.py` exited 1 on template lines over
120 characters (nine, one, two and one; each rewrapped; it passed at 21:41:57 and, after later edits, at 21:43:22).
The 21:13:42 tail-probe rerun only recorded lean's own exit status. Apart from the deliberate sanity example and the
tail probes no compile round reported an error, and the single verifier run passed.

## §Edits to existing files

`scripts/verify_parity.sh`, exactly four edits (5 insertions, 4 deletions; 152 → 153 lines): (a) the header milestone
list gains `m6-confined-duration` (line 14); (b) the header archive list gains `docs/m6_corner_avoidance_evidence` on
one new line (line 43); (c) the python `historical` list gains `'docs/m6_corner_avoidance_evidence'` as its 60th entry
(same line); (d) the compile loop gains `CarrierCode ConfinedDuration EqualVisitedDuration CornerExcludedDuration`
before `All`. `sh -n` passes; the historical list equals the header list and the orchestrating session's 60 names; the
loop has 204 entries, one per Parity file. `All.lean`: four imports appended (199 → 203 lines, 8,201 → 8,378 bytes).
The corner report: the append of §0. `TheoremStatements.lean`: regenerated by the verifier (6,110 → 6,143 lines).

## §Clock (GMT; from `date -u`)

| step | time |
|---|---|
| brief checked / preflight / record written / placed | 2026-11-12 20:52:54 / 20:53:19 / 20:55:36 / 20:55:44 |
| item-1 reading / drafts / append window and check | 20:56:24–20:58:10 / 20:58:50–21:00:26 / 21:00:38–21:00:50 |
| first Lean text of items 2–5 (`templates/CarrierCode.lean.tmpl`) / first compile round | 21:10:21 / 21:12:05 |
| modules placed and built / pre-checks | 21:12:55–21:13:05 / 21:15:12 |
| verifier edits / archive baseline / rehearsal / dry audit | 21:16:15 / 21:16:36 / 21:17:36 / 21:18:53 |
| verifier start / end / archives after | 21:26:53 / 21:29:14 / 21:29:33 |
| inclusion / failure test / layer (i) / `scripts/verify.sh` replica | 21:29:53 / 21:30:26 / 21:31:07 / 21:32:12 |
| kernel footprint / tracked baseline / report written | 21:33:22 / 21:33:35 / from 21:38 |

The placement of this report, the final runs of the correspondence checker, its negative controls and the citation
check, and the commit follow this text; their times are in `clock.txt`, the commit message and the hand-back.

## §Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable
5.2 session. Citation check (`citation_check.py`, `python3 -I`, run on the placed report): every backticked span outside
fenced code resolves, and every citation of the form name (File.lean:N) points at the declaring line: PASS
(`citation_check_output.txt`).

## Correction (2026-11-13, appended by the m6-collision-paper milestone): absolute bounds; two failed file reads

Every byte above this heading is unchanged; this milestone's record: `docs/m6_collision_paper_instruction_verbatim.md`.

**The absolute bound.** For every j with 0 < j and every duplicate-free L presenting V_j exactly (m = L.length):
T_j < 2 * m * 4 ^ m, hence j < 2 * m * 4 ^ m. Route (the commission's): `confined_interval_duration_lt`
(ConfinedDuration.lean:124) with σ₀ = blank, a = 0, b = T_j, confined on [0, T_j] by `blank_head_visited_upto_return`
(EqualVisitedDuration.lean:34) and the presentation; then j ≤ T_j (`returnTime_ge` (Returns.lean:103)). PAPER DEDUCTION,
SCRATCH-CHECKED (no repository theorem, no verifier evidence): this milestone's agent's own `abs_bound.lean`, written
before reading any other proof of the bound, was accepted by `lake env lean` in the repository at 10:09:46–10:09:47 GMT
(exit 0; axioms `propext`, `Classical.choice`, `Quot.sound`; its first run, 10:09:18, failed on a missing
`open TurmiteLean`). Codex's accepted scratch proof, read afterwards and not run here, has the same statements and
route: `/private/tmp/m6-duration-review-iyu_s9qu/ReviewAbsoluteBound.lean`, sha256 4fc1997c…bd0f. Precisely:
1. It bounds the ACTUAL positive return T_j and its index j, not a representative: `bounded_representative`
   (BoundedReturns.lean:266) bounds the time of some return j' ≡ j (mod 2), not T_j.
2. It needs no collision, rotor equality, stored-record equality or oddness: only 0 < j, `L.Nodup`, the presentation.
3. The zero return needs separate treatment: V_0 is empty, so L = [] (`presentation_nil_iff` (BoundedReturns.lean:134))
   and the bound is 2 * 0 * 4 ^ 0 = 0, which T_0 = 0 does not satisfy: both inequalities fail at j = 0, where the
   confinement fails (the head at time 0 is not in V_0: `not_visited_at_zero` (ContactIndex.lean:56)); scratch-checked.
4. The full visited set V_j supplies the carrier of the whole prefix [0, T_j], the closing arrival included.
5. The corner-excluded carrier A is established only for the intervening collision interval [T_i, T_j] (i < j,
   V_i = V_j, equal rotor fields): `collision_head_mem_carrier` (CornerExcludedDuration.lean:47). It cannot replace V_j
   on the prefix: V_j is the footprint of [0, T_j) (`visitedIter_blank_iff_walkFootprint` (BlankReturnCorners.lean:49)),
   so every corner of V_j is the head cell at some time before T_j, and for 0 < j the top-right cell of that footprint
   (`exists_topRight` (ExtremalCell.lean:67)) is a corner of V_j (scratch-checked: `correction_checks.lean`).
6. The wording came from Codex's commission, line 81 of `docs/m6_confined_duration_instruction_verbatim.md`: "It does
   not bound T_i, T_j or the absolute return indices from these hypotheses."

**L6** (line 337; line 34 of `docs/m6_confined_duration_evidence/statement_negative_control.lean.txt`), the Lean
negative control "[S21] bounding T_j", was a bare-name conformance check: `equal_visited_returns_duration_lt`
(EqualVisitedDuration.lean:65) lacks that type. It demonstrated only a statement mismatch, not that the absolute bound
is false or unavailable; the L6 statement holds (scratch-checked).

**Withdrawn**: the clause "it does not bound T_i, T_j or the return indices" (lines 205–206), as a statement of what
this milestone's theorems imply: under [S21]'s hypotheses L presents V_j too, so T_i < T_j < 2 * m * 4 ^ m and
i < j < 2 * m * 4 ^ m; the docstring of `TurmiteLean/Parity/EqualVisitedDuration.lean` (lines 23–25) repeats it,
unchanged and superseded here. **Stands**: the milestone's theorems and statements, the table's rows on [S21], the rest
of §C, §E (silent on absolute bounds, no error: it lists what was proved), the open questions.

**Two failed file reads**, in neither "Failures and fixes" nor that agent's hand-back: at 2026-11-12 21:01:26.694Z and
21:01:27.647Z its file-reading tool was called on `TurmiteLean/Walker.lean` and `TurmiteLean/Symbols.lean` (absolute
repository paths; the modules are in `TurmiteLean/Parity/`); both results begin "File does not exist.". Found by the
orchestrating session's review and disclosed in its relay; verified here by `transcript_reads.py` (`python3 -I`) on its
transcript copy (sha256 7bf201fe…ceac): three errored tool results, these two and the disclosed 21:29:53 comparison.
