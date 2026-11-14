# Finite-interval visit flux of the blank history and its corollaries (m6-finite-flux)

Status: **COMPLETE within its bounded scope** (drafted by the agent 2026-11-14, 02:16–02:31 GMT; placed by the
orchestrating session, see "Placement and review"). Every statement fixed in the orchestrating session's brief
(its §9, that session's formal reading of the commission) closed EXACTLY as stated: the definitions [D1]
`alternatingSum`, [D2] `blankVisitTotal`, [D3] `MaximalColumnRun`, [D4] `MaximalRowRun` and the theorems
[S1]–[S51], inserted into the modules by script from the brief and checked by the conformance file, with no added
or dropped hypothesis, no weakening, no helper lemma beyond the brief's list and no further definition. **PROVED
(kernel-checked)**: a declaration of this milestone, verified by its single verifier run (02:15:04–02:17:33 GMT,
exit 0). **NOT FORMALISED**: what §F lists so. No determination, collision-freeness, equality of residual answers
or authentic-state recovery is a premise anywhere (§E).

Placement and review (orchestrating session). The agent worked in two phases: it handed back before staging
(02:35:22), and the commit followed that session's review. The harness refused the agent's Write of this report's
scratch template (02:18:04: "Subagents should return findings as text, not write report files. Include this
content in your final response instead."). The agent did not retry, used no other tool or file name, finished the
steps that do not need the report and returned the text in its hand-back. The orchestrating session — not a
subagent, so outside that rule — read the text against the modules and the evidence and placed it with its own
Write tool and one `cp` (clock reading 02:57:18, the `cp` in the next command); this placement is that session's
decision and is reported to the author. Its changes to the returned text: this paragraph and the next; the status
sentences attributing §9 to the brief; the two disclosures added to "Provenance"; in §0 the account of the three
rewordings and the final sizes; in §A the remainder convention of [S18] and [S51]; in §E `onGamma_mate` and
`blank_blockAligned`; in "Verification" the refusal item, the review item and the last item; the clock and
attribution lines. A mechanical comparison with the returned text showed no other difference.

Scope decisions of the orchestrating session's brief (its readings, not the commission's words). (i) The
definitions and the history theorems are for the blank start only; general statements are given only for the
per-lap local identities [S1]–[S4] and the pure algebra [S5]–[S7], [S19], [S28]. (ii) Fifteen statements are
helpers beyond the commission's list — [S1], [S2], [S5]–[S10], [S18], [S19], [S22], [S28], [S31], [S32], [S37] —
and [D3], [D4] exist only to restate 5(d) for maximal runs. (iii) Not stated: a combined "for all sufficiently
large L" half-line formula (the cutoff existence is kept separate, as commissioned), lower-boundary variants, and
symbol forms of the one-boundary formulas and of [S40]. (iv) n_k is tied to the actual departure count only
modulo four ([S51]). (v) The verifier's refusal list gains both `docs/m6_confined_duration_evidence` and
`docs/m6_collision_paper_scratch_archive`; the 23 older tracked evidence directories that the parity verifier
never listed are protected by the hash inventory only.

Provenance. The orchestrating session's facts (GMT, 2026-11-14, from its brief): the paste is stamped
00:56:46.962Z; first clock reading 00:57:08; commission saved 00:58:31 and compared by script with the
transcript's record of the paste; preflight 00:59:11 (HEAD cc3ce7ed… on `lean/m6-planar-enclosure-2026-11-13`,
17 untracked entries, no tracked change, 4,837 tracked files); the branch `lean/m6-finite-flux-2026-11-14` was
created by the orchestrating session from that commit, alone in its command (clock reading just after: 00:59:38);
the record `docs/m6_finite_flux_instruction_verbatim.md` was composed at 01:00:23 and placed with one `cp` in the
next command; the baseline was hashed by 01:07:22. Its disclosure: its first note of the commission-save time
(00:58:05) was typed, not read from the clock; it was corrected from the saved file's modification time (00:58:31)
before the record was placed, and the record carries the corrected time. Its scratch probes ran inside the
repository through
`lake env lean`, nothing written into it: statements-only probes 01:13:31–01:13:36 (a first version with fifty
statements) and 01:19:00–01:19:04 (the final §9: the four definitions in a scratch namespace and the fifty-one
statements as propositions; exit 0, no diagnostic; no theorem, example or proof), and one shape probe
01:14:12–01:14:16 (scratch examples: `alternatingSum 0 f = 0` by `rfl`, the `List.range` successor `rw` shape,
the `Tile.mate` table by `decide`, one `Int.pow_succ`/`omega` step, the `increment` sum, two `cross` facts by
`rfl`); `lean --version` printed 4.34.1 at 01:13:31. By the orchestrating session's account no statement of §9
was proved by it beyond those shapes ([S5] is the `rfl` shape, [S6] the `rw` shape). This agent's preflight,
01:27:43–01:28:58: toplevel `/Users/liamwelsh/Claude/turmite-lean`, HEAD cc3ce7ed9826fb6f0a9b1635bd84607d8fa929c3
on the branch, the unfiltered porcelain exactly 18 lines, all `??`, `lean --version` 4.34.1, the destinations and
the five module files absent, the brief, the commission, the record and the four changeable files confirmed by
size and sha256, the baseline counts derived from `docs/m6_confined_duration_evidence` (6,140 signatures,
10,799 records, 204 `Compiled` lines, 206 files scanned, 548/1198 preserved). Protected trees: no tool call of
this agent read, listed, wrote or ran anything under `/Users/liamwelsh/Claude/vant-hunts` or
`/Users/liamwelsh/Claude/Turmites`; no file there is cited or used. (By the agent's hand-back the harness put the
text of that project's instruction file and a memory index into its system context; it opened neither and used
nothing from them.) Toolchain: the pin is
`leanprover/lean4:v4.34.1`; `lean --version` printed 4.34.1 in the repository (01:28:06) and in the
`scripts/verify.sh` replica (02:25:22); `toolchain.txt` records Lean 4.34.1 and Lake 5.0.0. Conduct (one Bash call
per message, the leading `cd`, `git -C`, `python3 -I`) is audited by the orchestrating session from the
transcript; this report makes no self-assessment of it.

## §0 The corrections (item 1, done first)

`docs/m6_planar_enclosure_report.md` received one `cat … >>` of a 101-line, 9,516-byte scratch text (sha256
5d3cf133…61dd2; one blank line, then the section "Corrections (2026-11-14, appended by the m6-finite-flux
milestone)"), alone in its command, after 01:46:16 and before 01:46:30 (it printed no time): 24,899 → 34,415 bytes,
280 → 381 lines, sha256 76da94e8…2df8 → 3cbddf5b…0062. At 01:46:16 `head -c 24899` of the file was `cmp`-identical
to the baseline blob (`git -C … show cc3ce7ed…:docs/m6_planar_enclosure_report.md`); at 01:46:30 the prefix was
again identical and `tail -c +24900` was identical to the checked text (git: 101 insertions, 0 deletions). The
section has 88 non-blank lines, the widest 118 characters (counted with `python3 -I`); its ten citations pass
`cite_check.py` (exit 0); a scratch checker confirmed that each of the 52 quoted or located passages lies on the
stated lines of the baseline blob.

At its review, between its clock readings 02:50:09 and 02:50:54, the orchestrating session reworded three
sentences of the appended section in place (Edit): the heading note ("appended once" → "appended", because of
these rewordings); in (b) "derives no collision contradiction from N1–N4" → "derives no collision contradiction"
and "satisfies them" → "satisfies N1–N4"; in (j) item 1 "and from which nothing was written" → "By those
disclosures, nothing was written from the first and no claim rests on the second" (the two disclosures, lines
262–263 and 273, say different things). No quotation, line reference or citation changed. As committed the section
has 101 lines, 9,557 bytes (sha256 80d05c15…6355), 88 non-blank lines, the widest 118 characters; the file has 381
lines, 34,456 bytes (sha256 34175e58…f5cc); `head -c 24899` is `cmp`-identical to the baseline blob, git shows 101
insertions and 0 deletions, and the ten citations still pass `cite_check.py`.

How each item was verified (this agent's own reading): (a) lines 57, 91, 105, 156, 212; the frontier report's lines
8–9 (o_k := `natParity` k) and 75 ((U)); a notation-collision check by script found no ω, ν or Ω in the 280 lines
or in the five reports named in that milestone's brief. (b) lines 6, 142–144, 157–159, 169. (c) lines 122–128,
145–147, 165–168; the `Certificate` and `AdmissibleChange` fields in their sources; Example E's base at line 141 of
`docs/m6_current_data_determination_report.md` (§5.4). (d) lines 114–115 and the source of `reflectCell`. (e) lines
4–6, 117–119, 163–164, 225–227. (f) lines 48–49, 58, 65–67. (g) A.1, lines 199–206. (h) line 74, the only
occurrence of Φ; the frontier report's line 8 and the collision-paper report's lines 12–13. (i) lines 112–113,
173–177; `blank_stage_field_injective` (ReturnSeparation.lean:61). (j) lines 194–195, 261–263, 271–277; the commit
message of cc3ce7ed (committed 2026-11-13 19:42:44 UTC); the previous agent's clock copy (lines stamped 19:42:57,
19:43:12, 19:44:21 UTC) and hand-back copy ("Failed checks and commands"); the transcript copy (4,761,507 bytes,
sha256 d76c5552…f89f6) read only through this milestone's bounded script (50 Bash calls; #48 at 19:42:56.828Z
printed "no such file or directory" for each git call; #49 re-ran the checks); this agent's recount of §§1–7
(lines 19–196: 2,398 words with the code block, 2,341 without); the commission's "approximately 2,000 words"
(`docs/m6_planar_enclosure_instruction_verbatim.md`, line 141, item 7) and the 1,800–2,400 bound at line 50 of that
milestone's brief. No source disagreed with the commission's points. Chronology: before the append this agent ran
no Lean or Lake command except `lean --version` and `lake --version` (01:28:06); the first Lean text was the scratch
`api_probe.lean` (written about 01:54, `#check` lines only), the first compilation its run at 01:54:48–01:54:52.

## §A Definitions and conventions

```lean
def alternatingSum (L : Nat) (f : Nat → Int) : Int :=
  ((List.range L).map fun a => (-1 : Int) ^ a * f a).sum

noncomputable def blankVisitTotal (k : Nat) (c : Cell) : Nat :=
  ((List.range k).map fun m => visitCount (lapIter m blank) c).sum

def MaximalColumnRun (D : Cell → Bool) (j y₀ : Int) (L : Nat) : Prop :=
  (∀ a : Nat, a < L → D (j, y₀ + (a : Int)) = true) ∧ D (j, y₀ - 1) = false ∧ D (j, y₀ + (L : Int)) = false

def MaximalRowRun (D : Cell → Bool) (x₀ y : Int) (L : Nat) : Prop :=
  (∀ a : Nat, a < L → D (x₀ + (a : Int), y) = true) ∧ D (x₀ - 1, y) = false ∧ D (x₀ + (L : Int), y) = false
```

Prose notation: σ_k = `lapIter k blank`, V_k = `visitedIter k blank emptyVisited`, t_k = `countersIter k blank
zeroCounters`, n_k(c) = `blankVisitTotal k c`, T_k = `returnTime blank blank_blockAligned.finiteRotorSupport k`.
The column boundary half-edges are S_a = ⟨(j, y₀ + a), south⟩ (a : Nat cast to `Int`), the row ones
⟨(x₀ + a, y), west⟩. Both sums are finite sums over `List.range` and are used afterwards only through their
unfolding lemmas [S5], [S6], [S8], [S9] (no `unfold` or `simp` of them, so no equation record is minted).
Counters and visit counts are natural numbers; the identities are stated in `Int` with explicit casts; j, y₀, x₀,
y are arbitrary integers; k = 0 and L = 0 are included in every statement without a hypothesis. The modulo-four
statements are equalities of `Int` remainders `_ % 4 = _ % 4` (`Int.emod`), except [S18] (the `Fin.val` form) and
[S51], which are equalities of natural-number remainders.

## §B The local identities and the finite-interval identity (items 3 and 4)

[S1] `gammaIndicator_mate`: a half-edge and its tile mate are on Γ together (through `onGamma_mate`
(Lap.lean:49)). [S2]: `cases T <;> decide` on the closed table "each tile pairs north with one of east, west and
south with the other", applied through [S1]. [S3], [S4] (commissioned): at an even cell `entryPair` is (north,
south), so [S3] is the definition of `visitCount` (Lap.lean:70) and [S4] follows from [S2]; at an odd cell the
roles swap. [S10] (a helper): the iterated counters are cross-consistent, by induction from
`lapCounters_crossConsistent` (Realisation.lean:203) and the zero initial counters; [S11], [S12] read it at the
north and east edges. [S13], [S14] (commissioned): induction on k through `countersIter_succ'` (Returns.lean:123),
[S9] and [S3]/[S4]. [S15], [S16] (the principal theorems): [S7] (telescoping, a helper) with f a = n_k(j, y₀ + a)
and g a = t_k(S_a); the step hypothesis f a = g a + g (a + 1) is [S13] with [S11]. Both boundary terms are kept;
no natural subtraction, no exponent L − 1.

```text
[S3] ∀ (σ : SymbolField) (c : Cell), gammaIndicator σ { cell := c, side := Side.north } + gammaIndicator σ { cell := c,
  side := Side.south } = visitCount σ c
[S4] ∀ (σ : SymbolField) (c : Cell), gammaIndicator σ { cell := c, side := Side.east } + gammaIndicator σ { cell := c,
  side := Side.west } = visitCount σ c
[S13] ∀ (k : Nat) (c : Cell), blankVisitTotal k c = countersIter k blank zeroCounters { cell := c, side := Side.north }
  + countersIter k blank zeroCounters { cell := c, side := Side.south }
[S14] ∀ (k : Nat) (c : Cell), blankVisitTotal k c = countersIter k blank zeroCounters { cell := c, side := Side.east } +
  countersIter k blank zeroCounters { cell := c, side := Side.west }
[S15] ∀ (k L : Nat) (j y₀ : Int), (alternatingSum L fun a => ↑(blankVisitTotal k (j, y₀ + ↑a))) = ↑(countersIter k blank
  zeroCounters { cell := (j, y₀), side := Side.south }) - (-1) ^ L * ↑(countersIter k blank zeroCounters { cell := (j,
  y₀ + ↑L), side := Side.south })
[S16] ∀ (k L : Nat) (x₀ y : Int), (alternatingSum L fun a => ↑(blankVisitTotal k (x₀ + ↑a, y))) = ↑(countersIter k blank
  zeroCounters { cell := (x₀, y), side := Side.west }) - (-1) ^ L * ↑(countersIter k blank zeroCounters { cell := (x₀ +
  ↑L, y), side := Side.west })
```

## §C The corollaries (item 5, in the commission's order)

**5(a) Symbols modulo four.** [S17] by induction on k from the blank base and `lapIter_succ'` (Returns.lean:112),
with `increment a + increment b = increment (a + b)` proved inside (`Fin.ext`, `omega`); [S18] is its `Fin.val`
form (a helper). [S20], [S21] apply [S19] (a helper: termwise congruence modulo four passes to alternating sums;
its proof splits (−1)^L = ±1) with [S18] to [S15], [S16]; both boundary counter terms are retained.

```text
[S17] ∀ (k : Nat) (c : Cell), lapIter k blank c = increment (blankVisitTotal k c)
[S20] ∀ (k L : Nat) (j y₀ : Int), (alternatingSum L fun a => ↑↑(lapIter k blank (j, y₀ + ↑a))) % 4 = (↑(countersIter k
  blank zeroCounters { cell := (j, y₀), side := Side.south }) - (-1) ^ L * ↑(countersIter k blank zeroCounters { cell :=
  (j, y₀ + ↑L), side := Side.south })) % 4
[S21] ∀ (k L : Nat) (x₀ y : Int), (alternatingSum L fun a => ↑↑(lapIter k blank (x₀ + ↑a, y))) % 4 = (↑(countersIter k
  blank zeroCounters { cell := (x₀, y), side := Side.west }) - (-1) ^ L * ↑(countersIter k blank zeroCounters { cell :=
  (x₀ + ↑L, y), side := Side.west })) % 4
```

**5(b) Unvisited boundaries.** [S22] (a helper): a cell with V_k(c) = false has n_k(c) = 0, by induction through the
reviewed `visitedIter_succ'` (Returns.lean:117) and `lapVisited` (Lap.lean:88). [S23] (commissioned) then follows
from [S13], [S14] (all four counters of c vanish) and [S10] (their `cross` partners); no invariant is assumed.

```text
[S23] ∀ (k : Nat) (c : Cell), visitedIter k blank emptyVisited c = false → ∀ (s : Side), countersIter k blank
  zeroCounters { cell := c, side := s } = 0 ∧ countersIter k blank zeroCounters (cross { cell := c, side := s }) = 0
```

**5(c) Half-column and half-row formulas.** [S24], [S25]: [S15], [S16] with the far counter rewritten to 0.
[S26], [S27]: the unvisited-boundary versions, through [S23] at the far cell. Separately, [S29], [S30] (existence
only): `exists_visited_list` (CriterionFinite.lean:60) lists the visited cells at stage k and [S28] (a list fact, a
helper) gives a bound beyond which no listed cell lies. No bound is computed, nothing is uniform in k, no cutoff
function is defined and no procedure is claimed; the finite identities do not use these facts.

```text
[S24] ∀ (k L : Nat) (j y₀ : Int), countersIter k blank zeroCounters { cell := (j, y₀ + ↑L), side := Side.south } = 0 →
  (alternatingSum L fun a => ↑(blankVisitTotal k (j, y₀ + ↑a))) = ↑(countersIter k blank zeroCounters { cell := (j, y₀),
  side := Side.south })
[S25] ∀ (k L : Nat) (x₀ y : Int), countersIter k blank zeroCounters { cell := (x₀ + ↑L, y), side := Side.west } = 0 →
  (alternatingSum L fun a => ↑(blankVisitTotal k (x₀ + ↑a, y))) = ↑(countersIter k blank zeroCounters { cell := (x₀, y),
  side := Side.west })
[S26] ∀ (k L : Nat) (j y₀ : Int), visitedIter k blank emptyVisited (j, y₀ + ↑L) = false → (alternatingSum L fun a =>
  ↑(blankVisitTotal k (j, y₀ + ↑a))) = ↑(countersIter k blank zeroCounters { cell := (j, y₀), side := Side.south })
[S27] ∀ (k L : Nat) (x₀ y : Int), visitedIter k blank emptyVisited (x₀ + ↑L, y) = false → (alternatingSum L fun a =>
  ↑(blankVisitTotal k (x₀ + ↑a, y))) = ↑(countersIter k blank zeroCounters { cell := (x₀, y), side := Side.west })
[S29] ∀ (k : Nat) (j y₀ : Int), ∃ L₀, ∀ (L : Nat), L₀ ≤ L → visitedIter k blank emptyVisited (j, y₀ + ↑L) = false
[S30] ∀ (k : Nat) (x₀ y : Int), ∃ L₀, ∀ (L : Nat), L₀ ≤ L → visitedIter k blank emptyVisited (x₀ + ↑L, y) = false
```

**5(d) Visited-run balance.** [S31], [S32] (helpers, stronger than the commissioned symbol statement): over an
interval bounded by unvisited cells the alternating sum of the accumulated visits is exactly 0. Both zero
boundary counters are used: the north counter of the lower cell (j, y₀ − 1), which is t_k(S_0) by [S11], and the
south counter of the upper cell (j, y₀ + L), the far term of [S15] (horizontally the east counter of (x₀ − 1, y)
and the west counter of (x₀ + L, y)); no whole-row or whole-column balance is used. [S33], [S34] (commissioned):
[S19] and [S18] reduce the symbol sum to the visit sum modulo four. [S35], [S36] restate them for every maximal
visited run of every column (row); no column or row is assumed to have only one run; the proofs use only the two
unvisited boundary cells (the component "every run cell is visited" of [D3]/[D4] is not used).

```text
[S33] ∀ (k L : Nat) (j y₀ : Int), visitedIter k blank emptyVisited (j, y₀ - 1) = false → visitedIter k blank
  emptyVisited (j, y₀ + ↑L) = false → (alternatingSum L fun a => ↑↑(lapIter k blank (j, y₀ + ↑a))) % 4 = 0
[S34] ∀ (k L : Nat) (x₀ y : Int), visitedIter k blank emptyVisited (x₀ - 1, y) = false → visitedIter k blank
  emptyVisited (x₀ + ↑L, y) = false → (alternatingSum L fun a => ↑↑(lapIter k blank (x₀ + ↑a, y))) % 4 = 0
[S35] ∀ (k L : Nat) (j y₀ : Int), MaximalColumnRun (visitedIter k blank emptyVisited) j y₀ L → (alternatingSum L fun a
  => ↑↑(lapIter k blank (j, y₀ + ↑a))) % 4 = 0
[S36] ∀ (k L : Nat) (x₀ y : Int), MaximalRowRun (visitedIter k blank emptyVisited) x₀ y L → (alternatingSum L fun a =>
  ↑↑(lapIter k blank (x₀ + ↑a, y))) % 4 = 0
```

**5(e) Axis formula.** [S37] t_k(axisEdge) = k is proved by direct induction on the lap counters
(`countersIter_succ'`, `gammaIndicator_of` (Lap.lean:110), `onGamma_axis` (Lap.lean:29)) — the induction inside the
proof of `counters_axis_returnTime` (History.lean:117), which is NOT itself used, so no walker enters the axis
layer. [S38] is [S26] at column 0 from y₀ = 0, with the explicit valid cutoff L (the cell (0, L) unvisited at
stage k) and `axisEdge` (Certificate.lean:30) = ⟨(0, 0), south⟩; k = 0 is included. [S39] is its modulo-four
symbol corollary. Both are explicit formulas reading the full field, not permitted-data determination theorems.

```text
[S38] ∀ (k L : Nat), visitedIter k blank emptyVisited (0, ↑L) = false → (alternatingSum L fun a => ↑(blankVisitTotal k
  (0, ↑a))) = ↑k
[S39] ∀ (k L : Nat), visitedIter k blank emptyVisited (0, ↑L) = false → (alternatingSum L fun a => ↑↑(lapIter k blank
  (0, ↑a))) % 4 = ↑k % 4
```

**5(f) Existing axis exclusions.** [S40] is short: [S26] from y₀ = 0 and the reviewed `countersIter_axis_zero`
(AxisHistory.lean:53) at `blank`, `blank_blockAligned`, `blank_reflInvariant` (ReflectionLap.lean:261), with
exactly its hypotheses j % 2 = 0 and j ≠ 0; the origin column j = 0 is [S38], where the sum is k. Reflection
enters this milestone only here, through that reviewed theorem; no new axis geometry was built.

```text
[S40] ∀ (k L : Nat) (j : Int), j % 2 = 0 → j ≠ 0 → visitedIter k blank emptyVisited (j, ↑L) = false → (alternatingSum L
  fun a => ↑(blankVisitTotal k (j, ↑a))) = 0
```

## §D The actual-history correspondence (item 6)

[S41]–[S50] restate [S15], [S16], [S17], [S20], [S21], [S23], [S35], [S36], [S38], [S39] at the actual return
time T_k of the blank start, at the same absolute index k, by rewriting with the existing `W_returnTime_counters`
(Returns.lean:207), `W_returnTime_symbols` (Returns.lean:199) and `W_returnTime_visited` (Returns.lean:203) at
`blank`, `blank_blockAligned`; those identities rest on the reviewed one-lap realisation, and no premise of that
kind appears in the new statements. n_k stays the ABSTRACT accumulated lap-visit count; it is not identified with
a walker quantity. The only bridge proved to the walk is [S51], from [S17] and the existing exact identity
`blank_return_symbol_eq_increment` (BlankReturnCorners.lean:92): n_k(c) and `departureCount`
(IntervalVisits.lean:34) blank 0 T_k c agree modulo four. **NOT PROVED**: their equality as natural numbers.

```text
[S41] ∀ (k L : Nat) (j y₀ : Int), (alternatingSum L fun a => ↑(blankVisitTotal k (j, y₀ + ↑a))) = ↑((W blank (returnTime
  blank ⋯ k)).counters { cell := (j, y₀), side := Side.south }) - (-1) ^ L * ↑((W blank (returnTime blank ⋯ k)).counters
  { cell := (j, y₀ + ↑L), side := Side.south })
[S51] ∀ (k : Nat) (c : Cell), blankVisitTotal k c % 4 = departureCount blank 0 (returnTime blank ⋯ k) c % 4
```

## §E Assumptions, by layer

- The local and finite algebra ([S1]–[S21]): no assumption beyond the definitions, the blank base, the reviewed
  `onGamma_mate`, the reviewed lap recurrences (`lapIter_succ'`, `countersIter_succ'`),
  `lapCounters_crossConsistent` and the zero initial counters; no balance, potential, equal labels, reflection or
  H1 premise.
- The support and visited-boundary corollaries ([S22]–[S36]): additionally the reviewed visitedness recurrence
  (`visitedIter_succ'`, `lapVisited`) and, for [S29], [S30] only, the reviewed finiteness `exists_visited_list`.
- The axis statements ([S37]–[S40]): `onGamma_axis` for [S37]; for [S40] only, the reviewed reflection-based
  `countersIter_axis_zero` at `blank_blockAligned` and `blank_reflInvariant`.
- The actual-history bridge ([S41]–[S51]): `blank_blockAligned` and the three existing `W_returnTime`
  identities; for [S51] also `blank_return_symbol_eq_increment`.
- No determination, collision-freeness, equality of residual answers or authentic-state recovery is a premise of
  any statement of this milestone.

## §F Theorem F: what is formalised and what is not

| `docs/m6_planar_enclosure_report.md` | this milestone | status |
|---|---|---|
| n_k = t_k(N) + t_k(S) (§1(ii), A.4) | [S13], [S14] | FORMALISED |
| σ_k = n_k mod 4 (§2(c), A.4) | [S17], [S18] | FORMALISED |
| Theorem F, columns and rows (A.4) | [S15], [S16]; [S24]–[S27]; cutoffs [S29], [S30] | FORMALISED IN THIS FORM |
| Theorem F modulo 4 for the symbols | [S20], [S21] | FORMALISED IN THIS FORM |
| F1 and its symbol form | [S37]–[S39] | FORMALISED IN THIS FORM |
| F2 for the accumulated visits | [S40] | FORMALISED IN THIS FORM |
| F2 for the symbols | — | NOT FORMALISED (not stated) |
| (R⁺), rows and columns | [S33]–[S36]; exact visit balance [S31], [S32] | FORMALISED IN THIS FORM |
| the same at the actual returns | [S41]–[S51] | FORMALISED |
| Lemma G, potentials, winding, enclosure, Jordan | — | NOT FORMALISED |
| representability, the witness, N1–N4, (Q_H), q_H | — | NOT FORMALISED |
| collisions, twins | — | NOT FORMALISED |

"FORMALISED IN THIS FORM": the paper's infinite half-line sum appears only as the finite identity plus the
separate existence of a cutoff; no uniform bound, no state-computable cutoff, no recovery procedure and no
permitted-data determination is formalised or claimed. Theorem F is formalised exactly to the extent of the rows
above.

## §G Deferred (the commission's list, verbatim)

- formalising planar potentials or Jordan theory;
- the class-level independence witness;
- q_H and its quadratic structure;
- deciding whether these constraints exclude a twin at an actual return;
- collision search, operational recovery, determination on R and residual elimination.

## Verification

All times GMT, 2026-11-14 (scratch logs; copies `compile_rounds.txt`, `failures_and_reruns.txt`).
- Compile rounds: R00 01:54:48 API probe (`#check` only), exit 0; R01 01:58:15 the combined draft with the
  deliberately failing `example : ¬ (0 : Nat) = 0 := by decide`: exactly that one error; R02 01:58:43 the draft
  without it: exit 0, no output; R03 02:00:56 `lake build TurmiteLean.Parity.All`: 232 jobs, no warning; R04
  02:01:14 `lake env lean` of each new module: no output; R05 02:01:32 tail probes: exactly one error each, at the
  probe line; R06 02:03:32 `#check @` of the 55 names: no diagnostic. Every statement closed in its first form.
- Pre-checks (02:02:43): 55 declarations by the generator's regex; no comment line starting with a declaration
  keyword; none of the six forbidden words, `if_pos`, `if_neg`, `#eval`, `#reduce`, `example`, `Decidable`,
  `instance`, `structure`, `class`, `open Classical` in the new modules; no `L - 1`; clash check: 0 clashes against
  753 other `.lean` files of the repository tree and the 6,140 prior printed signatures.
- `decide`: one occurrence, `cases T <;> decide` in [S2], on the closed `Tile.mate` table of §B.
- Dry audit (02:09:59–02:14:30, outputs into scratch only); its statements and audit equal the evidence's.
- Verifier, ONE invocation, 02:15:04–02:17:33, exit 0, last line `verify_parity: PASS`, no line with "warning" or
  "error"; 209 `Compiled …` lines; "Proof-source scan passed for 211 Lean files"; signatures 6,140 → 6,195; kernel
  records 10,799 → 10,893; "Preserved all 548 baseline named signatures and 1198 kernel dependency records."
- New kernel records (94): the 55 new declarations and 39 abstracted proof terms `<declaration>._proof_1_<k>` (the
  kind the previous inclusion check calls "_proof_n"; 748 exist at the baseline), one per `omega` goal of the owning
  proof (a `cases s <;> omega` counts four), compared declaration by declaration by `inclusion_check.py`. No
  `.eq_n`, `.match_n`, `_simp`, `_sparseCasesOn` or other record; no new record of an existing name. Axiom sets:
  none 4, `propext` 1, `propext, Quot.sound` 15, `propext, Classical.choice, Quot.sound` 74.
- Inclusion check (02:20:50): 16 PASS, exit 0; failure test (one existing record line altered, scratch root): exit 1.
- Conformance (02:21:48–02:21:52): 51 `#check (… : Prop)` with 51 `example : <statement> := <name>` and the four
  definition examples (`rfl`, `Iff.rfl`): exit 0, no error or warning.
- Lean-level negative controls (02:21:52): exit 1, exactly 11 type mismatches, each at its own example: N1 [S15]
  without the upper boundary term; N2 exponent `L - 1`; N3 an inserted `0 < L`; N4 [S16] with east edges; N5 [S20]
  modulo 2; N6 [S23] with `= true`; N7 [S33] without the lower boundary; N8 [S35] with `MaximalRowRun`; N9 [S38]
  with value k + 1; N10 [S40] without `j ≠ 0`; N11 [S51] modulo 8.
- Scope scan (02:23:31): PASS; (a) the declarations equal §9's list per module and in order; (b) no later-stage,
  certificate, determination or cell-reflection name outside comments, `blank_reflInvariant` and
  `countersIter_axis_zero` only in `VisitFluxAxis.lean`, `W`, `returnTime`, `departureCount` only in
  `VisitFluxHistory.lean`; (c) no `L - 1`, `Nat.sub`, `Nat.pred`, both boundary terms in [S15], [S16] (source and
  printed); (d) all 51 printed statements equal the conformance types. NC1 (an inserted `H1` hypothesis) exit 1;
  NC2 (the printed [S15] without its upper term) exit 1.
- Refusal rehearsal (02:09:25–02:09:31, scratch replica, `lake` and `lean` shimmed): 81 ok, 0 failed — 80
  refusals (EVIDENCE unset; each newly protected archive in seven forms; the 60 earlier archives; an existing
  directory, file and dangling symlink, a path outside docs/, docs itself), each exit 2 with "Nothing was built or
  written" and no build attempt, the replica's docs tree unchanged; the control passed the guard.
- Root `scripts/verify.sh` on a fresh replica (02:25:22–02:26:04): exit 0; output byte-identical to
  `docs/m6_confined_duration_evidence/existing_verify_sh_output.txt` (738 named declarations, 36 Lean files, 1552
  audited, 548/1198 preserved); its three regenerated files equal the tracked copies (`cmp`).
- Kernel footprint (02:26:47): 55 `#print axioms`, all within {propext, Classical.choice, Quot.sound}.
- Archives (02:07:50 before; 02:19:38–02:20:04 after; rechecked 02:30:24): 85 directories, 4,282 files identical
  (`shasum -a 256 -c` against this agent's list and the orchestrating session's; 61 parity archives 583 files;
  scratch-proof archive 15 files); untracked 1,514 identical; tracked: exactly the four permitted files differ.
- Failures and fixes of Phase A (complete per its scratch logs): F1 ≈01:29 a Read at a wrong path (the file is
  `TurmiteLean/Lattice.lean`); F2 01:43:57 the first corrections draft had 92 non-blank lines (target 55–90),
  shortened; F3 01:45:30 one item of this agent's line checker was mis-specified (the text was right), fixed and
  rerun; F4 01:47:43 a record-kind classifier crashed on primed names, regex fixed; F5 02:23:46 a byte-wise `cut`
  broke a UTF-8 character in a control record, rebuilt by `python3 -I`. Refusal R-1 (02:18:04 by the transcript;
  the agent's log says about 02:17): the Write tool refused this report's scratch template (quoted under
  "Placement and review"); not retried, no variant, no other tool; the text was returned in the hand-back.
- Orchestrating session's review before the commit (its own commands, 02:36:52 to the placement of this report):
  state check (HEAD still the baseline, nothing staged, exactly the four permitted tracked files modified, the
  record byte-identical, 85 archive directories / 4,282 files and the 1,514 untracked files unchanged, protected
  trees untouched); transcript audit of all 212 tool calls of Phase A (160 Bash calls, each starting with the `cd`
  into the repository, none naming a protected tree; every Git call `git -C` and read-only; no `git add` or
  `git commit`; one verifier invocation; the one refused Write and no later write of the report's text; the
  failure log agrees with the error-flagged results); its own conformance file generated from the brief (55
  examples, no error or warning; 55 `#print axioms`, all within the standard three) and 15 mutated statements, all
  rejected; tail probes of the five modules (one error each, at the inserted line); its own `scripts/verify.sh`
  run on a fresh replica (02:46:38–02:47:21, exit 0, output identical to the preserved original, every tracked
  file of the replica still identical); the five modules, the appended section and this report read in full.
- After placement the agent re-checks this report's citations (`citation_check.py`, script and output in the
  evidence directory) and the tree, then commits (Phase B; its own failures: `failures_and_reruns.txt`).

## Edits to existing files

- `docs/m6_planar_enclosure_report.md`: append only (§0); 101 insertions, 0 deletions.
- `TurmiteLean/Parity/All.lean`: five imports after `import TurmiteLean.Parity.CornerExcludedDuration`
  (203 → 208 lines, 8,378 → 8,580 bytes).
- `scripts/verify_parity.sh`: exactly four edits (153 → 156 lines; git 7 insertions, 4 deletions; `sh -n`
  passes): (a) the header milestone list gains `m6-finite-flux`; (b) the header archive list gains
  `docs/m6_confined_duration_evidence` and `docs/m6_collision_paper_scratch_archive`; (c) the python `historical`
  list gains the same two (62 entries, equal to the header list); (d) the compile loop gains `VisitFlux
  VisitFluxSymbols VisitFluxRuns VisitFluxAxis VisitFluxHistory` before `All` (209 entries, one per Parity file).
  The commission names `docs/m6_collision_paper_scratch_archive/` among the archives to inventory and protect and
  allows archive-protection additions; registering it in the refusal list is that addition (the verifier calls
  each entry a historical evidence archive; its wording is otherwise untouched). The 23 older tracked `*_evidence`
  directories that the parity verifier never listed are protected by the hash inventory, not by a verifier change.
- `scripts/parity/TheoremStatements.lean`: regenerated by the verifier (55 insertions).

## Clock

GMT, 2026-11-14, from `date -u`: preflight 01:27:43–01:28:58; corrections draft 01:43, checks 01:43:57–01:45:50,
append between 01:46:16 and 01:46:30, prefix verified 01:46:30; first Lean text `api_probe.lean` about 01:54,
first compilation 01:54:48; combined rounds 01:58:15, 01:58:43; modules placed 01:59:42–02:00:38; build and module
checks 02:00:56–02:01:35; pre-checks 02:02:43–02:03:35; verifier edits placed by 02:06:58; inventory 02:07:50;
rehearsal 02:09:25–02:09:31; dry audit 02:09:59–02:14:30; verifier 02:15:04–02:17:33; refusal R-1 about 02:17;
post-run checks 02:19:22–02:20:04; inclusion 02:20:50–02:21:03; conformance 02:21:48–02:21:53; scope scan
02:23:31; `verify.sh` replica 02:25:09–02:26:04; footprint 02:26:47; final checks 02:30:24; hand-back 02:30:43.
Orchestrating session (its own `date -u` readings and the transcript's stamps): the refused Write 02:18:04; the
hand-back call 02:35:22; review from 02:36:52; its `verify.sh` replica 02:46:38–02:47:21; the three rewordings of
the appended section between 02:50:09 and 02:50:54; this report placed after the reading 02:57:18, and four of its
lines reworded after the reading 03:11:15 (the failure list scoped to Phase A). Phase B: see the commit message.

## Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude
Fable 5.2 session, which placed this file and made the changes listed under "Placement and review". Every `name`
(File.lean:N) citation of this report was checked by that session's `cite_check.py` before placement and is
checked again by the agent's `citation_check.py` (evidence directory) before the commit.
