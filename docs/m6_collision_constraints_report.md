The run-wise collision-difference constraint, its parity count and the conditional exclusion
(m6-collision-constraints)
==========================

Status: **COMPLETE within its bounded scope.** Every commissioned conclusion closed, and every
statement fixed in the orchestrating session's brief (its §9, that session's formal reading of
the commission) closed EXACTLY as stated: the definitions [D1]–[D10] and the theorems [S1]–[S48],
inserted into the four modules by script from the brief and checked against it by the conformance
file, with no added or dropped hypothesis, no weakening, no helper lemma beyond §9 and no further
definition. **PROVED (kernel-checked)**: a declaration of this milestone, verified by its single
verifier run (14:15:57–14:18:25 GMT, exit 0, `verify_parity: PASS`). **NOT FORMALISED** and
**NOT CLAIMED**: what §G, §H and §I list so. Nothing was staged or committed in Phase A; this text
was returned in the agent's hand-back A for the orchestrating session to review and place.

Commissioned conclusions (the author's items): [S4], [S7], [S8] (item 3); [S10]–[S13], [S16]–[S19]
(item 4); [S22], [S27]–[S36] (item 5); [S40]–[S44] (item 6); [S45]–[S48] (item 7). Helpers fixed by
the brief beyond the commission's literal list: [S1]–[S3], [S5], [S6], [S9], [S14], [S15], [S20],
[S21], [S23]–[S26], [S37]–[S39]. The ten definitions are [D1] ε_σ, [D2] D_σ,δ, [D3] d₁.val + d₂.val,
[D4] B, [D5] the position count, [D6], [D7] Q_H, [D8], [D9] q_H and [D10] the label change of two
returns. No other helper lemma and no other definition was added.

Provenance. The orchestrating session's facts (GMT, 2026-11-14, from its brief, attributed to it):
the paste is stamped 12:54:25.104Z in the session transcript; first clock reading 12:56:23, in the
command of its preflight — HEAD b7dcae9a… on `lean/m6-finite-flux-2026-11-14`, root the repository,
17 untracked entries (the author's), no tracked change, 71 local branches, 4,872 tracked files, no
branch matching `lean/m6-collision-constraints*`; commission saved 12:57:07 (the file's modification
time) and compared by script with the transcript's record of the paste (equal up to the final
newline); the branch `lean/m6-collision-constraints-2026-11-14` was created from that commit, alone
in its command, at 12:57:46 (the reflog's time; its reading just after: 12:57:56; 72 local branches
now); the record was composed at 12:58:22 (in that command it read 4 tags, no upstream, 1,514
untracked files with `-uall`, and the absence of the three new paths) and placed with one `cp` in
the next command; the baseline was hashed by 12:59:11 (4,872 tracked files; the 86 archive
directories, 4,310 files; the 1,514 untracked files). While preparing the brief it read the Lean
sources and ran scratch probes from inside the repository through `lake env lean`, nothing written
into the repository: (i) statements only — the ten definitions in a scratch namespace under
`open Classical` and the forty-eight statements as propositions (`#check (… : Prop)`; no theorem, no
example, no proof): a first run 13:08:51–13:08:55 exited 1 on one error, the closing `end` line of
the generated probe naming the wrong namespace, with all 48 statements elaborated; the corrected run
13:09:11–13:09:12 exited 0 with no diagnostic; `lean --version` printed 4.34.1 at 13:08:51; (ii) a
shape probe of scratch `example`s, three runs: 13:10:01–13:10:05 (one error) and 13:10:24–13:10:27
(two errors), both in the successor-step shape, where `List.filter_cons_of_pos`/`_of_neg` unified
their implicit predicate wrongly, and 13:10:51–13:10:54 (exit 0, no diagnostic) after the predicate
was passed explicitly. By the orchestrating session's account no statement of §9 was proved by it
beyond those shapes ([S1] is its shape (a); [S21] is its shape (c) on the unfolded definition).

This agent's preflight, 13:22:09–13:23:06: toplevel `/Users/liamwelsh/Claude/turmite-lean`, HEAD
b7dcae9a89c5c3ec6d349a19e8f94c5d6abf3f23 on the branch, the unfiltered porcelain exactly 18 lines,
all `??` (`backups/`, sixteen `docs/postrelease_*`, the record), `lean --version` 4.34.1, the
report, the evidence directory and the four module files absent, the brief, the commission, the
record and the three changeable files confirmed by lines, bytes and sha256, and the baseline counts
derived from `docs/m6_finite_flux_evidence` (6,195 signatures, 10,893 records, 209 `Compiled` lines,
211 files scanned, 548/1198 preserved; the audit file 10,893 lines; 209 Parity modules; 4,872
tracked files). Protected trees: this agent's logs record no command, read or write naming a path
under `/Users/liamwelsh/Claude/vant-hunts` or `/Users/liamwelsh/Claude/Turmites`, and no file there
is cited or used; the transcript audit is the orchestrating session's. The harness put the text of
that project's instruction file and a memory index into this agent's system context; the agent
opened neither and acted on nothing in them. Toolchain: the pin is `leanprover/lean4:v4.34.1`;
`lean --version` printed 4.34.1 in the repository (13:22:37) and in the `scripts/verify.sh` replica
(14:23:55); `toolchain.txt` records Lean 4.34.1 and Lake 5.0.0. By this agent's account no
trajectory, lap, symbol field, label change, twin or candidate was evaluated or traced; the closed
four-case table of `flip0` was checked mentally while designing, and it is the content of [S1],
kernel-checked by `decide`. Conduct (one Bash call per message, the leading `cd`, `git -C`,
`python3 -I`) is audited by the orchestrating session from the transcript; this report makes no
self-assessment of it. The agent's hand-back A discloses a breach of the one-Bash-call rule that
it noticed: `cd … && cp` commands with absolute paths issued together in single messages, every
copy afterwards `cmp`-verified.

Placement and review (the orchestrating session, Claude Fable 5.2; GMT, 2026-11-14). The agent wrote no
report file. Following the commission's sentence on delegation-specific write restrictions, the brief told
it to return this text in its pre-commit hand-back (14:43:37; 652 lines, sha256 1f8a2613…c73f; the report
text 495 lines, sha256 5e6d159f…890b). The orchestrating session wrote the file with its own Write tool and
placed it with one `cp` after its review (its clock reading before writing: 14:53:38). Its changes to the
returned text, all listed here: (1) this paragraph, the two that follow it and the section "Index of
declarations and their assumptions"; (2) §F, the sentence on the two forms being the same criterion: both
directions are named and the last step is marked as a remark of the report; (3) §G: one paragraph after the
list (none of its items is proved or refuted here); (4) §H: the line range of §5 corrected from "130–139" to
"130–160", with N1–N4 and (Q_H) at lines 132–139; (5) Verification, new kernel records: "eleven other
theorems" corrected to "ten other theorems" (4 + 3 + 4·2 + 10 = 25). Nothing else was changed.

Its review before placement, by its own commands (scripts and outputs in its scratch directory, nothing
written into the repository):
- State: the branch at the baseline commit, nothing staged; exactly `All.lean`, `TheoremStatements.lean` and
  `verify_parity.sh` changed among the 4,872 tracked files; the four modules, the record and the evidence
  directory the only new paths; the record unchanged; the 4,310 files of the 86 archive directories and the
  author's 1,514 untracked files identical to its baseline lists; the 58 added names equal to the brief's;
  the texts of [D1]–[D10] in the modules identical to the brief's; the 48 printed statements identical to
  the printed forms of its statements-only probe; no prior signature or kernel record missing or changed; no
  equation record.
- Transcript audit by script (249 tool calls: 87 Read, 136 Bash, 18 Write, 7 Edit, the hand-back): every
  Bash command begins with `cd` into the repository; none names a path under the two reference trees, and no
  Read, Write or Edit targets one; every git command is `git -C` with a read-only subcommand; every python
  call is `python3 -I`; no `lake -d`, no `elan`; one invocation of the verifier; no tool result carries the
  error flag, so the logs' "no tool refusal" is confirmed; no Write, Edit or Bash command and no scratch file
  of the agent carries this report's text. The breach the agent disclosed is confirmed: six messages carried
  4, 3, 3, 13, 2 and 2 Bash calls, 27 commands in all, each `cd <repository> && cp <absolute path> <absolute
  path>` into the four module paths or the evidence directory.
- Its own statement checks, generated from the brief and not from the agent's files, compiled from inside
  the repository on scratch files: 58 `example`s (each of the 48 statements proved by its bare name; the ten
  definitions by `rfl`, `Iff.rfl` for [D4]) and 58 `#print axioms`, 14:46:06–14:46:10, exit 0, no
  diagnostic, axioms within {propext, Classical.choice, Quot.sound}; 18 mutated statements, each given the
  bare name, 14:46:22–14:46:23, exit 1 with 18 "Type mismatch" errors, one at each example. The mutations
  cover the five kinds the commission lists (a wrong sign in the symbol difference; the both-arcs term
  omitted; a boundary hypothesis or boundary term of the label balance dropped; the same-visited-set
  conjunct omitted; the collision conclusion added as a premise) and, beyond them, admissibility or equal
  labels added as premises, the reduction taken modulo 2, the visited-set equality or the oddness of r
  dropped, q_H = 1 in the criterion, east edges in the row flux and residue 0 in the failure form.
- Tail probes of the four modules (a false `example` before the closing `end`), 14:47:24–14:47:26: exactly
  one error each, at the probe line.
- The root `scripts/verify.sh` on its own fresh replica, 14:47:54–14:48:39: exit 0, output identical to
  `docs/m6_finite_flux_evidence/existing_verify_sh_output.txt`, the three regenerated files identical to the
  tracked copies.
- Reading: the four modules line by line (the proofs are as §B–§F describe; [S38], [S39] apply the reviewed
  run balance at r and at s; the reviewed statements they use were printed and compared) and the evidence
  logs.

Scope decisions of the brief, the orchestrating session's and not the author's: (i) every statement is about
the blank start; (ii) seventeen helper statements beyond the commission's literal list — among them [S5],
the finite-sum subtraction identity that item 3 asks to be established explicitly, the zero-boundary helpers
[S14], [S15], and [S6], [S26] along an arbitrary cell sequence, of which the row and column statements are
instances; (iii) the local identities of items 4 and 5 ([S9]–[S11], [S22]) are stated for the natural-number
representatives and enter the integer sums through explicit casts; (iv) the public corollaries [S41]–[S44]
keep the premise r < s of the reviewed collision interface although their proofs do not use it; (v) the
signed form of the exclusion, [S45], [S46], is stated for any label change, the q_H = 1 form, [S47], [S48],
with the admissibility hypothesis as the commission writes it; (vi) the verifier's list of protected
archives gains `docs/m6_finite_flux_evidence`.

## §A Definitions and conventions

```lean
def paritySign (σ : SymbolField) (x : Cell) : Int :=
  if parity (σ x) = 0 then 1 else -1

noncomputable def changeContribution (σ : SymbolField) (δ : Labels) (x : Cell) : Int :=
  if changeMask δ x then paritySign σ x else 0

def entryLabelSum (δ : Labels) (x : Cell) : Nat :=
  (δ ⟨x, (entryPair (oddColour x)).1⟩).val + (δ ⟨x, (entryPair (oddColour x)).2⟩).val

def bothArcs (δ : Labels) (x : Cell) : Prop :=
  δ ⟨x, (entryPair (oddColour x)).1⟩ = 1 ∧ δ ⟨x, (entryPair (oddColour x)).2⟩ = 1

noncomputable def positionCount (L : Nat) (P : Nat → Prop) : Nat :=
  ((List.range L).filter fun a => decide (P a)).length

noncomputable def columnChangeCount (σ : SymbolField) (δ : Labels) (j y₀ : Int) (L : Nat) : Nat :=
  positionCount L (fun a => changeMask δ (j, y₀ + (a : Int)) ∧ parity (σ (j, y₀ + (a : Int))) = 1) +
    positionCount L (fun a => bothArcs δ (j, y₀ + (a : Int)))

noncomputable def rowChangeCount (σ : SymbolField) (δ : Labels) (x₀ y : Int) (L : Nat) : Nat :=
  positionCount L (fun a => changeMask δ (x₀ + (a : Int), y) ∧ parity (σ (x₀ + (a : Int), y)) = 1) +
    positionCount L (fun a => bothArcs δ (x₀ + (a : Int), y))

noncomputable def columnChangeParity (σ : SymbolField) (δ : Labels) (j y₀ : Int) (L : Nat) : Parity :=
  natParity (columnChangeCount σ δ j y₀ L)

noncomputable def rowChangeParity (σ : SymbolField) (δ : Labels) (x₀ y : Int) (L : Nat) : Parity :=
  natParity (rowChangeCount σ δ x₀ y L)

noncomputable def blankReturnChange (r s : Nat) : Labels :=
  fun q => historyParity blank blank_blockAligned r q + historyParity blank blank_blockAligned s q
```

Prose notation: σ_r = `lapIter r blank`, V_r = `visitedIter r blank emptyVisited`; d₁(x), d₂(x) are
the values of δ on the two entry sides `(entryPair (oddColour x)).1`, `.2` of x, exactly as in the
reviewed `changeMask` (AdmissibleChange.lean:78); M(x) = `changeMask δ x`, B(x) = `bothArcs δ x`;
Q_H = `columnChangeCount` / `rowChangeCount`, q_H = `columnChangeParity` / `rowChangeParity`; the
canonical intervals are H(a) = (j, y₀ + a) and H(a) = (x₀ + a, y), a < L. Three levels are kept
apart: (i) addition of `Parity` values (modulo 2) occurs only inside the reviewed definitions and in
[D10]; (ii) their natural representatives `a.val` and the casts `(a.val : Int)`; (iii) ordinary sums
of representatives — [D3] is d₁.val + d₂.val in `Nat`, never reduced modulo 2, so two labels equal to
1 contribute 2 although their `Parity` sum is 0. Finite sums run over `List.range`, through the
reviewed `alternatingSum` (VisitFlux.lean:36) and [D5], which counts each position of the canonical
interval once, in order. Coordinates are arbitrary integers with explicit casts; L = 0 is included in
every statement without a hypothesis; no statement uses natural subtraction. Each module opens
`Classical` on the line after its `namespace`: the `if` on `changeMask`, `bothArcs` and `P a` uses
the classical instance, as the reviewed `toggleOn` (ComponentToggle.lean:81) does, while the `if` of
[D1] on a `Fin` equality elaborates with the computable instance. The definitions are used only
through their unfolding lemmas [S2], [S3], [S20], [S21], [S37] and definitional `show`/`rfl` steps
(no `unfold`, no `simp`); no equation record was minted.

## §B Unconditional finite symbol arithmetic (item 3: [S1]–[S8])

[S1] `flip0_val_sub`: the closed four-case table of the reviewed `flip0` (ComponentToggle.lean:62), by
`decide` — an even symbol rises by one, an odd one falls by one — with both representatives cast to
`Int` before the subtraction. [S2], [S3]: the two cases of [D2] (`ite_eq_left`, `ite_eq_right`).
[S4] `changedField_val_sub` (ChangeSymbols.lean:55) (commissioned), by cases on the toggle mask
through the reviewed `changedField_of` (AdmissibleChange.lean:111) and `changedField_of_not`
(AdmissibleChange.lean:115) — that is, `toggleOn_of`, `toggleOn_of_not` — and [S1]. [S5]
`alternatingSum_sub` (helper): the finite-sum subtraction identity, by induction through the
reviewed unfolding lemmas of `alternatingSum`. [S6] (helper) lifts [S4] along an arbitrary sequence
of cells H : Nat → Cell; [S7], [S8] (commissioned) are its instances on the canonical column and row
intervals. No hypothesis of any kind enters: no certificate, admissibility, actual return,
reflection or oddness premise; the signs (−1)^a are kept.

```text
[S4] ∀ (σ : SymbolField) (δ : Labels) (x : Cell), ↑↑(changedField σ δ x) - ↑↑(σ x) = changeContribution σ δ x
[S7] ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (j y₀ : Int), ((alternatingSum L fun a => ↑↑(changedField σ δ
  (j, y₀ + ↑a))) - alternatingSum L fun a => ↑↑(σ (j, y₀ + ↑a))) = alternatingSum L fun a =>
  changeContribution σ δ (j, y₀ + ↑a)
```

## §C Label balance from arc/cross consistency and zero boundaries (item 4: [S9]–[S19])

[S9] `label_north_south_eq_east_west` (helper; hypothesis: arc constancy on `tiling σ` only): each
tile pairs north with one of east, west and south with the other (`cases T <;> decide` on the closed
`Tile.mate` table), so the north-plus-south label sum equals the east-plus-west one. [S10], [S11]
(commissioned; arc constancy only): at an even cell the entry pair of the reviewed `entryPair`
(Symbols.lean:84) is (north, south), at an odd cell (east, west); the other identity is [S9]. They
are equalities of natural numbers; no `Parity` addition occurs. [S12] `column_label_flux`
(ChangeLabelBalance.lean:81) and [S13] (commissioned; cross-consistency and arc constancy only): the
reviewed `alternatingSum_telescope` (VisitFlux.lean:101) with f a = (d₁.val + d₂.val)(H a) and
g a = δ⟨H a, south⟩.val (west for rows); the step f a = g a + g (a + 1) is [S10] ([S11]) with
`δ (cross p) = δ p` at the north (east) edge, `cross ⟨(j, y), north⟩` being `⟨(j, y + 1), south⟩`
definitionally. Both boundary terms are kept, with (−1)^L. [S14], [S15] (helpers): both boundary
labels zero. [S16] `column_label_balance` (ChangeLabelBalance.lean:140) and [S17] (commissioned): for
an `AdmissibleChange` (AdmissibleChange.lean:63) on an interval whose two bounding cells are
unvisited, the lower boundary label comes from `unvisited_zero` at (j, y₀ − 1) (its north edge) and
cross-consistency, the upper one from `unvisited_zero` at (j, y₀ + L) (its south edge; east and west
edges for rows) — both DERIVED, not assumed. [S18], [S19] (commissioned): the reviewed
`MaximalColumnRun` (VisitFluxRuns.lean:178) and `MaximalRowRun` (VisitFluxRuns.lean:183) supply the
two unvisited bounding cells; their conjunct "every cell of the run is visited" is not used. Of
`AdmissibleChange` only `cross_consistent`, `arc_constant` and `unvisited_zero` are used, never
`gamma_zero`, `next_gamma_zero` or `companion_zero`. The balance is not a new invariant: no
component, residual curve, curve finiteness, planar potential, Jordan argument or enumeration
enters — only the finite local telescoping and the two zero boundary labels.

```text
[S10] ∀ (σ : SymbolField) (δ : Labels) (x : Cell), (∀ (p : LatticeHalfEdge), δ ((tiling σ).internal p) = δ p)
  → entryLabelSum δ x = ↑(δ { cell := x, side := Side.north }) + ↑(δ { cell := x, side := Side.south })
[S11] ∀ (σ : SymbolField) (δ : Labels) (x : Cell), (∀ (p : LatticeHalfEdge), δ ((tiling σ).internal p) = δ p)
  → entryLabelSum δ x = ↑(δ { cell := x, side := Side.east }) + ↑(δ { cell := x, side := Side.west })
[S12] ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (j y₀ : Int), (∀ (p : LatticeHalfEdge), δ (cross p) = δ p) →
  (∀ (p : LatticeHalfEdge), δ ((tiling σ).internal p) = δ p) → (alternatingSum L fun a => ↑(entryLabelSum δ
  (j, y₀ + ↑a))) = ↑↑(δ { cell := (j, y₀), side := Side.south }) - (-1) ^ L * ↑↑(δ { cell := (j, y₀ + ↑L),
  side := Side.south })
[S13] ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (x₀ y : Int), (∀ (p : LatticeHalfEdge), δ (cross p) = δ p) →
  (∀ (p : LatticeHalfEdge), δ ((tiling σ).internal p) = δ p) → (alternatingSum L fun a => ↑(entryLabelSum δ
  (x₀ + ↑a, y))) = ↑↑(δ { cell := (x₀, y), side := Side.west }) - (-1) ^ L * ↑↑(δ { cell := (x₀ + ↑L, y), side
  := Side.west })
[S16] ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange σ V δ → V
  (j, y₀ - 1) = false → V (j, y₀ + ↑L) = false → (alternatingSum L fun a => ↑(entryLabelSum δ (j, y₀ + ↑a))) =
  0
[S18] ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange σ V δ →
  MaximalColumnRun V j y₀ L → (alternatingSum L fun a => ↑(entryLabelSum δ (j, y₀ + ↑a))) = 0
```

## §D The equivalence between N1 and Q_H (item 5: [S20]–[S36])

[S20], [S21] unfold [D5]. [S22] `entryLabelSum_eq_mask_add_two_both` (ChangeParityCount.lean:91)
(commissioned): d₁.val + d₂.val = [M] + 2[B] in `Nat`, by cases on M and B, each closed by a `Parity`
table (`decide`); the case M ∧ B is excluded by the reviewed `not_changeMask_of_both`
(AdmissibleChange.lean:107). [S23] (helper): with ε_σ = 1 − 2[parity σ = 1] (cases from the reviewed
`parity_cases` (Symbols.lean:71)), D_σ,δ = (d₁.val + d₂.val) − 2·([M ∧ parity 1] + [B]) in `Int`.
[S24] (helper): a constant factor leaves `alternatingSum`. [S25] `alternatingSum_indicators_emod_two`
(ChangeParityCount.lean:150) (helper): the alternating sum of two 0/1 indicators is congruent modulo 2
to the number of positions at which the first holds plus the number at which the second holds.
[S26] `change_sum_emod_four_of_label_balance` (ChangeParityCount.lean:188) (helper, along any cell
sequence H): if Σ_{a<L} (−1)^a (d₁.val + d₂.val)(H a) = 0, then (Σ_{a<L} (−1)^a D_σ,δ(H a)) % 4 =
2 · (`natParity` of the count).val. Its proof rewrites the summand by [S23], splits the sum by [S5]
and [S24], removes the balanced part, and reads the rest modulo 2 by [S25]. One step identifies, by
`Subsingleton.elim`, the `Decidable` instance of the indicator [M ∧ parity 1] as elaborated in the
statement of [S23] (`instDecidableAnd`) with the classical instance of the generic [S25] — the two
differ (a `#check` probe, round R20). [S27], [S28] (commissioned): [S26] at the canonical interval
under the explicit arc, cross and boundary conditions ([S14], [S15]). [S29], [S30] (commissioned):
the `AdmissibleChange`/maximal-run specialisations ([S18], [S19]). [S31], [S32] (commissioned):
q_H = 0 ↔ Q_H even, with no hypothesis. [S33], [S34] (commissioned): signed sum ≡ 0 (mod 4) ↔
q_H = 0, for an admissible δ on a maximal run. [S35], [S36] (commissioned, the failure form): q_H = 1
makes the signed sum ≡ 2 (mod 4).

**Where the signs disappear, and why only there.** Every identity before [S25] is an integer
identity that keeps the factors (−1)^a: the symbol difference [S7], [S8], the label telescoping
[S12], [S13] with both boundary terms, the pointwise [S22], [S23] and the balance [S16]–[S19]. Under
the balance the signed sum equals 0 − 2·A, with A = Σ_{a<L} (−1)^a · ([M ∧ parity 1] + [B])(H a),
which still carries its signs. Because of the factor 2, the residue of −2·A modulo 4 depends only on
A modulo 2, and modulo 2 every (−1)^a is 1. [S25] is the single step at which the signs are dropped;
it turns A into the plain count Q_H modulo 2, so the equivalences [S31]–[S36] hold only after this
reduction modulo two.

```text
[S22] ∀ (δ : Labels) (x : Cell), entryLabelSum δ x = (if changeMask δ x then 1 else 0) + 2 * if bothArcs δ x
  then 1 else 0
[S27] ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (j y₀ : Int), (∀ (p : LatticeHalfEdge), δ (cross p) = δ p) →
  (∀ (p : LatticeHalfEdge), δ ((tiling σ).internal p) = δ p) → δ { cell := (j, y₀), side := Side.south } = 0 →
  δ { cell := (j, y₀ + ↑L), side := Side.south } = 0 → (alternatingSum L fun a => changeContribution σ δ (j,
  y₀ + ↑a)) % 4 = 2 * ↑↑(columnChangeParity σ δ j y₀ L)
[S29] ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange σ V δ →
  MaximalColumnRun V j y₀ L → (alternatingSum L fun a => changeContribution σ δ (j, y₀ + ↑a)) % 4 = 2 *
  ↑↑(columnChangeParity σ δ j y₀ L)
[S31] ∀ (σ : SymbolField) (δ : Labels) (j y₀ : Int) (L : Nat), columnChangeParity σ δ j y₀ L = 0 ↔
  columnChangeCount σ δ j y₀ L % 2 = 0
[S33] ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange σ V δ →
  MaximalColumnRun V j y₀ L → ((alternatingSum L fun a => changeContribution σ δ (j, y₀ + ↑a)) % 4 = 0 ↔
  columnChangeParity σ δ j y₀ L = 0)
[S35] ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange σ V δ →
  MaximalColumnRun V j y₀ L → columnChangeParity σ δ j y₀ L = 1 → (alternatingSum L fun a =>
  changeContribution σ δ (j, y₀ + ↑a)) % 4 = 2
```

## §E The actual-collision specialisation with derived assumptions (item 6: [S37]–[S44])

[D10] `blankReturnChange r s` is δ(q) = `historyParity` (DecisionDomains.lean:269) at r plus that at
s, the sum of the actual crossing parities at the two returns; [S37] unfolds it. [S38]
`column_run_change_balance_of_returns` (CollisionRunConstraints.lean:60) and [S39] (helpers; any r
and s, any δ — no ordering, no oddness, no admissibility): if V_s = V_r and σ_s = `changedField` σ_r
δ, then on every maximal run of V_r the signed change sum of σ_r and δ is ≡ 0 (mod 4). The proof is
the commission's route: the reviewed symbol run balance `column_run_symbol_balance`
(VisitFluxRuns.lean:188) (rows: `row_run_symbol_balance` (VisitFluxRuns.lean:193)) applied at r AND
at s, the run transported along the actual equality V_s = V_r, the field identity rewritten into the
sum at s, and the exact symbol difference [S7] ([S8]).

[S40] `collision_change_data` (CollisionRunConstraints.lean:88) (commissioned): for odd r and s with
`BlankReturnDataEq` (ReturnDataBridge.lean:57) r s, five DERIVED facts. The equalities of the visited
sets, of the full rotor fields and of the complete stored records are the three conjuncts of the
relation, read through the reviewed bridge `blankReturnDataEq_iff` (ReturnDataBridge.lean:64);
`AdmissibleChange` σ_r V_r δ and σ_s = `changedField` σ_r δ are the first two components of the
reviewed classification `blank_returns_classification` (ReflectionReturns.lean:162), which is where
oddness enters. No ordering of r and s is needed.

[S41] `collision_column_run_constraint` (CollisionRunConstraints.lean:97) and [S42] (commissioned,
the public corollary): the premises are exactly r < s, r % 2 = 1, s % 2 = 1, `BlankReturnDataEq r s`
— the interface of the reviewed `not_determinedByData_of_collision` (ReturnDataInjectivity.lean:93)
— and the maximal run; the conclusions are the signed congruence, q_H = 0 and Q_H even. The five
facts are derived inside the proof from [S40], never premises; no equal-label premise occurs; r < s
belongs to the interface and is not used by the proof. [S43], [S44] (commissioned) restate them with
the visited set and the symbols of the actual walker state at T_r of the original blank start,
through the reviewed `W_returnTime_visited` (Returns.lean:203) and `W_returnTime_symbols`
(Returns.lean:199); δ is already made of actual crossing parities, and no lap visit is identified
with a departure count. Both absolute indices r and s stay in every statement; no walk is restarted
at σ_r.

```text
[S40] ∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s → visitedIter r blank emptyVisited =
  visitedIter s blank emptyVisited ∧ (∀ (x : Cell), rotorOf (lapIter s blank x) = rotorOf (lapIter r blank x))
  ∧ stageRecord (lapIter r blank) (visitedIter r blank emptyVisited) = stageRecord (lapIter s blank)
  (visitedIter s blank emptyVisited) ∧ AdmissibleChange (lapIter r blank) (visitedIter r blank emptyVisited)
  (blankReturnChange r s) ∧ lapIter s blank = changedField (lapIter r blank) (blankReturnChange r s)
[S41] ∀ (r s : Nat), r < s → r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s → ∀ (L : Nat) (j y₀ : Int),
  MaximalColumnRun (visitedIter r blank emptyVisited) j y₀ L → (alternatingSum L fun a => changeContribution
  (lapIter r blank) (blankReturnChange r s) (j, y₀ + ↑a)) % 4 = 0 ∧ columnChangeParity (lapIter r blank)
  (blankReturnChange r s) j y₀ L = 0 ∧ columnChangeCount (lapIter r blank) (blankReturnChange r s) j y₀ L % 2
  = 0
[S43] ∀ (r s : Nat), r < s → r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s → ∀ (L : Nat) (j y₀ : Int),
  MaximalColumnRun (W blank (returnTime blank ⋯ r)).visited j y₀ L → (alternatingSum L fun a =>
  changeContribution (W blank (returnTime blank ⋯ r)).symbols (blankReturnChange r s) (j, y₀ + ↑a)) % 4 = 0 ∧
  columnChangeParity (W blank (returnTime blank ⋯ r)).symbols (blankReturnChange r s) j y₀ L = 0 ∧
  columnChangeCount (W blank (returnTime blank ⋯ r)).symbols (blankReturnChange r s) j y₀ L % 2 = 0
```

## §F The conditional exclusion and its same-visited-set restriction (item 7: [S45]–[S48])

[S45], [S46] (commissioned, the signed-congruence failure form; no admissibility, oddness or
ordering): on a maximal run of V_r, if the signed change sum of σ_r and δ is ≢ 0 (mod 4), then no
return s has σ_s = `changedField` σ_r δ together with V_s = V_r — by contradiction with [S38]
([S39]) at r and the proposed s. [S47] `column_run_excludes_changed_return`
(CollisionRunConstraints.lean:148) and [S48] (commissioned, the q_H = 1 form, for an admissible δ):
q_H = 1 makes the sum ≡ 2 (mod 4) by [S35] ([S36]), hence ≢ 0, and [S45] ([S46]) applies. The base
return r need not be odd, the proposed return s need not be odd, and no ordering is assumed. For an
admissible δ on a maximal run the two forms are the same criterion: q_H = 1 gives a sum ≡ 2, hence
≢ 0 (mod 4), by [S35] ([S36]); conversely a sum ≢ 0 (mod 4) gives q_H ≠ 0 by [S33] ([S34]), that is
q_H = 1, `Parity` having the two values 0 and 1 (the reviewed `parity_cases` (Symbols.lean:71)). This
last step is a remark of this report, not a separate declaration.

What is excluded: a return s WITH THE SAME VISITED SET as r (V_s = V_r) whose symbol field is
`changedField` σ_r δ. What is not excluded: the changed symbol field occurring at a return with a
different visited set; and nothing is said about a δ with q_H = 0 on every run.

```text
[S45] ∀ (r : Nat) (δ : Labels) (L : Nat) (j y₀ : Int), MaximalColumnRun (visitedIter r blank emptyVisited) j
  y₀ L → (alternatingSum L fun a => changeContribution (lapIter r blank) δ (j, y₀ + ↑a)) % 4 ≠ 0 → ¬∃ s,
  lapIter s blank = changedField (lapIter r blank) δ ∧ visitedIter s blank emptyVisited = visitedIter r blank
  emptyVisited
[S47] ∀ (r : Nat) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange (lapIter r blank) (visitedIter r blank
  emptyVisited) δ → MaximalColumnRun (visitedIter r blank emptyVisited) j y₀ L → columnChangeParity (lapIter r
  blank) δ j y₀ L = 1 → ¬∃ s, lapIter s blank = changedField (lapIter r blank) δ ∧ visitedIter s blank
  emptyVisited = visitedIter r blank emptyVisited
```

## §G What remains unproved about alternatives at actual returns

NOT CLAIMED (the commission's list):
- that some admissible change at an actual return has q_H = 1;
- that a request, twin or collision exists;
- that all nonzero admissible changes violate the criterion;
- that every alternative satisfying all run constraints is reachable;
- determination or non-determination on R.

None of these is proved or refuted here. In particular this milestone does not show whether the exclusion
[S45]–[S48] ever applies at an actual return — no admissible change with q_H = 1 on a maximal run of some
V_r is exhibited — nor whether an alternative that passes every run constraint occurs as a blank return.

The dependency of any refutation of `BlankReturnDataEq r s`. No theorem of this milestone refutes
it. Through [S47] ([S48]) a refutation would need a δ with q_H = 1 on some maximal run of V_r that is
tied to s by the field identity σ_s = `changedField` σ_r δ (and by V_s = V_r). `collision_change_data`
supplies that tie only for δ = `blankReturnChange r s`, and for this δ [S41], [S42] give q_H = 0 on
every run under the same hypotheses. An arbitrary δ with q_H = 1 therefore says nothing about
`BlankReturnDataEq r s` by itself. Whether two distinct odd returns satisfy the relation —
`OddBlankReturnDataInjective` (ReturnDataInjectivity.lean:47) — stays OPEN: no collision is exhibited
or excluded, and no admissible change at an actual return is exhibited.

## §H Correspondence with the planar-enclosure report

`docs/m6_planar_enclosure_report.md`: §5 (lines 130–160; N1–N4 and (Q_H) at lines 132–139), Appendix A.6
(lines 249–254) and the appended corrections (lines 282–381; (b), (c) and (e) in particular), read as paper
claims to prove.

| the report | this milestone | status |
|---|---|---|
| ε (line 134; ε = 1 − 2[σ_r odd], line 251) | [D1], [S1], [S23] | FORMALISED |
| σ_s = `toggleOn` σ_r M, the change on M (lines 132–134) | [D2], [S4], [S7], [S8] | FORMALISED |
| M; D₂, "δ = 1 on both arcs" (lines 136, 250–251) | `changeMask`; [D4] | FORMALISED |
| the A.6 run balance (lines 249–251) | [S22] with [S16]–[S19] | FORMALISED, another route |
| N1 for every maximal run H of V_r (lines 133–134) | [S41]–[S44] | FORMALISED |
| (Q_H) and its equivalence with N1 (lines 135–136, 251–252) | [D5]–[D9], [S26]–[S36] | FORMALISED |
| "is no blank stage field" (lines 148–149) | [S45]–[S48] | FORMALISED, same visited set |
| N2, N3, N4 (lines 136–139) | — | NOT FORMALISED |
| q_H over F₂ and its quadratic structure (lines 252–254) | — | NOT FORMALISED |
| the class-level witness (Example E, A.5) | — | NOT FORMALISED |

Discrepancies (recorded here; the old text is not edited):
- Notation (lines 135 and 252): line 135 gives the name q_H(δ) to the natural-number count
  #{x ∈ H ∩ M : σ_r(x) odd} + #{x ∈ H : δ = 1 on both arcs} and states that it "is even", while
  line 252 uses q_H(δ) for an element of F₂. The commission separates Q_H (the count) from q_H (its
  parity through `natParity`); the Lean names follow the commission ([D6], [D7] the count; [D8],
  [D9] the parity), and [S31], [S32] relate the two.
- Route, not statement (lines 249–251): A.6 obtains Σ_{H∩M} (−1)^pos = −2 Σ_{H∩D₂} (−1)^pos from the
  finiteness of the δ = 1 curves (`component_finite_at_return` (CurvePeriod.lean:53)) and the run
  balance applied to each curve, calling it certificate-level. Here the same balance ([S22] with
  [S16]–[S19]) is derived by finite local telescoping from the two unvisited boundary cells, using
  only the admissibility fields `cross_consistent`, `arc_constant` and `unvisited_zero` — no curve,
  component or finiteness, as the commission prescribes and in line with correction (e).
No discrepancy of mathematical substance was found in the N1, (Q_H) and A.6 passages (lines 133–136,
249–252) or in corrections (b), (c) and (e). Readings used: "δ = 1 on both arcs" (line 136) is B(x) on
the two entry sides, one per arc, as the commission defines it (the readings agree under arc
constancy); "pos x" (line 134) is the offset a from the first cell of the run, and a global sign does
not change ≡ 0 (mod 4) nor 2 · q_H (mod 4).

## §I Deferred

N2, N3 and N4; quadratic polarisation of q_H and the classification of its kernel; a new
independence witness; an example at an actual return; residual elimination; operational
integration. Whether any collision exists: `OddBlankReturnDataInjective` remains neither proved nor
refuted.

## Index of declarations and their assumptions

Added by the orchestrating session. "Assume(s)" lists the hypotheses beyond the universally quantified
variables; "none" means the statement has no hypothesis. "Helper" marks a statement fixed by the brief beyond
the commission's literal list. A "maximal run of V" is a `MaximalColumnRun` for the column statement and a
`MaximalRowRun` for the row statement; T_r is the r-th return time of the blank start.

`ChangeSymbols.lean` (item 3):
- [D1] `paritySign` (ChangeSymbols.lean:31), [D2] `changeContribution` (ChangeSymbols.lean:35): definitions.
- [S1] `flip0_val_sub` (ChangeSymbols.lean:40). Helper. Assumes: none.
- [S2] `changeContribution_of` (ChangeSymbols.lean:46). Helper. Assumes: `changeMask δ x`.
- [S3] `changeContribution_of_not` (ChangeSymbols.lean:50). Helper. Assumes: `¬ changeMask δ x`.
- [S4] `changedField_val_sub` (ChangeSymbols.lean:55). Assumes: none.
- [S5] `alternatingSum_sub` (ChangeSymbols.lean:65), [S6] `alternatingSum_changedField_sub`
  (ChangeSymbols.lean:78). Helpers. Assume: none.
- [S7] `column_changedField_sum_sub` (ChangeSymbols.lean:85), [S8] `row_changedField_sum_sub`
  (ChangeSymbols.lean:89). Assume: none.

`ChangeLabelBalance.lean` (item 4):
- [D3] `entryLabelSum` (ChangeLabelBalance.lean:39): definition.
- [S9] `label_north_south_eq_east_west` (ChangeLabelBalance.lean:44). Helper. Assumes: arc constancy,
  `∀ p, δ ((tiling σ).internal p) = δ p`.
- [S10] `entryLabelSum_eq_north_add_south` (ChangeLabelBalance.lean:63), [S11]
  `entryLabelSum_eq_east_add_west` (ChangeLabelBalance.lean:72). Assume: arc constancy.
- [S12] `column_label_flux` (ChangeLabelBalance.lean:81), [S13] `row_label_flux`
  (ChangeLabelBalance.lean:103). Assume: cross-consistency, `∀ p, δ (cross p) = δ p`, and arc constancy.
- [S14] `column_label_balance_of_zero_boundary` (ChangeLabelBalance.lean:125), [S15]
  `row_label_balance_of_zero_boundary` (ChangeLabelBalance.lean:132). Helpers. Assume: cross-consistency,
  arc constancy and the two boundary labels equal to 0 (the south edges of (j, y₀) and (j, y₀ + L); the west
  edges of (x₀, y) and (x₀ + L, y)).
- [S16] `column_label_balance` (ChangeLabelBalance.lean:140), [S17] `row_label_balance`
  (ChangeLabelBalance.lean:153). Assume: `AdmissibleChange σ V δ` and the two bounding cells unvisited
  ((j, y₀ − 1) and (j, y₀ + L); (x₀ − 1, y) and (x₀ + L, y)).
- [S18] `column_run_label_balance` (ChangeLabelBalance.lean:164), [S19] `row_run_label_balance`
  (ChangeLabelBalance.lean:168). Assume: `AdmissibleChange σ V δ` and a maximal run of V.

`ChangeParityCount.lean` (item 5):
- [D4] `bothArcs` (ChangeParityCount.lean:41), [D5] `positionCount` (ChangeParityCount.lean:46), [D6]
  `columnChangeCount` (ChangeParityCount.lean:51), [D7] `rowChangeCount` (ChangeParityCount.lean:57), [D8]
  `columnChangeParity` (ChangeParityCount.lean:62), [D9] `rowChangeParity` (ChangeParityCount.lean:66):
  definitions.
- [S20] `positionCount_zero` (ChangeParityCount.lean:70), [S21] `positionCount_succ`
  (ChangeParityCount.lean:74). Helpers. Assume: none.
- [S22] `entryLabelSum_eq_mask_add_two_both` (ChangeParityCount.lean:91). Assumes: none.
- [S23] `changeContribution_eq_labelSum_sub` (ChangeParityCount.lean:109), [S24] `alternatingSum_mul_left`
  (ChangeParityCount.lean:139), [S25] `alternatingSum_indicators_emod_two` (ChangeParityCount.lean:150).
  Helpers. Assume: none.
- [S26] `change_sum_emod_four_of_label_balance` (ChangeParityCount.lean:188). Helper. Assumes: the
  alternating sum of the entry-label sums along the cell sequence H is 0.
- [S27] `column_change_sum_emod_four` (ChangeParityCount.lean:215), [S28] `row_change_sum_emod_four`
  (ChangeParityCount.lean:222). Assume: cross-consistency, arc constancy and the two boundary labels equal
  to 0.
- [S29] `column_run_change_sum_emod_four` (ChangeParityCount.lean:228), [S30]
  `row_run_change_sum_emod_four` (ChangeParityCount.lean:234). Assume: `AdmissibleChange σ V δ` and a
  maximal run of V.
- [S31] `columnChangeParity_eq_zero_iff` (ChangeParityCount.lean:240), [S32] `rowChangeParity_eq_zero_iff`
  (ChangeParityCount.lean:249). Assume: none.
- [S33] `column_run_change_sum_zero_iff` (ChangeParityCount.lean:259), [S34] `row_run_change_sum_zero_iff`
  (ChangeParityCount.lean:273). Assume: `AdmissibleChange σ V δ` and a maximal run of V.
- [S35] `column_run_change_sum_of_parity_one` (ChangeParityCount.lean:286), [S36]
  `row_run_change_sum_of_parity_one` (ChangeParityCount.lean:294). Assume: `AdmissibleChange σ V δ`, a
  maximal run of V and q_H = 1 on it.

`CollisionRunConstraints.lean` (items 6 and 7):
- [D10] `blankReturnChange` (CollisionRunConstraints.lean:50): definition.
- [S37] `blankReturnChange_apply` (CollisionRunConstraints.lean:54). Helper. Assumes: none.
- [S38] `column_run_change_balance_of_returns` (CollisionRunConstraints.lean:60), [S39]
  `row_run_change_balance_of_returns` (CollisionRunConstraints.lean:74). Helpers. Assume: V_s = V_r,
  σ_s = `changedField` σ_r δ and a maximal run of V_r.
- [S40] `collision_change_data` (CollisionRunConstraints.lean:88). Assumes: r and s odd and
  `BlankReturnDataEq r s`.
- [S41] `collision_column_run_constraint` (CollisionRunConstraints.lean:97), [S42]
  `collision_row_run_constraint` (CollisionRunConstraints.lean:108). Assume: r < s, r and s odd,
  `BlankReturnDataEq r s` and a maximal run of V_r.
- [S43] `collision_column_run_constraint_at_returns` (CollisionRunConstraints.lean:118), [S44]
  `collision_row_run_constraint_at_returns` (CollisionRunConstraints.lean:125). Assume: r < s, r and s odd,
  `BlankReturnDataEq r s` and a maximal run of the visited set of the walker state at T_r.
- [S45] `column_run_excludes_changed_return_of_sum` (CollisionRunConstraints.lean:133), [S46]
  `row_run_excludes_changed_return_of_sum` (CollisionRunConstraints.lean:140). Assume: a maximal run of V_r
  on which the signed change sum of σ_r and δ is ≢ 0 (mod 4).
- [S47] `column_run_excludes_changed_return` (CollisionRunConstraints.lean:148), [S48]
  `row_run_excludes_changed_return` (CollisionRunConstraints.lean:157). Assume: `AdmissibleChange` σ_r V_r δ,
  a maximal run of V_r and q_H(σ_r, δ) = 1 on it.

## Verification

All times GMT, 2026-11-14 (scratch logs; copies `compile_rounds.txt`, `failures_and_reruns.txt`).
- Compile rounds: R00 13:43:38 API probe (`#check` only), exit 0; R01 13:51:59 the combined draft
  with the deliberately failing `example : ¬ (0 : Nat) = 0 := by decide`: exactly that one error;
  R02 13:52:18 without it: exit 0, no output; R03 13:54:12 `lake build TurmiteLean.Parity.All`: 236
  jobs, no warning; R04 13:54:41 `lake env lean` of each new module: no output; R05 13:55:01 tail
  probes: exactly one error each, at the probe line; R06 13:58:37 `#check @` of the 58 names: no
  diagnostic. Every statement closed in its first form. After the D1 fix: R09 14:08:37 the corrected
  module standalone, exit 0; R10 14:08:58 rebuild, 236 jobs, no warning; R11 the module, no output;
  R12 14:09:20 its tail probe, one error at the probe line. R20 14:31:11 an instance probe.
- Pre-checks (13:56:32, rerun 14:09:39): 58 declarations by the generator's regex; no comment line
  starting with a declaration keyword; none of the six forbidden words, `if_pos`, `if_neg`, `#eval`,
  `#reduce`, `example`, `instance`, `structure`, `class`, `unfold` or `simp`; `open Classical` once,
  on the line after `namespace`; no `L - 1`; clash check: 0 clashes against 758 other `.lean` files of
  the repository tree and the 6,195 prior printed signatures.
- `decide` (the tactic): [S1] the four-case `flip0` table over `Symbol`; [S9] `cases T <;> decide` on
  the two-tile `Tile.mate` table; three closed `Parity` tables in [S22]; twice ¬ (0 : Parity) = 1 in
  [S23]. The other occurrences of the word are the `Bool` function `decide (P a)` in [D5] and [S21].
- Dry audit (14:06:08–14:15:28, outputs into scratch only): round 1 found two matcher records (D1);
  round 2, after the fix, 10,978 records; the evidence statements and audit equal round 2's.
- Verifier, ONE invocation, 14:15:57–14:18:25, exit 0, last line `verify_parity: PASS`, no line with
  "warning" or "error"; 213 `Compiled …` lines; "Proof-source scan passed for 215 Lean files";
  signatures 6,195 → 6,253; kernel records 10,893 → 10,978; "Preserved all 548 baseline named
  signatures and 1198 kernel dependency records."
- New kernel records (85): the 58 declarations; 25 abstracted proof terms `<declaration>._proof_1_k`,
  one per `omega` goal of the owning proof (`changeContribution_eq_labelSum_sub` 4,
  `alternatingSum_indicators_emod_two` 3, `column_label_flux`, `row_label_flux`, the two
  `run_change_sum_zero_iff` 2 each, ten other theorems 1 each); and `paritySign._proof_1`,
  `bothArcs._proof_1`, each `NeZero (1 + 1) := Nat.instNeZeroSucc`, the instance proof inside the
  `Parity` literal 0 of [D1] and 1 of [D4], abstracted from the fixed definition texts (the kind of
  the existing `parity._proof_1`, `natParity._proof_1`). No `.eq_n`, `.match_n`, `_simp`,
  `_sparseCasesOn` or other record; no new record of an existing name. Axiom sets of the 85: none 4,
  `propext` 6, `propext, Quot.sound` 13, `propext, Classical.choice, Quot.sound` 62.
- Inclusion check (14:20:48): 17 PASS, exit 0; failure test (14:21:05; one existing record line of a
  scratch copy's new audit altered to another well-formed axiom list): exit 1.
- Conformance (14:21:51–14:21:56): 48 `#check (… : Prop)` with 48 `example : <statement> := <name>`,
  the ten definition examples (`rfl`; `Iff.rfl` for [D4]) and ten `#check` of the arrow types of the
  definition blocks (read by the scope scan): exit 0, no error or warning. All texts were extracted
  by script from §9 of the brief (sha256 576865f4…cb9c; `brief_statements.txt`).
- Lean-level negative controls: exit 1, exactly 12 "Type mismatch" errors, each at its own example:
  N1 [S4] with the two sides of the subtraction exchanged; N2 [S1] with 1 and −1 exchanged; N3 [S22]
  without the both-arcs term; N4 [S26] without the both-arcs count; N5 [S14] without its upper
  zero-boundary hypothesis; N6 [S16] without `V (j, y₀ - 1) = false →`; N7 [S12] without its upper
  boundary term; N8 [S47] and N9 [S45] without the same-visited-set conjunct; N10 [S41] with the
  desired collision conclusion inserted as a premise; N11 [S41] with `AdmissibleChange …
  (blankReturnChange r s) →` inserted as a premise; N12 [S29] modulo 2.
- Scope scan (14:22:10): PASS — (a) the declarations equal §9's list per module and in order; (b) no
  forbidden name outside comments, docstrings and import paths, `W` and `returnTime` only in [S43],
  [S44]; (c) every source statement equals its brief block, the printed shape checks of [S4],
  [S12]–[S17], [S41]–[S48] hold, no `L - 1`, `Nat.sub`, `Nat.pred`; (d) the 48 printed statements
  equal the conformance types and the 10 printed signatures the arrow types; (e) [S38] applies
  `column_run_symbol_balance` at r and at s, [S39] `row_run_symbol_balance` at r and at s, [S41],
  [S42] use [S40] with [S38], [S39], and [S47], [S48] use [S35], [S36] with [S45], [S46]. Controls
  (14:22:18), each exit 1: NC1 an inserted `AdmissibleChange … →` premise in a copy of [S41]; NC2 the
  printed [S47] without its same-visited-set conjunct; NC3 [S38]'s proof without
  `column_run_symbol_balance s`.
- Refusal rehearsal (14:04:56–14:05:01, scratch replica, `lake` and `lean` shimmed): 76 ok, 0 failed —
  75 refusals (EVIDENCE unset; `docs/m6_finite_flux_evidence` in seven forms; the 62 earlier
  archives; an existing directory, file and dangling symlink, a path outside docs/, docs itself),
  each exit 2 with "Nothing was built or written" and no build attempt, the replica's docs tree
  unchanged; the control passed the guard.
- Root `scripts/verify.sh` on a fresh replica (14:23:55–14:24:38): exit 0; output byte-identical to
  `docs/m6_finite_flux_evidence/existing_verify_sh_output.txt` (738 named declarations, 36 Lean
  files, 1552 audited, 548/1198 preserved); its three regenerated files equal the tracked copies.
- Kernel footprint (14:25:41): 58 `#print axioms`: none 4, `propext` 4, `propext, Quot.sound` 5,
  `propext, Classical.choice, Quot.sound` 45; all within {propext, Classical.choice, Quot.sound}.
- Archives (14:03:38 before; 14:19:09–14:19:30 after; rechecked 14:28:36): 86 directories, 4,310
  files identical (`shasum -a 256 -c` against this agent's list and the orchestrating session's); the
  63 verifier-protected directories hold 626 files (62 parity evidence directories 611, the
  scratch-proof archive 15), the 23 never-listed ones 3,684; untracked 1,514 identical; tracked:
  exactly the three permitted files differ.
- Failures and fixes of Phase A (per the scratch logs): L1 13:42:06 a time label in the agent's own
  clock estimated, not read (corrected by an appended line); F1 13:53:16 `cat -A` rejected by BSD
  cat in a read-only inspection (rerun with `od -c`, 13:53:30); D1 14:06:48 the dry audit found two
  matcher records minted by the pattern `intro … ⟨s, hf, hV⟩` in [S45], [S46] (the proofs now
  `obtain` the witness; module recompiled, rebuilt, re-probed, dry audit rerun 14:09:39–14:10:28);
  F2 14:14:52 the agent's scope-control driver stopped on its own assertion (a non-unique search
  text; anchored, rerun 14:15:27); L2 14:39:44 placement times in the agent's clock written without a
  reading (corrected). The logs record no tool refusal.
- After placement the agent re-checks this report's citations (`citation_check.py`, script and
  output in the evidence directory) and the tree, then commits (Phase B; its failures:
  `failures_and_reruns.txt`).

## Edits to existing files

- `TurmiteLean/Parity/All.lean`: four imports after `import TurmiteLean.Parity.VisitFluxHistory`, in
  dependency order (208 → 212 lines, 8,580 → 8,759 bytes).
- `scripts/verify_parity.sh`: exactly four edits (156 → 157 lines, 13,584 → 13,761 bytes; git 6
  insertions, 5 deletions; `sh -n` passes): (a) the header milestone list gains
  `m6-collision-constraints`; (b) the header archive list gains `docs/m6_finite_flux_evidence`; (c)
  the python `historical` list gains the same entry (63 entries, equal to the header list); (d) the
  compile loop gains `ChangeSymbols ChangeLabelBalance ChangeParityCount CollisionRunConstraints`
  before `All` (213 entries, one per Parity file). This is the "minimal verifier registration and
  archive-protection addition" of the commission's item 8; the 23 older tracked `*_evidence`
  directories that the parity verifier never listed are protected by the hash inventory, not by a
  verifier change.
- `scripts/parity/TheoremStatements.lean`: regenerated by the verifier (58 insertions).
- No other existing file changed; no existing report or archive was edited.

## Clock

GMT, 2026-11-14, from `date -u`: preflight 13:22:09–13:23:06; reading and design between the 13:23:22
and 13:42:06 readings; first Lean text `api_probe.lean` (written between 13:42:42 and 13:43:38) and
first compilation 13:43:38; generator 13:51:28; combined rounds 13:51:59 and 13:52:18; modules placed
between 13:52:50 and 13:53:16, `All.lean` between 13:53:42 and 13:54:12; build and module checks
13:54:12–13:55:03; pre-checks 13:56:32–13:58:41; scope scan (source) 14:01:54; verifier edits placed
between 14:02:31 and 14:02:46; inventory 14:03:38–14:04:03; rehearsal 14:04:56–14:05:01; dry audit
14:06:08–14:15:28 (the D1 fix 14:08:37–14:10:28); verifier 14:15:57–14:18:25; post-run checks
14:18:57–14:19:30; inclusion 14:20:48–14:21:06; conformance 14:21:51–14:21:56; scope scan and
controls 14:22:10–14:22:19; `verify.sh` replica 14:23:40–14:24:48; footprint 14:25:41; state and
preservation checks 14:28:09–14:28:42; corrections of the agent's logs 14:33:19 and 14:39:44–14:40:29;
hand-back A after 14:40:29. Phase B: see the commit message.

## Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the
orchestrating Claude Fable 5.2 session.
