# M2: the top-right footprint cell differs from every first-contact cell, in Lean

## 1. Status

The new module `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` holds one public theorem,
`topRight_cell_ne_first_contact`, kernel-checked by the pinned Lean 4.34.1 in the subagent's builds (section 6.1).
It is a checked proof of the commission's statement contract (section 3): the contract is formalised, and nothing
else in this report is called formalised. The theorem is conditional on its five hypotheses `u % 2 = 1`,
`v % 2 = 1`, `u < v`, `BlankReturnDataEq u v` and `FirstSinglePass u v ρ`, and nothing here asserts that a pair of
returns satisfying them exists. As the commission says, "The reachability obstruction for ρ ≥ 4 remains open.",
"Whether c★ = x remains open in general." and "The commission supplies no base anchor, terminal-pair example or
exclusion, or reachability conclusion." The reviewed note is unchanged, two replacement passages for it are in
section 5, and the work is one local commit on the branch `lean/m2-top-right-cell-first-contact-2026-12-05`.

## 2. Starting point

Times are GMT on 2026-12-05. Items A1 to K are the orchestrating session's figures for this report
(`process/briefs/session_figures_phase4.txt` in the evidence folder), items L to Q, R to X and Y1 to Y7 their three
addenda (`process/briefs/phase5/session_figures_addendum.txt`, `process/briefs/phase6/session_figures_addendum_2.txt`,
`process/briefs/phase6b/session_figures_addendum_3.txt`; item U corrects item O). The baseline is commit
`d1a25f270b56f988d84e54ae7ff584ecab3006e4`, sole parent `0b4e7273aab33e7ae6c0e531bb8128e4a28eac67`, with
`lean-toolchain` reading `leanprover/lean4:v4.34.1` (item A2); the subagent confirmed HEAD and parent at 15:54:59
and Lean version 4.34.1 at 15:55:07. The session created the branch
`lean/m2-top-right-cell-first-contact-2026-12-05` at that commit (item A4). The commission refers to the reviewed note
`docs/m2_rho_ge_four_audit_corrections_note.md`, lines 19–33 (its section 1), 66 (its section 4) and 75 (its section
5); section 5 below gives the replacement passages for lines 66 and 75. The commission is recorded verbatim in
`docs/m2_top_right_cell_first_contact_instruction_verbatim.md`, placed by the session (61 lines, 13,402 bytes,
sha256 `2de459a065124d6f06d277c97dd4b5bf8b6a65d582331c5f6137639e695663be`; item A4).

The new sources are six files in two new directories; no existing file changed (`git diff --stat` was empty at
each of the subagent's state checks, by its log; the session's found no modified file, items G, L2, R3, Y2):

| new file | lines | bytes | sha256 |
|---|---|---|---|
| `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` | 284 | 19,698 | `ae0c51e0a7cd452c47d2fd8108ea4d7090bf1d032ace0cb3718bfe3759b0fb64` |
| `scripts/plateau_top_right_cell/KernelAudit.lean` | 81 | 5,381 | `c169195d9de0a0e6727f5e407e3915510f0120ffeb2e37d10665cbdf8ee63824` |
| `scripts/plateau_top_right_cell/TheoremStatements.lean` | 5 | 353 | `65e49376322aeb950bbdfa8d5b7a353715cf2cb56395e7d082ee0d15405e2454` |
| `scripts/plateau_top_right_cell/check_outputs.py` | 527 | 28,991 | `6983eff6ee9d15b73769a614eaa66f6bf962e245e4cf9c27e1a292dfe579fd56` |
| `scripts/plateau_top_right_cell/expected_theorem_statements.txt` | 43 | 3,016 | `eb2ebc4a009932f3923557a7409496cf1f75c2fa45d2f821ce8114ef29a7d038` |
| `scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` | 510 | 34,793 | `7e6c5bde9c66ba9028356d5d21457742f006f7e810e3b2bac17a920dfdabff1d` |

## 3. The theorem and the contract

`topRight_cell_ne_first_contact` lies in the namespace `TurmiteLean.Highways.PlateauTopRightCell` of the module
`TurmiteLean.Highways.PlateauTopRightCell.FirstContact`. Its arguments, in order: `(u v ρ : Nat)`, `u % 2 = 1`,
`v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ`. Its conclusion is the commission's
contract; the commission's predicate and contract, quoted in its notation:

```text
  TopRight F c :=
    c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧ (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1)

  ∃ c★ : Cell, TopRight F c★ ∧
    departureCount Parity.blank (t u) (t v - t u) c★ = 1 ∧
    (∀ y : Cell, SinglePass u v ρ y → c★ ≠ y)
```

Lean's own print of the statement, fully qualified and with proof terms printed, copied by script from the run of
record's `plateau_top_right_cell_theorem_statements.txt`:

```text
TurmiteLean.Highways.PlateauTopRightCell.topRight_cell_ne_first_contact : ∀ (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
            ∃ c,
              (c ∈
                    TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                      (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                        (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) u)
                      (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                        (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) v) ∧
                  (∀ (d : TurmiteLean.Cell),
                      d ∈
                          TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                              (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                              u)
                            (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                              (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                              v) →
                        d.snd ≤ c.snd) ∧
                    ∀ (d : TurmiteLean.Cell),
                      d ∈
                          TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                              (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                              u)
                            (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                              (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                              v) →
                        d.snd = c.snd → d.fst ≤ c.fst) ∧
                TurmiteLean.Parity.departureCount TurmiteLean.Parity.blank
                      (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                        (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) u)
                      (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) v -
                        TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) u)
                      c =
                    1 ∧
                  ∀ (y : TurmiteLean.Cell), TurmiteLean.Highways.PlateauFirstContact.SinglePass u v ρ y → c ≠ y
```

In the commission's notation, used below, t(r) is `returnTime Parity.blank blank_blockAligned.finiteRotorSupport r`,
F is `walkFootprint Parity.blank (t u) (t v)` (the head cells at the times t u, …, t v − 1) and TopRight F c is the
predicate above; the statement writes all three out. c★, the theorem's `c`, is chosen once, before the quantifier
over y: the shape is `∃ c, (…) ∧ … ∧ ∀ (y : TurmiteLean.Cell), …`. `SinglePass`, quoted by script from
`TurmiteLean/Highways/PlateauFirstContact/Contact.lean:52` (its `x` is a bound variable), counts the visits of the
lap at offset k, in `SinglePass u v ρ y` the lap u + ρ:

```lean
def SinglePass (i j k : Nat) (x : Cell) : Prop :=
  returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1
```

The theorem is uniform in ρ and has no slide-failure hypothesis. The commissioned case, 4 ≤ ρ with the immediate
+2 slide failing (`¬ BlankReturnDataEq (u + 2) (v + 2)`), and ρ = 4 are discharged by elaboration. In example (3)
of the session's `orchestrator_checks/conform_orch.lean.txt` the two further hypotheses are present and unused, the
theorem being applied to the other five (item C1); example (4) does the same at ρ = 4. The subagent's
`subagent/phase1/conform.lean.txt` (16:13:14, exit 0) binds them as `_h4` and `_hslide` in its examples (ii) and
(iii), each closed by the theorem applied to the five hypotheses alone. No second public form for a prescribed cell
was published (item B2); `one_departure_ne_singlePass`, the helper for arbitrary one-departure cells, is private.

## 4. Proof

Where. The witness: `topRight_footprint_witness`, module lines 139–196. The two lap-to-departure implications: the
private theorem `lap_visit_departure_pos` (lines 121–137), applied in `singlePass_two_departures` at line 238 to the
lap u + ρ and at line 239 to the later lap j.

The route against the three bullets of the commission's section 2:

- First bullet. `exists_topRight` on F, nonempty by `walkFootprint_ne_nil`, gives a cell with the two maxima and
  absent north and east neighbours, and that cell is returned (lines 171–176). `corner_visit_count` (north and
  east; poses equal by `atOrigin_W_returnTime`) gives one or two departures (lines 158–165, 177–178); two are
  excluded as in `extremal_single_visit`, by `W_symbols_interval`, `rotorOf_add_two` and `switchRotor_ne` against
  the rotor conjunct read through `W_returnTime_symbols` (lines 166–170, 180–196).
- Second bullet (`singlePass_later_lap`, lines 198–228). Mask membership (`returnMask`, `changeMask`) gives a
  half-edge ⟨y, s⟩ with `labelDifference u v ⟨y, s⟩ = 1`. In the opposite order to the bullet,
  `historyParity_blank_const_off_gamma` over the whole interval gives a lap u + m, m < v − u, through it, and
  `labelDifference_zero_on_gamma` excludes m ≤ ρ, so u + ρ < j = u + m < v.
- Third bullet. `gammaCell_iff` gives y a positive visit count on the lap j (line 224). The bridge takes the
  commission's short route: `visitCount_le_two` makes a positive count one or two; `lapIter_succ'` rewrites the next
  stage field, and the `show` at line 130 unfolds the definition `lapSymbols` to the symbol plus the count's
  increment; `symbol_add_increment_ne` makes it differ; `departureCount_pos_of_symbol_ne` (`W_symbols_interval`,
  `W_returnTime_symbols`), on the lap's interval ordered by `returnTime_lt` (line 127), turns the change into a
  departure. `departureCount_split_returns` (`departureCount_add`, `returnTime_lt_of_lt`) cuts [t u, t v) into five
  pieces, two of them holding departures; so y has two, and differs from every cell with one.

Besides the six helpers named in this section, the module has `blank_returnTime_mono` (monotone return times) and
`one_departure_ne_singlePass` (one departure excludes first contact); all eight are private.

Of the bridges ("Derive each bridge in Lean or import a declaration that supplies it"), the module derives the
lap-to-departure bridge, the split of an interval of return times and the monotonicity of return times; the others
are the imported declarations named above. Further departures from the route: the contradiction runs through "every
first-contact cell has at least two departures"; of the two corner lemmas the proof uses `corner_visit_count`;
`firstSinglePass_lt` is not needed. The subagent wrote the proof from the commission's route and the Lean sources,
without opening the earlier reports (its steps log, Phase 1 step 1); the proof rests on declarations of the library
alone.

## 5. Two replacement passages for the reviewed note

The reviewed note `docs/m2_rho_ge_four_audit_corrections_note.md` stays as it was committed: it is the evidence of
the paper milestone, and this milestone changes no byte of it. The independent review of that milestone asked for
two wording corrections. The two passages below replace the affected clauses of the note's lines 66 and 75;
everything else on those two lines stands as written, and what is retained is listed under "Retained".

Notation. c★ is the top-right cell of the footprint F, the witness `c` of `topRight_cell_ne_first_contact`. y is
any first-contact cell, a cell with `SinglePass u v ρ y`. x is the selected offset-3 companion of the earlier
reports; no statement of this milestone concerns it, and whether c★ = x remains open in general. In the Lean
sources the letter `x` also occurs as a bound variable for an arbitrary cell: in four private helpers of the new
module (three signatures and one hypothesis inside a proof) and in inherited definitions such as `SinglePass`. Such
a binder is not the companion.

### 5.1 Line 66

Line 66 of the note gives two replacement wordings for line 65 of the audit. The first of them,

> "(i) M6's earlier-even, one-visit extremal cell in M, its support arc located by this audit in the base tiling
> (link 5) and separated by the correction note from every contact cell"

is replaced by

> "M6 identified the earlier-even, one-visit extremal cell in the mask. The audit located the south–west support arc
> of c★ in the common base tiling. The correction note showed on paper that the cell c★ differs from every
> first-contact cell y. Whether their incident support arcs can lie on the same base curve remains open."

This is the commission's passage, as issued. Two remarks belong with it wherever it is used.

- Kernel status. The commission asks: "Attribute kernel status to the new cell inequality once verified." The
  passage's third sentence records what the correction note did, on paper. The inequality itself, c★ ≠ y, is now
  kernel-checked in Lean, by `topRight_cell_ne_first_contact` in
  `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` (item 3 below).
- The label. The passage carries no label "(i)". In the retained second wording (below), "(i)" still names the item
  that the passage now words: item (i) of the audit's line 65, the span that the note's first wording replaced. This
  is the session's reading; neither quoted text is altered for it.

Status of the four sentences, one by one:

1. The first is M6's paper result. Its attribution is unchanged, and this milestone proves nothing about the mask
   membership of c★ or about its symbols.
2. The second is the audit's paper deduction, and the arc-location argument keeps its existing paper status. This
   milestone adds no declaration about support arcs. The session knows of no inherited declaration that covers the
   argument; it did not search the library for one.
3. The cell inequality of the third sentence is now kernel-checked: `topRight_cell_ne_first_contact` proves c★ ≠ y
   for every cell y with `SinglePass u v ρ y`, for odd return indices u < v with `BlankReturnDataEq u v` and
   `FirstSinglePass u v ρ`. The theorem is uniform in ρ and has no slide-failure hypothesis, so it covers the
   commissioned case (4 ≤ ρ and failure of the immediate +2 slide), ρ = 4 included (section 6.2). The note's
   paper deduction stays in the note. The commission names the sweep and A.4 (c) of the earlier reports as proof
   guides; they are not premises of the Lean proof, which by the subagent's log was written without opening those
   reports and which rests on declarations of the library alone (section 4).
4. The fourth remains open. This milestone proves nothing about support arcs or base curves; the sentences about
   them in the passage are the commission's wording of an earlier paper result and of an open question.

Retained from line 66, unchanged: the lead-in of each wording, which names the span of the audit's line 65 that the
wording replaces and cites that line (for the first wording the span from `(i) the chronological orientation of 3–4`
to "(link 5)"; for the second the sentence `Neither concerns the record, the tiling or a rule domain at u or v.`);
and the second wording itself, "Neither concerns the record or a rule domain at u or v; (i) concerns the base
tiling, where it supplies a support curve."

### 5.2 Line 75

Two clauses of line 75 are affected: "(Lean states only K12's one-visit part, existentially)" and "no declaration
states c★'s facts together". Both are replaced by

> "Under equal endpoint poses and rotor fields, extremal_single_visit gives a single existential witness satisfying
> all three conclusions together. The cell has one departure in the interval, its earlier symbol is even, and its
> later symbol is its earlier symbol plus one. The baseline theorem statement leaves the witness unnamed. Its proof
> traces the choice to the top-right footprint cell. returns_even_cell_raised exports the increment and earlier
> evenness."

Where this is read in the sources. `extremal_single_visit` is `TurmiteLean/Parity/NonRepetition.lean:252`; its
hypotheses are a < b, equal head cells, equal headings and equal rotor fields at the two times, and its conclusion
is one existential cell with the three conjuncts (the count is written out as the `countP` expression by which
`departureCount` is defined). Its proof takes the cell from `extremal_cell_visits` (line 258), whose proof takes
it from `exists_topRight` applied to the walk footprint (line 202). `returns_even_cell_raised` is
`TurmiteLean/Parity/ReturnChronology.lean:43`; its proof drops the count (line 57).

What the new theorem exports for the named cell, exactly. `topRight_cell_ne_first_contact` gives a single
existential witness c★ (it does not state that the witness is unique) with, in the notation of section 3:

- c★ ∈ F, where F is walkFootprint Parity.blank (t u) (t v);
- every cell of F has second coordinate at most that of c★;
- every cell of F with the second coordinate of c★ has first coordinate at most that of c★;
- departureCount Parity.blank (t u) (t v - t u) c★ = 1: exactly one departure at the times from t u up to, not
  including, t v;
- c★ ≠ y for every cell y with `SinglePass u v ρ y`.

The first three are the commission's predicate TopRight F c★. As the commission notes, the coordinate maxima
identify one cell uniquely; that is a short paper argument (two such cells have equal second and then equal first
coordinates). This milestone adds no declaration for it.

The theorem exports nothing else. In particular it does not state that the symbol of c★ at return u is even, that
its symbol at return v is one higher, that c★ lies in the mask, which heading or rotor the one visit has, or that
the north and east neighbours of c★ are absent from F (the proof uses the last of these and does not export it).
Evenness and the increment remain stated by `extremal_single_visit` and `returns_even_cell_raised` for their unnamed
witness. This milestone adds no declaration that states them for the cell that the top-right predicate names, and
the session found no inherited one: its search by name (17:42 GMT) of the 331 Lean files of the library at the
baseline outside the six closed modules (the new module is not among them) finds the word `topRight`, with either
case of its first letter, only in the name `exists_topRight`: in the lemma itself
(`TurmiteLean/Parity/ExtremalCell.lean:67`, an existence statement), in its one inherited use, inside the proof of
`extremal_cell_visits` (`TurmiteLean/Parity/NonRepetition.lean:202`), whose statement is existential, and in two
comment lines. A declaration that writes the maxima out without that word would escape the search
(`orchestrator_checks/declaration_name_search_output.txt`).

Retained from line 75, unchanged: its label "Unresolved premises:" and the clauses "line 59, A.4 (c) and ctx₀'s
validity are not re-derived; the support arc's location is the audit's paper deduction, and K12 and C3 are M6's";
"a curve period's existence is read only through its use"; "c★ = x, and whether x is a contact cell at ρ = 4 and at
even ρ ≥ 6, stay OPEN; the gap of §4."

## 6. Verification

### 6.1 Builds

The subagent compiled the module once while developing it (16:06:50–16:06:53, exit 0; no compilation failed), built
it with `lake build TurmiteLean.Highways.PlateauTopRightCell.FirstContact` (16:10:11–16:10:15, exit 0, 182 jobs; the
module built in 3.5 s, inherited modules replayed), compiled the final file explicitly (`lake env lean`,
16:10:54–16:10:57, exit 0) and ran the repository build (`lake build`, 16:11:06, exit 0, "Build completed
successfully (35 jobs)."), each under `nice -n 19`. No warning occurred;
`#print axioms` lists `propext`, `Classical.choice` and `Quot.sound`. The repository build's default target, the
library `TurmiteLean`, has a root file without the word `Highways` (item P), and its log, that one line, names no
module: it does not compile the new module, which the explicit build, the explicit compilation and the focused
driver compile. Serial resources: by its log the subagent's Lean and Lake processes and shell-driver runs ran one at
a time; each command line the log gives carries `nice -n 19` (it gives none for the second inventory run or the
development run; the session's listing of the subagent's commands shows both with it, item Y5). By items O and U the
session's Lean, Lake, exporter and nanoda processes ran one at a time, never while the subagent was working, and
under `nice -n 19` (its nanoda step scripts, started without it, start those processes under it) except one
`lake --version` (15:50:23), which builds nothing.

### 6.2 The statement against the contract

The session fixed the statement before the brief (`orchestrator_checks/targets_fixed.lean.txt`, elaborated
15:47:58–15:48:02, exit 0; item B1). Its `orchestrator_checks/conform_orch.lean.txt` (16:20:38–16:20:41, exit 0)
closes four examples by the theorem: the fixed proposition verbatim, the contract in the commission's notation, the
commissioned case and that case at ρ = 4 (item C1). The printed type equals the printed target, with proof terms
printed and plainly (item C2); the run of record's captured signature equals it after the normalisation the
session's script states (item C3), and the driver's W11 pins that signature byte for byte. The subagent's separately
written `subagent/phase1/conform.lean.txt` closes four corresponding examples; its plain print equals the session's
print of the target once `Parity.blank` is written `blank` and white space is collapsed (16:13:32).

### 6.3 The focused driver

The commission: "Use the established focused procedure in docs/m2_plateau_mask_arcs_slide_failure_report.md
§§5.2–5.5." `scripts/plateau_top_right_cell/` holds `KernelAudit.lean` (the audit of every constant whose defining
module has the prefix `TurmiteLean.Highways.PlateauTopRightCell`), `TheoremStatements.lean` (the signature, proof
terms printed), `check_outputs.py` (the scan and the checks W1–W11), `expected_theorem_statements.txt` (Lean's
output, pinned by W11) and `verify_plateau_top_right_cell.sh` (the run into a fresh destination); the four program
files come from those of `scripts/plateau_slide_failure/` by 32 asserted replacements.

The run of record: 16:54:04–16:54:11, exit 0, last line `verify_plateau_top_right_cell: PASS`. Its inventory by
defining module and exact kernel identity (identities in `focused/plateau_top_right_cell_kernel_identities.txt`):
24 theorems, 1 public, 8 private helpers and 15 generated auxiliaries, all in `FirstContact`; only the three
foundations occur. The table is made by script from the run's files; `FirstContact` is
`TurmiteLean.Highways.PlateauTopRightCell.FirstContact`, the public name lies in
`TurmiteLean.Highways.PlateauTopRightCell`, and "(private)" stands for the prefix
`_private.TurmiteLean.Highways.PlateauTopRightCell.FirstContact.0.TurmiteLean.Highways.PlateauTopRightCell.`:

```text
i   kind  module        name                                               dependencies
0   thm   FirstContact  topRight_cell_ne_first_contact                     propext, Classical.choice, Quot.sound
1   thm   FirstContact  blank_returnTime_mono (private)                    propext, Classical.choice, Quot.sound
2   thm   FirstContact  departureCount_pos_of_symbol_ne (private)          propext
3   thm   FirstContact  departureCount_split_returns (private)             propext, Classical.choice, Quot.sound
4   thm   FirstContact  departureCount_split_returns._proof_1_1 (private)  propext, Classical.choice, Quot.sound
5   thm   FirstContact  departureCount_split_returns._proof_1_2 (private)  propext, Classical.choice, Quot.sound
6   thm   FirstContact  lap_visit_departure_pos (private)                  propext, Classical.choice, Quot.sound
7   thm   FirstContact  lap_visit_departure_pos._proof_1_1 (private)       propext, Classical.choice, Quot.sound
8   thm   FirstContact  one_departure_ne_singlePass (private)              propext, Classical.choice, Quot.sound
9   thm   FirstContact  one_departure_ne_singlePass._proof_1_1 (private)   propext, Classical.choice, Quot.sound
10  thm   FirstContact  singlePass_later_lap (private)                     propext, Classical.choice, Quot.sound
11  thm   FirstContact  singlePass_later_lap._proof_1_1 (private)          propext, Quot.sound
12  thm   FirstContact  singlePass_later_lap._proof_1_2 (private)          propext, Quot.sound
13  thm   FirstContact  singlePass_two_departures (private)                propext, Classical.choice, Quot.sound
14  thm   FirstContact  singlePass_two_departures._proof_1_1 (private)     propext, Classical.choice, Quot.sound
15  thm   FirstContact  singlePass_two_departures._proof_1_2 (private)     propext, Classical.choice, Quot.sound
16  thm   FirstContact  singlePass_two_departures._proof_1_3 (private)     propext, Classical.choice, Quot.sound
17  thm   FirstContact  singlePass_two_departures._proof_1_4 (private)     propext, Classical.choice, Quot.sound
18  thm   FirstContact  singlePass_two_departures._proof_1_5 (private)     propext, Classical.choice, Quot.sound
19  thm   FirstContact  singlePass_two_departures._proof_1_6 (private)     propext, Classical.choice, Quot.sound
20  thm   FirstContact  singlePass_two_departures._proof_1_7 (private)     propext, Classical.choice, Quot.sound
21  thm   FirstContact  singlePass_two_departures._proof_1_8 (private)     propext, Classical.choice, Quot.sound
22  thm   FirstContact  singlePass_two_departures._proof_1_9 (private)     propext, Classical.choice, Quot.sound
23  thm   FirstContact  topRight_footprint_witness (private)               propext, Classical.choice, Quot.sound
```

The scan rejects, anywhere in the module, comments included, the whole words `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe` and `implemented_by` and the strings `#eval`, `#reduce`, `#compile`, `run_cmd`,
`run_elab`, `run_meta`, `builtin_initialize` and `set_option`, and, outside comments and string literals, the
declaration words of its list, `@[` and any public theorem but the target; it is a lexical test, not a parser. The
subagent's 30 control invocations (C1–C22) each behaved as required (its results file). The session read every hunk
against the model (item E1); its own sample, written before it saw the driver, gave 52 of 53 cases as wanted, the
exception a second public theorem of the target's short name in a nested namespace, which the scan passes and W9
refuses as an audit record (item E2). Its run of the final checker on the run of record gave the same four result
lines (item E3).

### 6.4 The exporter and nanoda check

The orchestrating session ran it, 16:21:13–16:24:02, on the module as handed back after Phase 1 (item D1): a
snapshot of 181 modules (the new one and 180 of its import closure, among them one closed module, compiled but
displayed by no tool call of the session), a fresh serial build, and from it the same 24 constants, all theorems,
all safe, all export roots (item D2). These are the final sources: at 17:01:48, after the runs of record, all 181
snapshot files were byte-identical to the working tree (item D5), and the module's digest is unchanged since (item
D1). The pinned lean4export's export (25,408,257 bytes, sha256
`f2210aede5c23f2075064e7068d6e5f76d09dbcad8ae2a9011630948c5536e1d`) holds exactly the closure of the 24 roots and
no axiom but the three; the pinned nanoda printed "Checked 3421 declarations with no errors" (exit 0), and the
reviewed comparator matched 3421 records (item D3). Its controls: valid fixture 0, ill-typed 101, forbidden axiom
1, one mutation 101 (item D4). Roots, the session's inventory, the driver's transcript and the subagent's Phase 1
inventory agree, 24 each; Lake's compiled module and the fresh build define the same constants with identical types
and values (item D5), though the two files differ as bytes (item V). The tools are the reviewed audit's, pinned
(item D6). The driver's inventory was not produced blind to the session's counts: the Phase 2 brief gave the
subagent 24 = 1 + 8 + 15 before the driver's first run.

### 6.5 The accepted verifier and the F2/F3 driver

After checking freshness (16:48:03; its log), the subagent ran
`EVIDENCE=docs/m2_top_right_cell_first_contact_evidence nice -n 19 sh scripts/verify_parity.sh` (run 1):
16:48:32–16:52:17, exit 0, last line `verify_parity: PASS`, 1,182 lines, none with `warning` or `error`. Its
fourteen outputs are byte-identical to those of `docs/m2_plateau_mask_arcs_slide_failure_evidence/`, in the working
tree and as blobs of d1a25f27 (14 of 14 each way, by the subagent and by the session, item F1); its output equals
that folder's `verify_parity_output.txt` byte for byte; outside its destination it rewrote six tracked
`scripts/*/TheoremStatements.lean` with unchanged bytes and wrote nothing under `.lake` (item F4). Run 2,
`EVIDENCE=<scratch destination> nice -n 19 sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`,
lasted 16:53:23–16:53:33: exit 0, last line `verify_plateau_slide_failure: PASS`, 308 lines; its five outputs are
identical to those of `docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/focused/`, in the working
tree and as blobs (5 of 5 each way, by the subagent and by the session, item F2). Both focused drivers refuse a
destination beneath a `docs/` directory whose name ends in `_evidence`, so they wrote into a scratch folder; copies
of the F2/F3 outputs lie in `focused_f2_f3/`, of the new theorem's checks, recorded separately, in `focused/`.

## 7. Preservation

The session took three baseline lists at 15:36:31–15:36:42 (item A3): 9,077 tracked files (816 of their paths end
in `.lean`, 1,321 lie under `docs/m6_*`), 8,374 tracked files in 111 evidence and archive directories under
`docs/`, and the author's 1,514 untracked files (content-list digest
`e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c`, the commission's). Its state checks at the start
and after each phase found every file of the three lists unchanged (items G, L2, R3, Y2); the subagent's
`shasum -a 256 -c` of the tracked list reported all 9,077 lines `OK` at 16:15:59–16:16:03, 16:41:30–16:41:34 and
16:54:45–16:54:49. As that list covers every tracked file, the frozen M6 files and every prior report are among the
files found unchanged. No path was added inside an inherited archive. New: the record, the module, the five driver
files, the evidence folder and this report. The comparison of the commit's tree with d1a25f27 by path, mode and blob
follows the commit; the session reports it to the author. The last recheck of the private baseline before the commit
is in `orchestrator_checks/untracked_list_digest.txt`.

## 8. Limits, failures and unverified claims

(a) No Lean obligation of the commission remains open: the contract is proved as fixed. The theorem does not cover
the uniqueness of the top-right cell (a paper remark; this milestone adds no declaration for it), evenness, the
increment or mask membership of the named cell (not exported; section 5), the location of its support arc (paper
status), or anything about x.

(b) The driver audits only the constants defined under `TurmiteLean/Highways/PlateauTopRightCell`: it audits no
inherited declaration. The session's nanoda check checks the whole dependency closure, 3,421 declarations: the 24
new ones, 1,075 of the repository's inherited modules (15 + 6 + 1,054) and 2,322 of Lean's core library (item D3).
The driver's traversal, signature capture and checker share one Lean environment. W9 tests the shapes of names; that
the `_proof_1_k` theorems are Lean's own follows from the lexical scan, which is no parser (item E2 shows one limit).
W11 pins the statement against a file the same Lean produced. Nothing beyond the kernel's acceptance is established.

(c) The nanoda check is the session's own, independent of Lean's kernel in implementation, not of the session.

(d) The subagent's breaches and failures, from its logs. Phase 1: one breach, two commands appending log text that
named scratch files in short form (16:13:02, 16:14:30), and three failed commands (16:07:34; 16:12:43;
16:14:08–16:14:13, rerun; its failures log). Phase 2: one breach, a message with two tool calls (between 16:32:09
and 16:35:30); no failure. Phase 3: no breach; two Read calls of an exit file not yet written. Phase 4, up to its
hand-back: one breach of the Phase 2 kind (between 17:22:08 and 17:24:28); no failed command. Phase 5, up to its
hand-back: two breaches of that kind (two Read calls, between 17:50:15 and 17:51:05; two Edit calls, between
18:15:38 and 18:15:55), two undisplayed times written into its claims list (corrected) and one context compaction,
logged at once; no failed command. Phase 6, up to its hand-back: one breach of that kind (two Edit calls, between
19:05:11 and 19:07:11), no failed command, one possible breach found in Phase 5's name check of this text (it matched
names against tracked paths under `docs/`), logged at 18:58:04, and one sentence of its staging notes (no placed file
holds a name of the author's untracked files) written before its check, which then confirmed it. Phase 6b, up to the
writing of this version: no message with two tool calls and no failed command. The session's audits (items H, L1,
R1, Y1) count the same messages with two tool calls up to Phase 6, and two error-flagged results in Phase 1 against
the subagent's three failed commands, the third lying in a command whose last part succeeded, which the harness did
not flag. The session's own list is `process/my_failures.txt` (items 1 to 10 up to the Phase 4 brief; later items
follow below a dated line).

(e) The proofs of inherited theorems were not re-read by the subagent or by the session. The session's fresh build
compiled, and so kernel-checked, the 180 inherited modules of its snapshot (item D1; the subagent's builds reused
their stored compiled files); nanoda then checked their 1,075 declarations of the closure again and the closure's
2,322 constants of Lean's core library, which that build did not compile (item D3). No executable behaviour was
tested.

(f) No stage evaluation: the subagent's scan of the module (16:15:21) found none of the forbidden tokens and listed
its 2 `decide` and 15 `omega`, none at a numeral index of a lap, a return time or a count; the driver's scan passed;
none of the subagent's 14 scratch Lean files holds `#eval` or `#reduce` (17:16:41), though two use `run_cmd` to
traverse the environment, as the driver does. By its figures (item K) the session ran no `#eval`, no `#reduce` and
no stage evaluation; three scratch copies of its checker sample hold such a line, read only by the Python scan,
which refused each.

## 9. Evidence map

- The record `docs/m2_top_right_cell_first_contact_instruction_verbatim.md`; the module
  `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean`; the driver `scripts/plateau_top_right_cell/`.
- The evidence folder `docs/m2_top_right_cell_first_contact_evidence/`: its `README.md`, the manifest in words,
  and `MANIFEST.sha256` (sha256, size and path of every milestone file except itself), both the session's; the
  fourteen outputs of run 1 and
  `verify_parity_output.txt`; `parity_run/`; `focused/` and `focused_run/`, the new theorem's checks;
  `focused_f2_f3/` and `focused_f2_f3_run/`; `subagent/`; the session's `orchestrator_checks/`, `nanoda/` and
  `process/`, with the subagent's staging records (left-out list, notes, map, manifest) in
  `process/subagent_staging/`.
- Re-running, from the repository root, each into a NEW destination:
  `EVIDENCE=docs/<new name>_evidence sh scripts/verify_parity.sh`;
  `EVIDENCE=<new destination> sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`;
  `EVIDENCE=<new destination> sh scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh`, the last two
  outside every `docs/` directory whose name ends in `_evidence`.
