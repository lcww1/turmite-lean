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
