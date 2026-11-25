
## Review corrections, appended on 2026-11-25 by the M2 plateau-reduction milestone

The first 47,242 bytes of this file, everything above this section, are the report as committed in `d63245ca9a05aa0c9576e9ae7a532f96d553237b`, unchanged byte for byte (sha256 `2332055623cb97806fa2887d6a681be21262f26c063651b5bc8df50be0266bf7`). This section is appended after them, on the branch `lean/m2-plateau-reduction-2026-11-25`; the commit `d63245ca` is not amended, and the report above is not rewritten.

These corrections come from the independent Codex review of the growth-clock integration, as the author reported it in the commission of 2026-11-25, which is recorded verbatim in `docs/m2_plateau_reduction_instruction_verbatim.md`. Neither Claude party of this milestone (the orchestrating session, Claude Fable 5.2, and its subagent, Claude Opus 5.5) took part in that review or has seen its material, and nothing is said of the review here beyond the commission's own words. In the commission's words: “They qualify paper statements; they do not repair a defect in the integrated Lean proofs.” [CM:65] The paper statements concerned are in Summary items 3 and 4 and in sections 3.2, 3.5 and 4.

Tags: [R:n] is line n of the report above, and [R:n–k] runs from line n to line k, each line break with the indentation after it read as one space; [CM:n] is line n of `docs/m2_plateau_reduction_instruction_verbatim.md`. A text in curly quotation marks immediately before a tag is verbatim from there.

### (a) Logical implication

The unqualified “Neither implies the other” [R:250], concerning determination and polynomial growth, is withdrawn. The report makes the claim in two places:

- Summary item 4: “Determination asks whether the permitted data are injective along such a run, growth whether the run is polynomially short; neither implies the other (section 4).” [R:38–39]
- Section 4, the bridge between the two problems: “Neither implies the other.” [R:250], followed by its reasons, “Injectivity bounds a run only by the number of possible data on m cells — exponential, no better than 3.2 — so it gives no polynomial growth; a polynomial run length gives no injectivity; and the M2 already bounds a collision pair's duration exponentially, on its corner-excluded carrier (row 7).” [R:250]

Its mathematical claim is replaced by the commission's sentence: “No implication in either direction is established by the reviewed results.” [CM:47] The exponential counting argument of section 4 bounds a run, under injectivity, only by the number of possible data on m cells, which is exponential in m; it does not yield a polynomial bound. That is a limit of this argument: it does not establish that the two questions are logically independent, and it does not exclude a different argument. In the same way, the clause “a polynomial run length gives no injectivity” [R:250] is to be read only as: no reviewed result derives injectivity from a polynomial run length, which does not show that no such derivation exists. The last clause of that sentence, the M2's exponential bound on a collision pair's duration (row 7), is unaffected. Section 3.5 refers to the withdrawn claim where the plateau reduction “fixes what determination on R does and does not contribute (§4)” [R:226]; read with this correction, section 4 places the two questions on the same runs, and it does not establish an implication between them in either direction.

### (b) Boundary conditions and exponents

*(b1) Positive ranks in the exponential bounds.* The strict inequality Z(n) < (8/3)·n·4^n requires n ≥ 1; Z(0) = 0, the empty sum of gaps, is stated separately (at n = 0 the strict inequality would read 0 < 0). The report states the inequality without that condition in three places:

- Section 3.2, paper step 3: “Hence, for m ≥ 1, zeroGap m < 2m·4^m (an empty gap is 0); Z(n) < (8/3)·n·4^n by the recursion” [R:179];
- Section 3.5, part (b) of the plateau reduction: “(b) zeroGap m < 2m·4^m, Z(n) < (8/3)·n·4^n, H4(n+1) ≤ 4n·4^n and t < 4·A(t)·4^A(t).” [R:226];
- The list of paper inferences not checked (sections 3 and 4): “zeroGap m < 2m·4^m and Z(n) < (8/3)·n·4^n” [R:258].

Corrected, in all three: Z(n) < (8/3)·n·4^n for n ≥ 1, and Z(0) = 0. The last two also state zeroGap m < 2m·4^m without its positive-rank condition; it is a bound for m ≥ 1, as line 179 says (at m = 0 its right-hand side is 0). The bounds H4(n+1) ≤ 4n·4^n and t < 4·A(t)·4^A(t) in those lines carry no such condition and, on paper, need none: at n = 0 the first reads H4(1) ≤ 0, which holds because H4(1) = 0 (the head occupies the origin at time 0), and A(t) ≥ 1 for every t.

*(b2) Positive rank and positive return in the plateau correspondence.* In two statements of the correspondence the conditions are not explicit:

- Section 3.5, part (a) of the plateau reduction: “(a) The returns with one stored visited set of m cells are exactly those numbered tour(H4 m)+1 through tour(H4(m+1)), the returns of the m-th zero gap, and every pair 0 < i < j with V_i = V_j lies in one such run.” [R:226]
- Section 4, the bridge: “By 3.5 (a), the returns with one stored visited set form one run, the returns of one zero gap.” [R:250]

Corrected (on paper): for every rank m ≥ 1 and every positive return i > 0, A(T_i) = m holds exactly when tour(H4 m)+1 ≤ i ≤ tour(H4(m+1)), that is, when i is a return of the m-th zero gap, and exactly when V_i is the footprint at H4 m, the m cells occupied at times 0, …, H4 m; every pair 0 < i < j with V_i = V_j lies in one such run. Both conditions concern the start of the walk ([V4] in section 2B): the inclusive footprint holds the origin from time 0, so it has m cells at H4 m only for m ≥ 1; and A(T_0) = 1 while the stored visited set of return 0 does not yet contain the origin, so at i = 0 the area condition holds for m = 1 while the other two fail: return 0 lies in no run, and its stored visited set, which lacks the origin, is not the footprint at any time.

*(b3) p ≥ 1 when the linear term of the crossing clock is absorbed.* Passing from a bound on Z to a bound of time by area absorbs the linear term of the crossing clock, the 2n in t < 2·Z(n) + 2n with n = A(t) (`sharp_zero_area`, section 2C), into a polynomial of degree p, and that requires p ≥ 1. The condition is missing in two places:

- Section 3.2: “Paper inference (mine): "Z(n) ≤ B·n^p for all n" is therefore equivalent to "t ≤ C·A(t)^p for all t ≥ 1" — not a weaker sufficient condition.” [R:170]
- The table of section 3.5, in the row whose cells read “(G) with p” [R:219] and “t ≤ C·A(t)^p for t ≥ 1” [R:219].

Corrected: for p ≥ 1, Z(n) ≤ B·n^p for all n is equivalent to t ≤ C·A(t)^p for all t ≥ 1, and that row leads from (G) with p ≥ 1. Part (c) of the plateau reduction, “(c) (EV) ⇔ polynomial Z ⇔ a power-law lower bound on A, with the exponents above.” [R:226], takes its exponents from that table and carries the same condition.

*(b4) An existential equivalence over the exponents.* The report's equivalence between (EV) and a power-law lower bound on the footprint is an equivalence of existential statements over the polynomial exponents: a bound of the form C·m^q on the durations of the plateaus (the equal-visited runs) holds for some C and some q ≥ 1 if and only if a bound t ≤ K·A(t)^p for all t holds for some K and some p ≥ 1. It does not preserve the exponent of the plateau-duration bound: a bound O(m^q) on each plateau yields O(n^(q+1)) cumulative work by summation, and the argument then gives a time–area bound with exponent q+1. In the other direction the table of section 3.5 keeps the exponent, from “t ≤ C·A(t)^p” [R:220] to “(G) with p” [R:220] and from “(G) with p” [R:216] to “(EV) with p” [R:216]. Section 3.5 allows for a change of exponents in “It is equivalent, up to exponents, to the four other forms” [R:211], and its table row from “(EV) with q” [R:215] to “(G): Z(n) ≤ C·n^(q+1)” [R:215] states the loss of one. Two statements omit the distinction:

- Summary item 3: “(EV): there are `C` and `q` such that any two returns of the blank LLRR history with the same stored visited set of `m` cells are at most `C·m^q` steps apart — a polynomial strengthening of the M2 library's exponential `equal_visited_returns_duration_lt`, equivalent on paper to a power-law lower bound on the footprint.” [R:27–30]
- Section 3.5, the native form: “There are C and q such that any two returns of the blank LLRR history with the same stored visited set of m cells are at most C·m^q physical steps apart — a polynomial strengthening of the M2's exponential `equal_visited_returns_duration_lt`, equivalent by the plateau reduction to a power-law lower bound on the four-colour footprint.” [R:230]

In both, the equivalence is the existential one just stated, the exponent passing from q to q+1; so is the equivalence of part (c) of the plateau reduction, quoted under (b3).

### (c) Collision scope

The Summary's “every `BlankReturnDataEq` pair” [R:37] is qualified as “every distinct odd collision pair” [CM:63]. The sentence is in Summary item 4: “A bridge of objects, on paper: every `BlankReturnDataEq` pair lies inside one zero gap of the growth clock.” [R:36–37]

Corrected (on paper): every distinct odd collision pair, that is, every pair of odd returns i ≠ j with `BlankReturnDataEq i j`, lies inside one zero gap of the growth clock. The statement is conditional: it asserts neither that such a pair exists nor that none exists. It matches the determination target quoted in section 4, which concerns odd returns i and j with `BlankReturnDataEq i j`, and the body's argument, which concludes for “every collision pair of the M2 target” [R:250]. The general equal-visited-set result may be stronger, but it must carry its exact index hypotheses: two returns i < j with V_i = V_j, from which 0 < i follows by `equal_visited_returns_index_pos`, quoted in section 4.

This section is appended by the M2 plateau-reduction milestone, commissioned to formalise the plateau reduction in Lean; that milestone's report, `docs/m2_plateau_reduction_report.md`, says what was proved. The section was drafted by the milestone's subagent (Claude Opus 5.5), edited by its orchestrating session (Claude Fable 5.2), and checked by each against the commission and the report above.
