# Brief — M2 growth-clock integration: Phase D, pass 1 (paper audit, your BLIND first pass)

This brief continues the earlier ones (`OPEN/brief_gci.md`, `IN2/brief_gci_a2.md`): their paths and rules stay in
force, with the changes below. It commissions the paper audit of the commission's sections 4 and 5 — as YOUR OWN
independent first pass. I have formed my own view separately and sealed it; you are not to look for it (read
nothing under `SP/review_gci`), and I will not tell you what it says until your pass is frozen. Where your reading
of the sources leads, follow it: disagreement with what you expect me to think is welcome.

## Rules for this phase
- PAPER ONLY. No `lean`, no `lake`, no compilation, no evaluation of any kind, no simulator, no M5 script run.
  Python (`python3 -I`) only to search text, count lines and check your own citations.
- READ-ONLY everywhere except `A` (your scratch). You modify nothing in `REPO`, stage nothing, commit nothing.
- One tool call per message. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No network.
  Never the protected trees. Never the six closed Replay modules; library files are named one by one.
- Scratch file names must not contain the word "report".
- Do not start the recommended theorem, any proof, any stage evaluation, any search. Do not design a new
  residual-elimination or stage-search programme. Do not introduce historical counters, an index, a starting
  field or a supplied past trajectory as an additional M6 oracle.

## Sources (all read-only)
- The commission: `OPEN/commission_gci.txt`, sections 4 and 5 (lines 126–188) — read them again first; they are
  the specification of this phase, and where this brief and the commission differ, the commission wins.
- The M5 packages, as fetched copies under `S/m5/research/<package>/…` (475 files; list with hashes
  `OE/provenance/fetched_files.sha256`). Cite them by their path relative to `/Volumes/TurmiteData/Research`.
  Reports to read in full: `LLRR-growth-strategies-20261121/REPORT.md` and `…/clock/REPORT.md`;
  `LLRR-credit-carry-20261121/REPORT.md` and `…/proof/REPORT.md`; `LLRR-dyadic-suffix-20261122/REPORT.md`;
  `LLRR-joint-dyadic-35/REPORT.md`, `LLRR-joint-dyadic-36/REPORT.md`, `LLRR-joint-dyadic-37/REPORT.md` and
  `…-37/proof/REPORT.md`; `LLRR-tour-tightness-20261121/REPORT.md`; the reports of the other packages as needed.
  Lean statement files (read the definitions and theorem statements; the proofs only where a statement's meaning
  depends on them): `LLRR-growth-strategies-20261121/clock/{Clock,EdgeClock}.lean`, `…/scales/{ZeroScale,ScaleGrowth}.lean`;
  `LLRR-credit-carry-20261121/proof/ApexCarry.lean`; `LLRR-log-charge-20261121/proof/MovingTiers.lean`;
  `LLRR-moving-tail-20261122/bounds/DyadicCuts.lean` and `…/proof/PivotDetours.lean`;
  `LLRR-tour-tightness-20261121/envelope/TailRoute.lean` (and `Prices.lean`, `CheapCuts.lean` as needed);
  `LLRR-fixed-band-20261121/proof/{BandEscape,BandGeometry}.lean`;
  `LLRR-dyadic-suffix-20261122/bounds/DyadicMoment.lean` and `…/proof/SuffixCriterion.lean`;
  `LLRR-joint-dyadic-34/proof/DurationBounds.lean`;
  `LLRR-joint-dyadic-35/proof/CommonCut.lean`, `…/bounds/{SparseShells,ExponentBands,Annular,Measured35}.lean`;
  `LLRR-joint-dyadic-36/bounds/{Cut36,Band4}.lean`;
  `LLRR-joint-dyadic-37/proof/{MomentCount,MomentBand4,Collision,RepeatView,FourAge}.lean`,
  `…-37/bounds/{Cut37,FiveAnnuli,FiveMoments}.lean`.
  Literal and compact proof modules and all data files were NOT fetched: say so wherever a classification rests
  on a report's word rather than on a statement you read.
- The integrated modules `REPO/TurmiteLean/Highways/*.lean` and the tables in `EV` (`theorem_correspondence.md`,
  `INTEGRATION_MANIFEST.md`, `highways_theorem_statements.txt`).
- The M2 side of determination on R. Statements: `docs/m6_stage13_reachability_exclusion_evidence/theorem_statements.txt`
  (lines 19652 `DeterminedByData`, 37177 `BlankReturnDataEq`, 37240 `OddBlankReturnDataInjective`, 37272
  `determinedByData_iff_oddBlankReturnDataInjective`, 15236 `collision_change_data`, 37148
  `returns_even_cell_raised`, 37158 `returns_changed_even_cell`, 37168 `not_later_return_of_changed_odd`, 38642
  `stage13Alternative_not_return`). Named modules you may open: `TurmiteLean/Parity/DeterminationEquivalence.lean`,
  `ReturnDataBridge.lean`, `ReturnDataInjectivity.lean`, `ReturnChronology.lean`, `CollisionRunConstraints.lean`,
  `StageRecord.lean`, `AdmissibleChange.lean`, `Walker.lean`, `Returns.lean`, `Stage13ReachabilityExclusion.lean`.
  Documents: `docs/m6_permitted_data_bridge_report.md`, `docs/m6_current_data_determination_report.md`,
  `docs/m6_return_separation_report.md`, `docs/m6_collision_constraints_report.md`,
  `docs/m6_stage13_reachability_audit_report.md`, `docs/m6_stage13_reachability_exclusion_report.md`,
  `docs/m6_nanoda_audit_record.md` — for what the M6/M7 interface stores or queries, cite these; do not rely on
  memory, and do not read the protected trees for it.

## What to write: `A/paper_audit_blind.md`
Concise and exact; target 1,800–2,800 words of prose plus tables. Every statement you attribute to a source carries
its own tag: file (as above) and line, and, for a formal statement, the statement or its decisive clause VERBATIM.
Sections:

**P1. Classification** (commission §4, first list). A table: each result or claim that the growth argument uses,
under exactly one of: unconditional theorem; conditional implication (name the premise); literal finite proof
(what closed instance it evaluates); arithmetic certificate with explicit measurement-agreement premises (name the
premises); empirical observation; open dynamical assertion. Mark which rows are integrated on the M2 in this
milestone, which exist only on the M5, and which you could classify only from a report.

**P2. Route A** — a uniform bound on cumulative zero-discovery work `Z`: what is proved, what is conditional, what
is measured; the exact form of the sufficient premise(s) (`sharp_quarter_area`, `transfer_quadratic`, the
credit-carry equivalence and its own stated next target); what is known unconditionally in this direction.

**P3. Route B** — the joint-dyadic route. Give the exact statements behind: (a) simultaneous validity of all
active tiers; (b) exponent-band failure counts; (c) the second-moment inequality `BQ ≤ nQ − S²`; (d) the cofinal
common-cut conclusion. Then trace the implication chain statement by statement from the open premises toward a
physical growth conclusion, and say exactly where the reviewed statements stop. Address each of the commission's
four cautions by name: arbitrarily late good cuts are not an all-time bound; separate cofinal sequences for
separate tiers are not a common sequence; a finite set of tested tiers is not uniform control of the growing
active set; interpolation across gaps needs its own justification. For each: does a fetched theorem supply it? If
the chain stops at cofinal cuts, say so. State how many tiers are active at return index N and how long the
longest tour tested by a tier is, from the definitions.

**P4. The missing link between tour-index tail bounds and discovery-rank work `Z`.** Identify it as a precise
quantified statement (or several), not as a phrase. Say what in the fetched or integrated theorems relates the
tour index to the area or to physical time, and what does not.

**P5. One recommended next theorem — or the narrowed gap.** If you recommend one: a precise statement or
quantified formulation; the definitions and existing results it uses (integrated or M5-only, named); its genuinely
new dynamical content; why it is weaker or more useful than the alternatives (name them); known obstructions and
what would refute the route. A restatement of the desired conclusion as a hypothesis does not count as progress:
if your candidate is equivalent to the conclusion by a short unconditional argument, say so plainly and say what
is then actually gained. If no justified next theorem emerges, say that, and state the narrowed gap exactly.
Also give, in one sentence, the weakest missing dynamical statement you can identify.

**P6. Determination on R** (commission §5; keep it separate from growth). The M2 target is the unchanged
equivalence between `DeterminedByData` and `OddBlankReturnDataInjective`. Compare the two access models
explicitly, as a table: what is stored or queried by M6/M7; what the M5 correction bounds observe (the four-age
`View` and the repeat currents); what requires visit order, crossing counts or other historical information;
which information is derived and which is assumed. State what the M5 collision theorem proves and what it does
not (no exact decoder for that `View`; a lower bound on sound interval width; nothing about `BlankReturnDataEq`
between those returns). Assess whether `returns_even_cell_raised` and `not_later_return_of_changed_odd` restrict
the uncertainty admitted by the M5 bounds: check their hypotheses against the M5 objects (for instance whether the
returns compared by the M5 have equal rotor fields — recall that for LLRR the rotor is the high bit of the
symbol). Conclude with a concrete bridge or a precise mismatch. Neither determination nor its failure may be
inferred from a collision in a smaller observation type.

**P7. What I could not check**, and every place where the audit rests on a report rather than on a statement.

## Citation check (mandatory before you hand back)
Write `A/scripts/cite_check.py`: it reads `A/paper_audit_blind.md`, and for every tagged quotation (use one fixed
tag format of your choice, e.g. `[M5:<relative path>:<line>]`, `[M2:<repository path>:<line>]`) verifies that the
quoted text stands in the tagged file at the tagged line (whitespace-normalised). Output → `A/cite_check_out.txt`;
it must report 0 failures. Untagged claims about sources are not allowed.

## Hand-back
First line `PHASE D PASS 1 COMPLETE: blind audit frozen` (or `… STOPPED: …`). Then: the SHA-256, line and word
count of `A/paper_audit_blind.md`; the citation check's figures; your P5 recommendation in three sentences; the
weakest missing dynamical statement in one; your P6 conclusion in two; the list of files you read in full and in
part; every failure, rerun, breach and harness display. After the hand-back the file is FROZEN: do not edit it.
