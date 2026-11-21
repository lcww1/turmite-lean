# Principal statement and proof-dependency checks

All eight selected roots belong to `TurmiteLean.Parity`. Each is an exported theorem with a value record. The table counts each root and its complete checking closure, including the core inductive packages and kernel extensions required by the export. The closures overlap. [Fully qualified roots](pilot-roots.txt) · [Reviewed Lean signatures](pilot-reviewed-signatures.txt) · [Nanoda renderings](pilot-pretty.txt) · [Per-root counts](pilot-summary.json) · [Export lines, type and proof indices, and dependencies](pilot-records.ndjson)

| Root | Declarations | Statement or proof dependency verified |
|---|---:|---|
| `W_returnTime` | 2,937 | For a block-aligned start, the actual state at its indexed return time is the initial state using the iterated field, visited set and counters at that index. |
| `exists_blankResidualOccurrence_thirteen` | 2,333 | There exists a lattice half-edge with `BlankResidualOccurrence 13`. |
| `stage13_zero_forcing_counterexample` | 2,705 | The specific `stage13Change` satisfies C13, Z13, HC13 and Cor13 and differs from the zero function. |
| `returns_changed_even_cell` | 3,021 | For any block-aligned start and indices `i < j` with pointwise equal rotor fields, some cell changes and has parity zero at `i`. |
| `stage13Alternative_return_window` | 3,939 | Oddness, field equality and visited-set equality imply `s < 13`, `s ≤ 9`, `s % 4 = 1` and equality of the visited sets at 9 and 13. Its closure contains zero declarations from the O1/exclusion module. |
| `visitedIter_nine_ne_thirteen_blank` | 2,228 | O1 follows from the two reviewed visited-set theorems and the three literal-list membership proofs about (2, 2). |
| `stage13Alternative_not_return` | 3,949 | Both O1 and the window occur in the transitive proof closure. The exact principal statement appears below. |
| `handoff_actual` | 4,886 | Conditional public M6 composition via `assemble_actual`. It retains the block-aligned start, odd absolute index, reflection, authenticity, oracle, closure and budget hypotheses. The handed state realizes the original start at `i + 2`, with a presentation, correct adapted oracles and odd index. |

```lean
¬ ∃ s : Nat,
    s % 2 = 1 ∧
    lapIter s blank = stage13Alternative ∧
    visitedIter s blank emptyVisited =
      visitedIter 13 blank emptyVisited
```

The eight archived signatures match the fresh build. The pre-existing statement-conformance file was re-elaborated against those objects, including its fixed S1–S23 examples. The parsed export types and proof bodies also matched those objects structurally up to the export format's erasure of nonlogical metadata, binder presentation and let optimization hints. The export retains bound-variable positions, constants, literals, universes and applications. The proof values and recursor rules were separately checked by nanoda. [Fixed stage-13 statements](../snapshot/docs/m6_stage13_reachability_exclusion_evidence/brief_statements.txt) · [Conformance source](StatementConformance.lean) · [Conformance exit status](../logs/reviewed-conformance.json) · [Read-back result](../logs/pilot-match-normalized.stdout)

