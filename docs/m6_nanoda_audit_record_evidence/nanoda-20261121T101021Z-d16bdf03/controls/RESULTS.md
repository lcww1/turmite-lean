# Pipeline controls

All fixtures use the pinned Lean compiler and the same checked exporter, nanoda binary, two workers, 32 MiB worker stack, literal extensions and three-axiom hard-error policy as the project.

| Fixture | Inspection | Final result |
|---|---|---|
| [Valid](valid.ndjson) | `AuditControl.valid : True := True.intro`. The export contains the theorem and the three-declaration `True` package. | Exit 0, “Checked 4 declarations with no errors”. [Output](../logs/valid-check-ready.stdout) |
| [Ill-typed body](illtyped.ndjson) | In the otherwise identical record graph, the theorem body index changes from 5 (`True.intro`) to 1 (`True`, whose type is `Prop`). Both indices exist and the declared type remains `True`. | Exit 101. Nanoda reached `check_declar` and failed its explicit definitional-equality assertion on the inferred body type. [Mutation](../scripts/illtyped.py) · [Diagnostic and backtrace](../logs/illtyped-check-trace.stderr) |
| [Forbidden axiom](forbidden.ndjson) | The exported theorem directly uses `AuditControl.forbidden : True`. The dedicated fixture was compiled and exported normally. | Exit 1, naming that axiom as unpermitted. [Source](Unpermitted.lean) · [Diagnostic](../logs/forbidden-check-final.stderr) |

Nanoda's theorem, definition and opaque branches infer the type of the supplied value in checking mode, then assert definitional equality with the declared type. A failed assertion is this implementation's type-mismatch diagnostic. The main program calls `check_all_declars`, joins its workers and only then prints the successful declaration count. The audit compares that count with the independently indexed records. [Checker dispatch](../tools/nanoda/src/tc.rs) · [Program entry point](../tools/nanoda/src/main.rs)

The first valid run completed type checking and reported a pretty-printer destination error. A second stopped before checking because the named output file did not yet exist. Creating the destination produced the clean final control above. The initial configs and diagnostics are retained. [First configuration](../configs/first-control/valid.json) · [First output](../logs/valid-check.stdout) · [Destination-open error](../logs/valid-check-final.stderr)

