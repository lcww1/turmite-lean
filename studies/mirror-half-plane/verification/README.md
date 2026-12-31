# Independent proof check with Nanoda

**31 December 2026 · Lean 4.34.1 · Nanoda 0.4.32 · lean4export 3.1.0**

[Result](nanoda.log) · [Selected theorem statements](statements.txt) · [Coverage](audit.json) · [Root index](roots.tsv) · [Negative controls](controls.log)

Nanoda accepted 31,340 declarations with no errors. This includes all dependencies of 431 requested declarations. The exported terms contain exactly three axioms, `propext`, `Classical.choice` and `Quot.sound`. The [policy](strict.json) treats any other axiom as a hard error. It enables the standard natural number and string extensions and uses two threads.

## Coverage

| Input | What the run covered |
|---|---|
| Project inventory | 422 entries from the probability, companion and optional comparison libraries. The Lean inventory labels 244 as theorems, five as projections and 173 as other declarations. The projections have theorem bodies in the export. |
| Extra example | Five definitions and four theorems in [North.lean](../../doubled-ant/verification/North.lean), a separate check of the RRLL catalogue example. |
| Combined selection | 253 theorem records and 178 definitions, all with bodies. The [list](roots.txt) fixes the selection and order. |
| Full dependency set | 22,194 theorem records, 6,776 definitions, 26 opaque declarations, 743 inductive types, 849 constructors, 745 recursors, four quotient declarations and three axioms. |

The separate Python [indexer](audit.py) reads the name and expression tables, follows references in types, values and recursion rules, and retains each inductive family as a group. It requires every named root to have a body, checks references, compares the exact reachable set with the declarations exported and cross-checks Nanoda’s count. Its dependency queries give the following results.

- Both `recurrence` and `unbounded_returns` use `edited_half_plane`. None of these three depends on the Harris or square-grid comparison results checked by the indexer. The comparison declarations are deliberately present in the combined export.
- None uses `no_stripes`, `contradiction_normal`, `slow_diverges`, `first_infinite` or `odd_infinite`. Definitions and elementary lemmas can still be shared across the source modules.
- The proof of `odd_infinite` uses neither of those return theorems nor `edited_half_plane`.
- The [statement file](statements.txt) is Nanoda’s own rendering of ten selected results and its axiom list. The Lean source gives the authoritative notation.

## Controls and repeatability

Two independent runs of the exporter on the same project sources produced identical 167,945,912-byte files. The SHA-256 was `cdb724078a1e2f5027160ceeca7dc6e8925863e397e96add6c1c0548c4b38281`. The [confirmation log](confirmation.log) records the second check. An initial diagnostic invocation without a pretty-print destination type-checked the same declarations but could not print its axioms. Supplying the destination fixed the reporting error. The strict configuration included here produced a clean result on both exports.

Three separate controls used temporary files. Removing `Classical.choice` from the allowlist caused a policy rejection. Replacing the body of `edited_half_plane` with its statement caused a type-checking failure. The same change to the companion’s `Recovery.support` also failed. The assertion failures in the controls log belong to these two intentionally ill-typed copies. No Lean source or accepted export was changed by the controls.

## Reproduce after the main Lean build

First [assemble and build the project](../README.md#reproduce-both-studies). Stay in the assembled study directory. Use the [lean4export revision](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) and [Nanoda revision](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) used for this run. The [binary hashes](binaries.sha256) describe the arm64 macOS builds used here. Other platforms may give different binary hashes. Keep the exporter in its build tree. The following commands assume both tools have been built in the indicated sibling checkouts. Adjust only the two tool paths and choose an unused output directory.

```sh
export LEAN4EXPORT="$PWD/../lean4export/.lake/build/bin/lean4export"
export NANODA_BIN="$PWD/../nanoda_lib/target/release/nanoda_bin"
lake env python3 -B verification/verify.py ../nanoda-replay
```

Run from the directory containing `lakefile.toml`, after the project replay. The [driver](verify.py) validates the source manifest, compiles the example, exports the roots and runs Nanoda, the coverage audit and all [three controls](controls.py). It checks the reference counts, selected dependency summaries and axioms and reports whether the export hash also matches. Allow space for an export and one temporary copy. The repository omits compiled files and the large exports.

Nanoda checks Lean terms independently of Lean’s kernel. The choice of mathematical model, the correspondence between prose and statements, and the completeness of the exporter remain separate questions. The check includes the imported declarations reached by these terms, without claiming coverage of unused Mathlib declarations or the companion’s paper-only arguments.
