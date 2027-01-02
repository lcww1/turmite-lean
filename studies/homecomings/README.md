# How often does the mirror ant come home?

TurmiteLean · 2 January 2027 · Human-reviewed by Liam Welsh

Read the [paper](PAPER.md) and the [technical supplement](Supplement.md). Rate.lean imports the local formal development. Section 8 and Hypotheses.md set out the scope. The supplement gives exact Lean equivalences for the finite-word process. The exclusion of a finite-mean stationary law still uses the written argument. Liam Welsh read and approved both the revised paper and the supplement.

[Uriel’s note](sources/Uriel.md) · [Source history and message](sources/Provenance.md) · [Lean statements](verification/statements.txt) · [Nanoda audit](verification/audit.json)

The [GitHub Actions workflow](../../.github/workflows/mirror_and_dilation.yml) builds the study, replays the Lean proofs and reproduces both diagrams. The independent Nanoda check was run locally.

## Replay in a disposable project

Use Python 3.9 or later with assertions enabled, Lean 4.34.1 and the pinned version of Mathlib in the upstream assembly. Start with a clean [upstream checkout](https://github.com/lcww1/turmite-lean/tree/03c87bfc04f2ce49137bda990e68961c46fcaa43) for the earlier studies. Choose new paths outside that checkout for the project and verification directory. The assembly verifies the upstream half-plane manifest and adds Paired, Home, Escape, Locks, Bias, Phase and this study.

From this folder, with REPO, PROJECT and OUT set to absolute paths, run in Bash.

```sh
set -eo pipefail
shasum -a 256 -c SHA256SUMS
python3 -B figures.py | diff -u figures.txt -
shasum -a 256 -c SHA256SUMS
python3 -B prepare.py "$REPO" "$PROJECT"
(cd "$PROJECT" && lake build Rate)
python3 -B checks/replay.py "$PROJECT" "$OUT" --nanoda-only
```

Set LEAN4EXPORT and NANODA_BIN to the built binaries before the last command. Use [lean4export 3.1.0](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) in its build tree and [Nanoda 0.4.32](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929). The former is built with the project Lean version and the latter with cargo build --locked --release. The recorded binary hashes apply to the local arm64 macOS build. The replay exports the 148 roots and their dependency closure to a fresh directory. It needs extra space for a second copy when testing seven corrupt theorem bodies. A separate control excludes classical choice. A panic or error is expected for each negative test. A positive run must finish without errors.

The recorded mode after Lake compilation audits Lean axioms, exports the proofs, runs Nanoda, verifies the exact dependency graph and runs the controls. Omitting --nanoda-only additionally requests leanchecker. The extra leanchecker run was not completed here and is not part of the reported evidence. The --lean-only mode requests the Lean axiom check and leanchecker without Nanoda.

## Evidence

The verification directory holds the exact root list, Lean axiom report, Nanoda statement printout, strict configuration, build log, tool hashes, audit and rejection logs. The large export can be regenerated. The figures use the short-turn tape and the explicit two-parameter family in figures.py. No numerical experiment enters the proofs.

