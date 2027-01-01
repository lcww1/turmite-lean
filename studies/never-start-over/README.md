# The mirror ant may never start over

**TurmiteLean · 1 January 2027 · Human-reviewed by Liam Welsh**

[Illustrated paper](PAPER.md) · [Lean sources](Escape/) · [Lean entry point](Escape.lean) · [Audit](verification/audit.json) · [Printed statements](verification/statements.txt)

The study extends [Coming home and starting over](https://github.com/lcww1/turmite-lean/blob/4715828d94bf0d599fe145981c0f268c4508115d/studies/coming-home/PAPER.md). It uses the same ideal mirror redraw, independent fresh draws, free opening and finite word with both turns. Theorems concern the lock-set chain. The physical interpretation uses the finite-history argument in that paper.

## Reading the proofs

The namespace is `TurmiteLean.Redraw.Probability.Escape`. In the article, digits range from 1 to B. Lean uses `Fin B` and puts the bottom of the square in row twice the successor of the digit.

- `Local`, `Peak`, `Road`, `Tree` build finite cylinder events for two arcs. Each endpoint has a one-lap edge of explicitly bounded conductance to a common third state.
- `Potential`, `Levels`, `EscapeBound` bound the energy and mass of hitting probabilities at each finite horizon and compare the averages across levels.
- `Renewal`, `Transience` give the count distribution, infinite horizon escape bound and the proof that the number of resets is finite with probability one. `far_locks` in `Escape.Radius` shows that the lock set eventually exceeds each finite list of allowed labelled cells.
- `Duration`, `Moment` express the first moment restricted to returning runs as a weighted sum. The convergence question remains open.

## Reproduce the Lean and Nanoda checks

Use Bash or zsh, Python 3.9 or later with assertions, Elan and Lean 4.34.1. This directory contains the recorded evidence and replay scripts. The [GitHub Actions workflow](../../.github/workflows/mirror_and_dilation.yml) builds the study, checks axioms, replays the Lean kernel and reproduces the examples. Nanoda runs separately. The proof export occupies roughly 161 MB and the controls use a second copy.

1. Start with [lcww1/turmite-lean at the pinned revision](https://github.com/lcww1/turmite-lean/tree/4715828d94bf0d599fe145981c0f268c4508115d). Follow [the half-plane instructions](https://github.com/lcww1/turmite-lean/blob/4715828d94bf0d599fe145981c0f268c4508115d/studies/mirror-half-plane/README.md#reproduce-both-studies) through the replay in a new disposable project. This creates the assembly with the pinned Mathlib and upstream imports. Keep it separate from the repository.
2. Build [lean4export 3.1.0](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) with `ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build` and [Nanoda 0.4.32](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) with `cargo build --locked --release` in their respective source trees. Keep the exporter in its build tree. The [binary hashes](verification/binaries.sha256) describe this arm64 macOS run.
3. From this study directory set the four paths below. The pinned checkout supplies the upstream libraries. For a Lean-only replay, omit the two external binary paths, append `--lean-only` to the replay command and omit the final Nanoda log command. Use a fresh half-plane assembly each time. Only the disposable project receives the three extra libraries.

```sh
set -e
shasum -a 256 -c SHA256SUMS
export REPO=/absolute/path/to/turmite-lean
export PROJECT=/absolute/path/to/assembled
export LEAN4EXPORT=/absolute/path/to/lean4export/.lake/build/bin/lean4export
export NANODA_BIN=/absolute/path/to/nanoda_lib/target/release/nanoda_bin
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
unset LEAN_PATH
test "$(git -C "$REPO" rev-parse HEAD)" = 4715828d94bf0d599fe145981c0f268c4508115d
test -f "$PROJECT/lakefile.toml"
test ! -e "$PROJECT/Paired"
test ! -e "$PROJECT/Home"
test ! -e "$PROJECT/Home.lean"
cp -R "$REPO/studies/paired-exits/Paired" "$PROJECT/Paired"
cp -R "$REPO/studies/coming-home/Home" "$REPO/studies/coming-home/Home.lean" "$PROJECT/"
test ! -e "$PROJECT/Escape"
test ! -e "$PROJECT/Escape.lean"
cp -R Escape Escape.lean "$PROJECT/"
cat >> "$PROJECT/lakefile.toml" <<'END'

[[lean_lib]]
name = "Paired"

[[lean_lib]]
name = "Home"

[[lean_lib]]
name = "Escape"
END
(cd "$PROJECT" && lake build Escape)
work=$(mktemp -d)
python3 -Bu checks/replay.py "$PROJECT" "$work/run"
diff -u verification/roots.txt "$work/run/roots.txt"
cat "$work/run/nanoda.log"
```

The script checks identity of the new source files, runs Lean's axiom check and replays the 12 modules with `leanchecker`. Nanoda independently checks the export of 116 declarations with bodies (87 theorems and 29 definitions or abbreviations) and their dependencies under the [strict policy](checks/strict.json). The [audit](checks/audit.py) tests that the export equals the dependency closure. It checks the principal statements and requires the main results on escape, finite resets and distant locks to depend on the two arcs, energy, reversibility and the half-plane theorem. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. No Harris assumption or placeholder axiom occurs. Ordering and hashes of the export may depend on the build.

The [negative controls](verification/controls.log) forbid a required axiom and replace each of two theorem bodies with its own type in separate copies. The rejection diagnostics in the log are expected. The [successful run](verification/nanoda.log) uses the original proof export.

## Reproduce the finite examples

Run in this study directory. The route checker imports [the preceding study's finite simulator](check.py), identical to the pinned version. The illustration uses the same compass sequences.

```sh
set -e
work=$(mktemp -d)
python3 -B peak.py > "$work/peak.log"
diff -u verification/peak.log "$work/peak.log"
(cd "$work" && python3 -B "$OLDPWD/diagram.py")
diff -u peak.svg "$work/peak.svg"
```

The tests enumerate a ternary tree to depth five, including forward and reversed histories on three doubled wheels. They include extra obstacles and longer prescriptions. The second small tree packs several digits in one band as a stress test only. These are finite consistency checks.

## Reuse

The [upstream reuse notice](https://github.com/lcww1/turmite-lean/blob/4715828d94bf0d599fe145981c0f268c4508115d/REUSE.md) describes the separate [MIT software licence](../../LICENSE) and [CC BY 4.0 terms](../../LICENSES/CC-BY-4.0.txt) for original research text and graphics.
