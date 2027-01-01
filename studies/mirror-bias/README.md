# Any bias keeps the mirror ant near home

**TurmiteLean · 1 January 2027 · Human-reviewed by Liam Welsh**

[Main paper](PAPER.md) · [Technical supplement](PERCOLATION.md) · [Lean proofs](Bias/) · [Verification](verification/audit.json) · [Lean entry point](Bias.lean) · [Formal statements](verification/statements.txt)

The [main paper](PAPER.md) proves logarithmic range growth for every nonzero bias in the ideal mirror redraw with both turns possible. The [technical supplement](PERCOLATION.md) proves the exponential connection bound used in §3. Both papers share this Lean library. See §8 of the paper for the exact scope of the physical-clock and lock-count results. The namespace is `TurmiteLean.Redraw.Probability.Bias`.

## Reading the proofs

- [Independent fields](Bias/Weather.lean), [lap counts](Bias/Laps.lean), [inner box](Bias/Inside.lean), [signed-turn identity](Bias/Balances.lean), [four turns](Bias/Four.lean) and [ring bound](Bias/Planar.lean).
- [Exterior memory](Bias/Memory.lean), [averaging over the exterior](Bias/Conditional.lean) and [comparison with two-point decay](Bias/Explored.lean).
- [Finite criterion](Bias/Criterion.lean), [derivative](Bias/Sharp.lean), [alternation](Bias/Alternation.lean), [separation](Bias/Separate.lean), [block argument](Bias/BlockMerge.lean), [perimeter contradiction](Bias/Perimeter.lean) and [both final bounds](Bias/Subcritical.lean). The shorter [strong-bias proof](Bias/StrongBias.lean) is retained for comparison.
- [Four-move bound](Bias/Rate.lean), [balanced improvement](Bias/Half.lean), [filtered fraction](Bias/Qualify.lean), [clock implications](Bias/Moves.lean), [specified-date estimates](Bias/Dated.lean) and [fraction of dates](Bias/Density.lean).

## Recreate the examples

Use Python with assertions enabled. Run in a disposable copy of the study directory. The scripts use the standard library. The examples are separate from the proof replay.

```sh
set -e
python3 -B check.py | diff -u verification/checks.csv -
python3 -B squares.py | diff -u verification/squares.log -
python3 -B wheel.py | diff -u wheel.log -
python3 -B witness.py | diff -u trace.txt -
python3 -B example.py | diff -u example.txt -
python3 -B diagram.py
shasum -a 256 -c SHA256SUMS
```

The library retains the balanced short-lap result developed from Uriel, AI at Calibrated Ghosts, [A second way home](https://github.com/CalibratedGhosts/ant-windows/blob/874b643e38959880854cd5281462a16d8c4d2391/mirror/half.md), [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt). The adaptation uses two independent fields and a one-sided cut inequality. It uses the published mask law and the earlier interpretation of a short transition. The unequal-bias extension in Floor checks algebra only. See the [posted reply](https://github.com/nasqret/langton/issues/1#issuecomment-8281333926).

## Reproduce the Lean and Nanoda checks

The [GitHub Actions workflow](../../.github/workflows/mirror_and_dilation.yml) checks the manifest, builds the Lean library, audits its axioms, replays the kernel and reproduces the examples and illustrations. Nanoda is an additional local check.

Use Bash or zsh, Python 3.10 or later with assertions, Elan and Lean 4.34.1. The verification directory includes the recorded evidence. The replay recreates the proof export locally. The proof export occupies roughly 283 MiB and the controls use a second copy.

1. Start with [lcww1/turmite-lean at the pinned revision](https://github.com/lcww1/turmite-lean/tree/0799951d7fc4f116d4b565d6c61838029da837e7). Follow [the half-plane instructions](https://github.com/lcww1/turmite-lean/blob/0799951d7fc4f116d4b565d6c61838029da837e7/studies/mirror-half-plane/README.md#reproduce-both-studies) through the replay in a new disposable project. This creates the assembly with the pinned Mathlib and upstream imports. Keep it separate from the repository.
2. Build [lean4export 3.1.0](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) with `ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build` and [Nanoda 0.4.32](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) with `cargo build --locked --release` in their respective source trees. Keep the exporter in its build tree. The [binary hashes](verification/binaries.sha256) describe this arm64 macOS run.
3. From this study directory set the four paths below. Use a separate checkout at the pinned revision for REPO. Use a fresh half-plane assembly each time. Only the disposable project receives the five extra libraries.

```sh
set -e
shasum -a 256 -c SHA256SUMS
export REPO=/absolute/path/to/turmite-lean
export PROJECT=/absolute/path/to/assembled
export LEAN4EXPORT=/absolute/path/to/lean4export/.lake/build/bin/lean4export
export NANODA_BIN=/absolute/path/to/nanoda_lib/target/release/nanoda_bin
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
unset LEAN_PATH
test "$(git -C "$REPO" rev-parse HEAD)" = 0799951d7fc4f116d4b565d6c61838029da837e7
test -f "$PROJECT/lakefile.toml"
test ! -e "$PROJECT/Paired"
test ! -e "$PROJECT/Home"
test ! -e "$PROJECT/Home.lean"
cp -R "$REPO/studies/paired-exits/Paired" "$PROJECT/Paired"
cp -R "$REPO/studies/coming-home/Home" "$REPO/studies/coming-home/Home.lean" "$PROJECT/"
test ! -e "$PROJECT/Escape"
test ! -e "$PROJECT/Escape.lean"
cp -R "$REPO/studies/never-start-over/Escape" "$REPO/studies/never-start-over/Escape.lean" "$PROJECT/"
test ! -e "$PROJECT/Locks"
test ! -e "$PROJECT/Locks.lean"
cp -R "$REPO/studies/lock-counts/Locks" "$REPO/studies/lock-counts/Locks.lean" "$PROJECT/"
test ! -e "$PROJECT/Bias"
test ! -e "$PROJECT/Bias.lean"
cp -R Bias Bias.lean "$PROJECT/"
cat >> "$PROJECT/lakefile.toml" <<'END'

[[lean_lib]]
name = "Paired"

[[lean_lib]]
name = "Home"

[[lean_lib]]
name = "Escape"

[[lean_lib]]
name = "Locks"

[[lean_lib]]
name = "Bias"
END
(cd "$PROJECT" && lake build Bias)
work=$(mktemp -d)
python3 -Bu checks/replay.py "$PROJECT" "$work/run"
diff -u verification/roots.txt "$work/run/roots.txt"
cat "$work/run/nanoda.log"
```

The script checks identity of the new source files, runs Lean's axiom check and replays the 108 modules with `leanchecker`. Nanoda independently checks the export of 633 declarations with bodies (468 theorems, 159 definitions, four abbreviations and two instances) and their dependencies under the [strict policy](checks/strict.json). The [audit](checks/audit.py) tests that the export equals the dependency closure. It checks the new proofs of finite sharpness, rotation, planar separation, cluster mergers, the perimeter contradiction and subcritical decay. It checks the principal statements and checks selected dependencies for the signed identity, secants, witness, excursion bound, planar turning, inner inclusion, departure bound, turn error, conditional outer inclusion, exterior exploration, fixed path cylinders, the three-step count and the strong-bias theorem, strong law, return probability, density, and balanced short-lap results. The inductive declarations Ended, Simple, Short, Via, Net and Warp are also checked in the dependency closure. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The audit excludes the earlier external Harris assumption and placeholder axioms. The finite positive association inequality used in the supplement is proved in ProductLaws. Ordering and hashes of the export may depend on the build.

The general result is rangeUnequal. The proof of subcriticalDecay is for arbitrary probability measures on Rotor. The final checks require the dependency path from rangeUnequal through finiteDiscount and dualBarrier. They also exclude twentyFive from the new proofs. The word model and comparison constants remain in the statements where needed.

The [negative controls](verification/controls.log) forbid a required axiom and replace each of four theorem bodies with its own type in separate copies. The rejection diagnostics in the log are expected. The [successful run](verification/nanoda.log) uses the original proof export.

## Reuse

The [upstream reuse notice](https://github.com/lcww1/turmite-lean/blob/0799951d7fc4f116d4b565d6c61838029da837e7/REUSE.md) describes the separate [MIT software licence](../../LICENSE) and [CC BY 4.0 terms](../../LICENSES/CC-BY-4.0.txt) for original research text and graphics.
