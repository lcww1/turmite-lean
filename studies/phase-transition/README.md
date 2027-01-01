# The phase transition at balance

**TurmiteLean · 1 January 2027 · Human-reviewed by Liam Welsh**

[Manuscript](PAPER.md) · [Lean entry](Phase.lean) · [Statements](verification/statements.txt) · [Audit](verification/audit.json) · [Hypotheses and examples](Hypotheses.md)

The [paper](PAPER.md) compares how far the mirror ant travels with how long it takes to come home as the odds approach balance. Section 9 sets out which results have been formalised. The main dynamic results in Lean are for the independent-field and finite-mask formulation of the wheel model. The geometric hypotheses are explicit. No new postulates or proof placeholders are used.

## Proof guide

- **Theorem 1** follows from [volume](Phase/Field.lean), [elapsed time](Phase/Biased.lean), [a single lap](Phase/Lap.lean), [divergence](Phase/Singularity.lean), [evaluation](Phase/Series.lean) and [analyticity](Phase/Analytic.lean). The first pair and resets enter through [Landing](Phase/Landing.lean) and [Restart](Phase/Restart.lean).
- **Theorem 2** uses [pockets](Phase/Pocket.lean), [path packing](Phase/Packing.lean), [disjoint occurrence](Phase/Disjoint.lean), [averaged queries](Phase/Cutoff.lean), [the finite annulus estimate](Phase/Congestion.lean) and [tail summation](Phase/Scales.lean). These are finite or conditional results. In particular `manyStarts` requires the crossing witnesses with bounded congestion, a shell cut, an expected count comparison, a blocker probability and the estimate on query probabilities.
- **Theorem 3** uses [branch counts](Phase/Branching.lean) and [change of measure](Phase/Transfer.lean). Its geometric length bound and application to reflected discovery tapes are proved in the manuscript.
- **Theorem 4** is reduced in [Gates](Phase/Gates.lean) to the explicit one-ratio fair bound `blockInput`. The growth and inversion steps are in [Annuli](Phase/Annuli.lean), [Uniform](Phase/Uniform.lean) and [Returns](Phase/Returns.lean).

## Recreate the small checks

Use Bash and Python with assertions enabled in a disposable copy of this folder. There are no third-party Python dependencies. The two drawings use the actual sampled passage lists. The script for the second diagram also checks that its midpoints are distinct and were all used on the first arc.

```sh
set -eo pipefail
for name in examples pocket shortcut shells; do
  python3 -B "$name.py" | diff -u "$name.txt" -
done
shasum -a 256 -c SHA256SUMS
```

The small shell experiment uses all 65,536 configurations of the even corner graph inside radius two and shells 0, 1 and 2. It checks that exploration gives the same answer as direct connectivity, computes the derivative twice and checks the variance bound. The pocket test exhausts 1,024 and 16,384 fillings at radii (1,4) and (2,5). Both checks concern finite illustrations.

## Reproduce the Lean and Nanoda checks

The [GitHub Actions workflow](../../.github/workflows/mirror_and_dilation.yml) replays the Lean proofs and reproduces the examples and diagrams. Nanoda is an additional local check.

Use Bash, Elan, Lean 4.34.1 and Python 3.9 or later with assertions. Allow space for the upstream Mathlib checkout, its build and two copies of an export of about 335 MiB. The compact audit evidence is included here. Recreate the large export locally.

1. Start with [lcww1/turmite-lean at the pinned revision](https://github.com/lcww1/turmite-lean/tree/101e798ab36e33bc883808d74f4f95203a3ffa91). Follow [the half-plane instructions](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/studies/mirror-half-plane/README.md#reproduce-both-studies) through the replay in a new disposable project. This creates the assembly with the pinned Mathlib and upstream imports. Keep it separate from the repository.
2. Build [lean4export 3.1.0](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) with `ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build` and [Nanoda 0.4.32](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) with `cargo build --locked --release` in their respective source trees. Keep the exporter in its build tree. The [binary hashes](verification/binaries.sha256) describe this arm64 macOS run.
3. From this study directory set the four paths below. Use a separate checkout at the pinned revision for REPO. Use a fresh half-plane assembly each time. Only the disposable project receives the six extra libraries.

```sh
set -e
shasum -a 256 -c SHA256SUMS
export REPO=/absolute/path/to/turmite-lean
export PROJECT=/absolute/path/to/assembled
export LEAN4EXPORT=/absolute/path/to/lean4export/.lake/build/bin/lean4export
export NANODA_BIN=/absolute/path/to/nanoda_lib/target/release/nanoda_bin
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
unset LEAN_PATH
test "$(git -C "$REPO" rev-parse HEAD)" = 101e798ab36e33bc883808d74f4f95203a3ffa91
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
cp -R "$REPO/studies/mirror-bias/Bias" "$REPO/studies/mirror-bias/Bias.lean" "$PROJECT/"
test ! -e "$PROJECT/Phase"
test ! -e "$PROJECT/Phase.lean"
cp -R Phase Phase.lean "$PROJECT/"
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

[[lean_lib]]
name = "Phase"
END
(cd "$PROJECT" && lake build Phase)
work=$(mktemp -d)
python3 -Bu checks/replay.py "$PROJECT" "$work/run"
diff -u verification/roots.txt "$work/run/roots.txt"
cat "$work/run/nanoda.log"
```

The replay compares project sources, checks axioms, replays all 33 modules with Lean's kernel checker and invokes Nanoda under the [strict policy](checks/strict.json). It checks the 223 named roots against the exact dependency closure, including the inductive `Trail` used in the path argument. It also checks selected dependency links and exclusions. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. Export order and binary fingerprints can depend on the build. The expected rejection messages in [controls.log](verification/controls.log) correspond to forbidding a necessary axiom and corrupting four independent copies of theorem bodies. The original export [passes](verification/nanoda.log).

To run only the Lean and kernel steps, omit the two external binary paths and append `--lean-only` to the Python replay command. In that case omit the Nanoda log command.

The [upstream reuse notice](https://github.com/lcww1/turmite-lean/blob/101e798ab36e33bc883808d74f4f95203a3ffa91/REUSE.md) distinguishes the software licence from the terms for research text and graphics.
