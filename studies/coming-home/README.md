# Coming home and starting over

**TurmiteLean · 31 December 2026 · Human review by Liam Welsh**

[Illustrated paper](PAPER.md) · [Lean sources](Home/) · [Lean entry point](Home.lean) · [Audit](verification/audit.json) · [Printed statements](verification/statements.txt)

This extension of [TurmiteLean at ca35804](https://github.com/lcww1/turmite-lean/tree/ca35804baf634cb2c51fd2b65d731629e98ed3ed) assumes the ideal mirror redraw with a finite wheel containing both turns before duplication. A free start is uniform with an even slot. The clock counts completed laps. The [mirror-study workflow](../../.github/workflows/mirror_and_dilation.yml) builds the proofs, audits the axioms, replays the Lean kernel and checks the examples. The independent Nanoda check runs separately.

## Reading the results

Names are relative to `TurmiteLean.Redraw.Probability`. The law in `Home.Process` uses a stream of independent menus of possible transitions. The main results need no recurrence assumption.

- `Home.fresh_draw` identifies overwriting fresh fields with conditioning on compatible locks. `Home.board_update` and `Home.lap_transition` check the reduced dynamics for completed laps. Section 2 gives the finite-history argument for the physical sampler.
- `Home.balance`, `Home.invariant` and `Home.two_laps` establish detailed balance and a family of reachable states with equal positive weight. `Home.occupation` and `Home.infinite_wait` give the occupation identity and divergent survival sum.
- `Home.resets_even` rules out all odd reset times almost surely. `Home.first_reset_lower` gives the lower bound for the first reset at time two. `Home.infinite_integral`, `Home.geometric` and `Home.zero_density` concern the extended waiting time and reset counts under the chain law.
- `Paired.uniform_physical_pair` concerns the exits of completed pairs from any uniform opening. The reset law in this paper requires a free opening. Section 6 records which other claims use written proofs.

## Reproduce the Lean and Nanoda checks

Use Bash or zsh, Python 3.9 or later with assertions, Elan and Lean 4.34.1. This directory includes the recorded evidence and scripts to recreate it. Mathlib, build products and the large proof export are omitted. The proof export occupies roughly 162 MB and the controls use a second copy.

1. Start with [lcww1/turmite-lean at the pinned revision](https://github.com/lcww1/turmite-lean/tree/ca35804baf634cb2c51fd2b65d731629e98ed3ed). Follow [the half-plane instructions](https://github.com/lcww1/turmite-lean/blob/ca35804baf634cb2c51fd2b65d731629e98ed3ed/studies/mirror-half-plane/README.md#reproduce-both-studies) through the replay in a new disposable project. This creates the assembly with the pinned Mathlib and upstream imports. Keep it separate from the repository.
2. Build [lean4export 3.1.0](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) with `ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build` and [Nanoda 0.4.32](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) with `cargo build --locked --release` in their respective source trees. Keep the exporter in its build tree. The [binary hashes](verification/binaries.sha256) describe this arm64 macOS run.
3. From this study directory set the four paths below. The pinned checkout supplies the upstream libraries. For a Lean-only replay, omit the two external binary paths, append `--lean-only` to the replay command and omit the final Nanoda log command. Use a fresh half-plane assembly each time. Only the disposable project receives the two extra libraries.

```sh
set -e
shasum -a 256 -c SHA256SUMS
export REPO=/absolute/path/to/turmite-lean
export PROJECT=/absolute/path/to/assembled
export LEAN4EXPORT=/absolute/path/to/lean4export/.lake/build/bin/lean4export
export NANODA_BIN=/absolute/path/to/nanoda_lib/target/release/nanoda_bin
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
unset LEAN_PATH
test "$(git -C "$REPO" rev-parse HEAD)" = ca35804baf634cb2c51fd2b65d731629e98ed3ed
test -f "$PROJECT/lakefile.toml"
test ! -e "$PROJECT/Paired"
test ! -e "$PROJECT/Home"
test ! -e "$PROJECT/Home.lean"
cp -R "$REPO/studies/paired-exits/Paired" "$PROJECT/Paired"
cp -R Home Home.lean "$PROJECT/"
cat >> "$PROJECT/lakefile.toml" <<'END'

[[lean_lib]]
name = "Paired"

[[lean_lib]]
name = "Home"
END
(cd "$PROJECT" && lake build Home)
work=$(mktemp -d)
python3 -Bu checks/replay.py "$PROJECT" "$work/run"
diff -u verification/roots.txt "$work/run/roots.txt"
cat "$work/run/nanoda.log"
```

The script checks source identity, audits Lean axioms and runs `leanchecker` over the 13 modules. It exports 133 declarations with bodies, including three proof-valued instances. The inductive walk and generated declarations enter through dependencies. Nanoda checks the full exported closure with the [strict policy](checks/strict.json). The [audit](checks/audit.py) checks the closure, exclusions and principal statements. In particular both waiting-time divergence and zero density use the half-plane result, balance, the translated squares and occupation. No Harris assumption or placeholder axiom occurs. Export ordering and hashes may depend on the build.

The [negative controls](verification/controls.log) forbid a required axiom and replace each of two theorem bodies with its own type in separate copies. The rejection diagnostics in the log are expected. The [successful run](verification/nanoda.log) uses the original proof export.

## Reproduce the finite examples

From this study directory run the following with Python 3.9 or later. These independent finite checks supplement the proofs.

```sh
set -e
work=$(mktemp -d)
python3 -B checks/check.py > "$work/routes.log"
python3 -B checks/locked.py > "$work/locked.log"
python3 -B checks/linked.py > "$work/linked.log"
for f in routes locked linked; do diff -u "verification/$f.log" "$work/$f.log"; done
(cd "$work" && python3 -B "$OLDPWD/checks/diagram.py")
diff -u square.svg "$work/square.svg"
```

The route check compares symbolic weights in both directions on 672 paths and tests the four-lock family for 129 offsets on three wheels. The locked example has lengths 4 and 20. A separate seeded run checks paired exits over 10,000 laps. The linked-network experiment tests 302 wirings on seven small rectangles. These experiments cannot resolve eventual reset.

## Reuse

The [upstream reuse notice](https://github.com/lcww1/turmite-lean/blob/ca35804baf634cb2c51fd2b65d731629e98ed3ed/REUSE.md) describes the separate [MIT software licence](../../LICENSE) and [CC BY 4.0 terms](../../LICENSES/CC-BY-4.0.txt) for original research text and graphics.
