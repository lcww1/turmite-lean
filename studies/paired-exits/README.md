# Paired exits and infinite means in the mirror redraw

**TurmiteLean · 31 December 2026 · Human review by Liam Welsh**

[Illustrated paper](PAPER.md) · [Lean sources](Paired/) · [Replay](checks/replay.py) · [Independent check](verification/audit.json) · [Reuse and attribution](../../REUSE.md)

From a free start at balance, every lap of the ideal mirror redraw ends almost surely and each has infinite mean length. The two laps in each successive pair have the same exit. From a uniformly locked start, each fixed lap has bounded support.

## Main results

All names below are relative to `TurmiteLean.Redraw.Probability`. For the finite-word law the hypotheses are `Both v` and a valid uniform opening index. A free start means `tag v a = none`. Balance means equal letter counts in the undoubled word.

- [Paired.every_lap](Paired/Returns.lean) proves simultaneous almost-sure positive integer durations and paired exits, and infinite expectation for each fixed lap from a free balanced start. Lean index 0 is the first lap.
- [Paired.forced_physical](Paired/History.lean) has no probability qualifier. After an odd number of laps from a free start, the next lap closes within the total elapsed time on every physical rank tape. The proof uses the finite observed history.
- [Paired.first_two](Paired/Geometry.lean) gives containment, a common port, and both length bounds on reduced tapes. The new [corollaries](Paired/Corollaries.lean) state the first-pair and completed-pair assertions on physical rank tapes, link the recorded return times to `duration`, and check the odd exit columns and constants.
- [Ports.first_right_span](Paired/Span.lean) and [Paired.second_tail](Paired/Mean.lean) establish the rightward span divergence and the tail comparison in the first field.
- [Paired.locked_finite](Paired/Locked.lean) gives the separate bounded-support and finite-expectation result for each fixed lap from a uniformly locked start.

## Review and approval

Claude Code and Google Gemini independently reviewed the manuscript and seven Lean modules. Their comments led to the four-lap example and the additional corollaries. Liam Welsh reviewed Draft 1 and approved the paper for publication on 31 December 2026.

## Reproduce the checks

Use Bash or zsh, Python 3.9 or later with assertions, Elan and Lean 4.34.1. These eight modules extend the [published study at 9626323](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/mirror-half-plane/README.md#reproduce-both-studies) without modifying that project. The first build requires access to the pinned project and its dependencies. The proof exporter produces about 163 MB of text and the negative controls use a temporary copy.

1. From the repository root, follow the [half-plane assembly and build commands](../mirror-half-plane/README.md#reproduce-both-studies) through the published replay. A previously built assembly at `9626323` works too. It must include `MirrorProbability` and `Corner.HalfLap`.
2. Use [lean4export 3.1.0](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) and [Nanoda 0.4.32](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) at the linked revisions. Keep the exporter in its build tree. The [binary hashes](verification/binaries.sha256) are for this arm64 macOS run.
3. From `studies/paired-exits/` in the current checkout, set the three paths below. Use an unused output directory. The verification script creates it and refuses an existing one.

```sh
set -e
shasum -a 256 -c SHA256SUMS
export PROJECT=/absolute/path/to/assembled
export LEAN4EXPORT=/absolute/path/to/lean4export/.lake/build/bin/lean4export
export NANODA_BIN=/absolute/path/to/nanoda_lib/target/release/nanoda_bin
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
work=$(mktemp -d)
python3 -B checks/replay.py "$PROJECT" "$work/run"
python3 -B checks/examples.py > "$work/examples.json"
diff -u verification/examples.json "$work/examples.json"
diff -u verification/roots.txt "$work/run/roots.txt"
cat "$work/run/nanoda.log"
```

The local check imports the committed upstream modules, rebuilds the eight new files from source in an empty output directory and rejects warnings. It checks each named theorem, definition and abbreviation by `#print axioms`, verifies the list of modules replayed by `leanchecker`, exports proof terms and runs Nanoda with [a hard axiom allowlist](checks/strict.json). The [audit script](checks/audit.py) reads back the export, checks root coverage and the full dependency graph, and verifies the connection from `every_lap` to the named half-plane, span, comparison, paired-exit and restart results. The audit and control scripts are adapted from the [upstream verification](https://github.com/lcww1/turmite-lean/blob/96263233a519885777de5207fe6b62c7378f8ee4/studies/mirror-half-plane/verification/README.md).

The [GitHub workflow](../../.github/workflows/mirror_and_dilation.yml) runs the Lean build, axiom audit, kernel replay and example comparisons with `--lean-only`. The full command above also runs Nanoda, audits the export and tests the three negative controls.

## Verification boundary

The [root index](verification/roots.tsv) lists 57 theorem bodies and nine definitions or abbreviations. Structure and inductive declarations occur among their dependencies. The [independent result](verification/nanoda.log) covers 31,109 declarations in the union of the 66 dependency closures. The main theorem alone reaches 31,033. The exact closure has only `Classical.choice`, `Quot.sound` and `propext`. No `sorryAx` or conditional Harris comparison is in the closure. The [fourteen printed statements](verification/statements.txt) come from Nanoda. The [audit report](verification/audit.json) gives the export digest, sizes and separate counts.

The [negative controls](verification/controls.log) are separate from the accepted run. One forbids `Classical.choice`. Each of the other two replaces a theorem’s proof with its statement in a disposable export copy. The two expected type errors name `lift_lap` and `every_lap`. All three altered checks must fail. The diagnostic text and thread numbers can vary.

The model and its intended interpretation still require human judgement. The finite [example replay](checks/examples.py) checks the illustrated route and the later longer partner from physical colour updates. It contributes no assumptions or input to the Lean proofs. This paper makes no claim of a limiting frequency or a uniform bound over lap numbers.
