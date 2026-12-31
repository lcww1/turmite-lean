# Why every mirror lap closes

[Read the illustrated paper](PAPER.md) · [Probability proof guide](PROBABILITY.md) · [Lean sources](MirrorProbability/) · [Nanoda verification](verification/) · [Reuse and attribution](../../REUSE.md)

In the ideal mirror redraw with both turns present, every lap ends almost surely. For a balanced word and a free start, every odd-numbered lap has infinite mean duration. This study extends [What the mirror redraw remembers](../mirror-redraw/PAPER.md). It gives a direct proof of recurrence without a percolation assumption. The [companion study](../doubled-ant/) concerns the ordinary deterministic ant.

## Main theorems

| Result | Proof |
|---|---|
| Equality of path laws and recovery of the parameters | [Uniform](MirrorProbability/Uniform.lean) and [PathLaw](MirrorProbability/PathLaw.lean) |
| Justification of independent layers for adaptive reads | [Adaptive](MirrorProbability/Adaptive.lean), [Addresses](MirrorProbability/Addresses.lean) and [Fields](MirrorProbability/Fields.lean) |
| Finite changes, last crossings and transport | [Layers](MirrorProbability/Layers.lean), [Crossings](MirrorProbability/Crossings.lean) and [Transport](MirrorProbability/Transport.lean) |
| Exclusion of odd gaps, then of every escape | [Caps](MirrorProbability/Caps.lean) and [Escape](MirrorProbability/Escape.lean) |
| Almost-sure recurrence and arbitrarily late home times | [Return](MirrorProbability/Return.lean) and [Recurrence](MirrorProbability/Recurrence.lean) |
| Infinite mean on odd laps for a free start at balance | [Mean](MirrorProbability/Mean.lean), [Reset](MirrorProbability/Reset.lean) and [Odd](MirrorProbability/Odd.lean) |

The main library [MirrorProbability](MirrorProbability.lean) imports no [grid comparison](GridComparison.lean). The latter preserves an earlier conditional proof. We do not claim to have formalised Harris’s theorem. The [standalone check](checks/Standalone.lean) restates the conclusions, checks the permitted axioms and requires the comparison to be absent. The [full check](checks/Entries.lean) requires the same comparison declarations to be present when explicitly imported.

## Reproduce both studies

Use Python 3.9 or newer with assertions enabled, Git, Elan, Lean 4.34.1 and Lake. The studies share a separate [Lake project](checks/lakefile.toml) with a [pinned Mathlib dependency](checks/lake-manifest.json). The main TurmiteLean library has no new dependency. First use requires network access and space for the Lean toolchain, dependencies and cache.

From the repository root, choose a new directory outside the checkout. The following commands use a temporary directory and leave it available for further inspection.

```sh
work=$(mktemp -d)
python3 -B studies/mirror-half-plane/prepare.py "$work/study"
cd "$work/study"
lake exe cache get Mathlib.Probability.ProductMeasure Mathlib.Probability.Independence.InfinitePi \
  Mathlib.MeasureTheory.Measure.MeasuredSets Mathlib.Probability.BorelCantelli \
  Mathlib.Data.Rat.Lemmas Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination \
  Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
python3 -B -u replay.py
lake env lean verification/North.lean > north.log
diff -u verification/north.log north.log
```

The [assembly script](prepare.py) checks [89 pinned inputs](checks/INPUTS.sha256) and uses 49 existing modules from this repository, including the earlier [even dilation](../even-dilation/), [mirror redraw](../mirror-redraw/) and [corner counting](../corner-counts/) projects. The [replay](checks/replay.py) builds both libraries and the comparison, compares the [declaration list](evidence/entries.txt) and [axiom report](evidence/axioms.txt), replays 25 modules against their imports and checks the direct walks. Use `python3 -B -u replay.py --proofs-only` to omit the numerical experiments. The additional RRLL example is checked separately.

The [GitHub workflow](../../.github/workflows/mirror_and_dilation.yml) runs these checks. The [release replay](evidence/replay.log), [standalone results](evidence/standalone.log) and [isolated 20-module replay](evidence/isolated-kernel.log) record the local checks. The separate [Nanoda audit](verification/) covers all 422 selected project declarations and nine additional declarations with their dependencies. It is reproducible after the main build.

## Review and approval

Liam Welsh reviewed this paper and approved it for publication on 31 December 2026. Claude Code and Google Gemini independently reviewed the half-plane argument and selected Lean sources. The [paper](PAPER.md#7-verification-and-credit) credits the *slow-ants* inspiration and the contributions to the proof.
