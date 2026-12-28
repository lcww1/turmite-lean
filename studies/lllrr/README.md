# LLLRR has logarithmic growth and arbitrarily wide first returns

[Lean bridge](MillerMirror.lean) · [Axiom reports](axioms.txt) · [Rebuild](check.py) · [Highway Atlas](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRR)

From **any finite seed** of `LLLRR`, with any position and heading, the maximum coordinate distance reached by time T grows as **Θ(log T)**. No tail of the head path translates by a fixed nonzero displacement after a fixed positive period. This settles the `LLLRR` case of [OP-01](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-01).

It also answers [OP-08](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-08) for this rule. Choose any start-time cutoff, minimum duration, radius and finite list of forbidden base sites. There is a later trip based outside that list which exceeds **both** thresholds, returns to its base for the first time since departure and reads a nonzero colour there. Only the base must avoid the list. Separately, at least one fixed site is visited arbitrarily late. The proof does not identify that site or require the head to return in the same direction.

## Credit and scope

* **Josh Miller, Wander** directed and maintains the [finite-start RRRLL development](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660). It extends the [blank-grid proof](https://github.com/josh150/rrrll-logarithmic-growth) ([PALOMAR-2026-12-20-000166](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000166)). The finite-start README explicitly identifies the reflection and proposes combining the two projects for OP-08. Miller credits Codex for the blank proof and Claude for the finite-start development. See the [upstream credits](https://github.com/josh150/rrrll-finite-starts/blob/281f753996d91165139c4d9750fe4defdf0fe660/README.md#credit) and [provenance notice](https://github.com/josh150/rrrll-finite-starts/blob/281f753996d91165139c4d9750fe4defdf0fe660/NOTICE).
* **Tim McNamara** [flagged the result in the slow-grower census](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-11-survivor-slow-growers/README.md#L302-L344), explained the box-size comparison and highlighted the reflected rule and phase restriction.
* **Liam Welsh (lcww1), with Codex** supplied this checked connection to the existing [literal walker](../coverage/TurmiteLean/Highways/WordWalker.lean), [memory criterion](../short-powers/Memory/Criterion.lean), [return results](../return-excursions/) and [power projection](../short-powers/Power.lean). This is a formal integration and independent computational replay of Miller's argument. It makes no priority claim for the logarithmic bound, the reflection observation or the proposed application.

## What Lean checks

The starting tape may assign any of the five valid colours at finitely many sites. Every other site starts at phase zero. Reflect the physical grid east–west, preserving north. Miller uses east/south coordinates and the archived walker uses east/north. The combined numerical map is therefore **(x, y) ↦ (−x, −y)**. East and west exchange headings. North and south keep their names. Each site keeps its phase, including the phase read immediately before move zero.

All declarations below are in `TurmiteLean.Highways.MillerMirror`.

| Declaration | Statement or dependency |
|---|---|
| `round_trip`, `finite_start` | Encoding and decoding recover every valid local state. Finite paint gives Miller's finite support hypothesis. |
| `one_move`, `all_times` | All 20 phase/heading combinations, the advance 4 → 0, the updated tape and every other site agree. Induction gives whole-state equality at every physical time, even without finite support. |
| `radius_eq`, `logarithmic` | The maximum over times 0 through T of the larger absolute coordinate change from the initial site equals Miller's `farthest`. Apply `RRRLL.order`. This controls a running maximum. It gives no fitted coefficient or instantaneous distance law. |
| `recurring_site`, `no_highway` | Transfer `RRRLL.some_site_forever` and `RRRLL.no_highway`. A local positional translation maps to a translation with the mirrored vector. The latter must be zero. |
| `consequences`, `blank_returns` | Apply `deep_read`, `highway_iff_memory` and `branches_iff_wide` to the mixed word. This proves wide first returns, unbounded nonzero read ages and arbitrarily long matching turn prefixes from equal headings followed by a disagreement. |
| `blank_exclusion`, `blank_power`, `double_exclusion`, `triple_exclusion` | Every positive literal power from blank has the same path, hence the same growth order and exclusion. The last two statements check the exact 10- and 15-letter words. Colours on a power project modulo five. |

The four other L-first representatives **LLRRL, LLRRR, LRRLL and LRRRL** change the background phase up to reflection. Changing it everywhere falls outside the finite-seed hypothesis. No conclusion about their upper bounds follows here.

## Reproduce

From a full checkout with Git, Python 3 and elan, allow space for Lean 4.37.0, Mathlib and the build. The main library's toolchain stays unchanged.

```sh
python3 -B studies/lllrr/check.py
```

The checker clones Miller's exact revision, verifies its SHA-256 list, fetches the pinned dependency cache and runs his `replay.sh`. It builds our earlier source modules unchanged in a temporary Lake project using Miller's toolchain. It then compiles the bridge against both sets of modules, compares every printed axiom report with the committed file and calls `leanchecker` again. To repeat just the integration with a clean, previously replayed checkout, append `--built /path/to/rrrll-finite-starts`. That mode trusts the earlier upstream replay and rebuilds the Growth target as needed.

**28 December 2026 check.** Started from a fresh upstream checkout, verified 55 hashes and built the proof with Lean 4.37.0 and Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The upstream replay covers 30 proof modules, ten theorem reports and four 300-move Lean/Python comparisons. The local replay covers 41 modules and the bridge with 14 axiom reports. The reports use only `propext`, `Classical.choice` and `Quot.sound`. The separate upstream statement template `Challenge.lean` contains intentional placeholders. The bridge imports only `Growth` and our `Results`. These checks do not amount to independent human review or a second proof of the RRRLL bound.
