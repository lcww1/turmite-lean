# Reusing TurmiteLean

Copyright © 2026 Liam Welsh. The following grants cover only the rights Liam Welsh holds in his original contributions to this repository. Each component has its own terms.

| Material | Licence |
|---|---|
| Source code, Lean proof scripts, tests, generators, stylesheets and software documentation | [MIT](LICENSE) |
| Original research prose, diagrams, plots, illustrations and original datasets, including any compilation and database rights held by Liam Welsh | [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt) |

For a mixed web page, the implementation and styling use MIT. The research text, graphics and data use CC BY 4.0. Keep the copyright and permission notice with copies or substantial portions of the software. When reusing CC BY material, give appropriate credit, link the licence, retain the supplied notices and indicate changes. The linked legal texts govern.

A suggested credit is “Liam Welsh, [TurmiteLean](https://github.com/lcww1/turmite-lean), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).” Include the revision and describe any changes. For reproducible research, identify the rule, starting phase and evidence source as well.

## Other sources

The [193](studies/rrrll-193/), [194](studies/rrrll-194/), [204](studies/rrrll-204/), [225](studies/rrrll-225/), [274](studies/rrrll-274/) and [449](studies/rrrll-449/) bounds for blank RRRLL use [Josh Miller’s *Homing Ants*](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd). Miller introduced the right-room argument, odd-corner invariant, crossing prices and local table method used here. All six studies adapt his Lean proofs and include his [MIT licence](studies/rrrll-193/LICENSE) and [notice](studies/rrrll-193/NOTICE). The maintainer information in the notice pertains to the upstream project.

The [one-cell LRLL study](studies/prepared-lrll/) includes Henrique Balieiro’s [Start05 certificate and common Lean proof](https://github.com/henriquebalieiro/langton-ant-10-squares/tree/cb53a50c7883b03c2c9322c4ca758ef62019e901/four-colours/lean) under his [MIT notice](studies/prepared-lrll/upstream/LICENSE). The common proof has two tactic edits for Lean 4.34.1. [Frames.lean](studies/prepared-lrll/Frames.lean) adapts his construction of the cycle invariant. [Symmetry.lean](studies/prepared-lrll/Symmetry.lean) reuses the generic physical reflection from the delayed study.

The [arbitrary-length study](studies/delayed/) adapts the window and distance arguments from [Josh Miller’s finite-start project](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660). The [unmodified model, lower-bound sources, MIT licence and notice](studies/delayed/upstream/) are included. The maintainer information in that notice applies only to the original project.

The [logarithmic growth study](studies/logarithmic/) adapts [Josh Miller’s RRRLL proof](https://github.com/josh150/rrrll-logarithmic-growth/tree/a113641a1e73fc54e25b547cce4722e2f3e37c6a). It retains his [MIT licence](studies/logarithmic/LICENSE) and [notice](studies/logarithmic/NOTICE). Welsh’s contributions are covered by the terms above.

Lean, its libraries and external tools remain subject to their own terms. The [sweeper check](studies/short-exclusions/sweeper/check.py) fetches T. S. McNamara’s pinned model separately. The [memory study](studies/sweeper/ATTRIBUTION.md) also fetches the model and join proofs separately and preserves the [upstream MIT notice](studies/sweeper/UPSTREAM-LICENSE-MIT). Welsh’s proof extensions are covered here. This grant does not extend to McNamara’s model or any other imported proof, quotation or source archive.

The grants do not restrict reuse of unprotected facts or mathematical ideas. Existing permissions, public-domain dedications and third-party notices remain in effect. For material from [turmite-autoresearch](https://github.com/lcww1/turmite-autoresearch/blob/9f933d66bcbdf405a81095a7c95a655773cf95b4/LICENSE.md), follow the upstream terms applicable to its content and revision. Where third-party rights are unclear, this notice supplies no additional permission.
