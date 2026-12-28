# Short literal powers and finite exclusions

[Power transfer](Power.lean) · [Period test](Suffix.lean) · [Kernel checker](Scan.lean) · [Bounds](Results.lean) · [Counterexamples](Mirrors.lean) · [Axiom report](axioms.txt)

For **every** proposed translating tail of any of the nine words below or any positive literal power, the onset A and positive period P must satisfy **A + P > 65,536**. This is a Lean theorem from the blank start. A [later proof](../lllrr/) rules out translation altogether for LLLRR and its positive literal powers from blank. The other eight roots retain the finite bound.

| Primitive word | Double through length eight | A north-facing return with unequal mirrored turns |
|---|---|---:|
| LRL | LRLLRL | 16 |
| LRR | LRRLRR | 56 |
| LRLL | LRLLLRLL | 16 |
| LRRR | LRRRLRRR | 48 |
| LLLRR | | 304 |
| LLRRL | | 336 |
| LLRRR | | 52 |
| LRRLL | | 312 |
| LRRRL | | 200 |

### Exact powers

Start at the origin facing north. At time t, exactly t moves have finished. Each departure turns on the old colour, advances that colour and moves one cell. The starting phase is fixed. `Short.projected` proves step by step that a k-fold literal repetition has the same position and heading at every time and that every colour projects modulo the root length. Hence `same_translation` preserves the exact A, P and displacement v, including any minimality statement about them. No equivalence under cyclic rotation is assumed.

A long nonzero read on a root remains a long nonzero read on every power. The converse for an individual read can fail. At departure 16, `LRL` reads 0 and `LRLLRL` reads 3. The [memory criterion](Memory/Criterion.lean) implies equivalence of the existence of an eventual uniform bound on nonzero read ages for the mixed words. It gives no equality of the numerical thresholds. See `four_pairs` and `different_read`.

### A period test using only the last edges

A position tail p(t + P) = p(t) + v for t ≥ A forces equality of all corresponding directed moves leaving at t ≥ A. The first move is horizontal and axes alternate, so P is even. One sign bit per move then suffices, with south and west encoded by 1. Suppose the final K moves at time T differ from the block ending at T − P for every even P in [2,Q]. Then `onset` gives

    A + P + K > T    whenever 0 < P ≤ Q.

The proof also applies to a zero displacement. The computational premise `Unique` must be established for the walk under discussion. For the table above, `Scan.sound` verifies the transitions and every proposed bit for 65,664 moves. The guarded panel covers coordinates −64 through 63 in each direction. A step that could leave the panel is rejected. The tape outside it is blank. `pool` starts with all 65,536 candidate indices and intersects exact bit sets for 128 consecutive comparisons. Lean checks that the result is empty. Larger periods satisfy the stated lower bound automatically.

The much longer [Field Atlas runs](https://github.com/lcww1/turmite-field-atlas/tree/main/data/short-sweep/short-powers) apply this criterion with an external scan. They are separate from the kernel computation.

### Reflection at a return

For each word the last column gives a verified time at which the head is at the origin facing north, yet some site and its reflection (x, −1−y) prescribe different next turns. These witnesses refute preservation of that symmetry at every such return. They leave weaker recurrence conditions open. The listed times are witnesses. Minimality is outside the theorem.

### Reproduce

From this directory with Python 3 and elan installed, run

```sh
python3 -B check.py --jobs 2
```

Use `--jobs 1` for less memory or `--keep /path/to/new-directory` to inspect the generated states and per-word proofs. The driver uses the [coverage project](../coverage/), the six unchanged [memory modules](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/memory/TurmiteLean/Highways/Memory) included here and Lean 4.34.1. The packed numeral reader comes from the [westward strip study](../short-exclusions/west/). The Python generator proposes panel states. Each 1,024-move chunk and final 128-move remainder must check using `decide +kernel`. The proof uses no external replay premise, native decision oracle or independent kernel audit.
