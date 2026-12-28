# Velocity and highways for literal turn words

Liam Welsh (lcww1) · 28 December 2026 · Lean formalisation prepared with OpenAI Codex

**Every finite L/R word of positive length has a rational limiting velocity from every valid finite seed. The velocity is nonzero exactly when the ant enters a translating highway.** In the other case even the greatest distance reached by time T is o(T).

This is a formalisation of the square-lattice ant case of [Tim McNamara’s *Linear escape forces a highway*, §§1–2](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-record-speed/PROOF.md). The theorem and the multiscale record argument are McNamara’s. The proof here uses this repository’s [physical walker](../coverage/TurmiteLean/Highways/WordWalker.lean), [finite-seed and highway definitions](../short-powers/Memory/Common.lean) and [fixed-length read codes](../short-powers/Memory/Repeat.lean).

[Main theorems](Velocity.lean) · [Applications](Applications.lean) · [Proof guide](#proof-guide) · [Verification](#replay) · [Axiom reports](axioms.txt)

## What the theorem says

Let P(t) be the head position after t physical moves, with x east and y north. The initial site and heading are arbitrary. At every cell the initial colour must index the word, and all but finitely many cells must be zero. Turn according to the old colour, increment it modulo the word length, and move one unit. There is no assumption that both turns occur.

Write R(T) for the maximum of ‖P(t)−P(0)‖∞ over 0 ≤ t ≤ T, including the last landing. Lean proves that for some integer vector v and positive integer p,

$$
\lim_{T\to\infty}\frac{P(T)-P(0)}{T}=\frac{v}{p},
\qquad
\lim_{T\to\infty}\frac{R(T)}{T}=\frac{\lVert v\rVert_\infty}{p}.
$$

If v ≠ 0, the same p and v witness eventual translation, with repeated headings and old reads. The tape behind the head can change. The repository’s highway predicate only asks for eventual positional translation by a nonzero vector. The theorem supplies a period with all three properties. It makes no assertion that this period is minimal.

| Lean statement | Meaning |
|---|---|
| `sublinear_iff` | R(T) = o(T) exactly on non-highways. |
| `zero_iff` | Average displacement tends to zero exactly on non-highways. |
| `fast_iff` | If R(T)/T reaches a fixed positive threshold arbitrarily late, a highway follows. Conversely every highway does so. |
| `highway_iff_tail` | Positional translation is equivalent to the existence of an eventual repeating trace with positive drift in some signed coordinate. |
| `velocity`, `rational_velocity` | Both limits above exist. The second theorem also returns the two velocity coordinates as rationals. |

All names are in `TurmiteLean.Highways.Velocity`. The statement about the maximum rules out even isolated arbitrarily late excursions reaching a fixed fraction of elapsed time. It leaves open which sublinear growth rate applies. For example, it does not prove the conjectured logarithmic upper bound for LLRRL. No finite observation or highway classification is required as an input to the existence theorem.

### Checks against familiar walks

[Applications.lean](Applications.lean) checks both directions with existing certificates.

- **LLRLLR** followed by any finite suffix has velocity (−1/18, −1/18) and R(T)/T tends to 1/18. The kernel checks the [prefix certificate](../coverage/TurmiteLean/Highways/PrefixCertificate.lean) starting at move 55 with period 18 and shift (−1,−1). The certificate applies from blank.
- The blank **LRLLLRRLRLL** expanding square has velocity zero. The proof applies the new result to the [existing translation exclusion](../coverage/TurmiteLean/Highways/LRLLLRRLRLL.lean). The separate `square_suffix` result uses that study’s longer certified opening.
- `atlas_iff` uses the original blank orbit and `TranslatedTail` directly. For a word containing both turns, `memory_iff_zero` connects zero velocity to failure of the earlier [bounded read-memory condition](../short-powers/Memory/Criterion.lean).

## Proof guide

### A repeat needs the entire forward tape

Fix a signed coordinate x, one of east, west, north or south. Choose B strictly ahead of the starting site and all initial paint in this direction. Write a(i) for the first time x reaches B+i. A single step changes x by at most one.

[Replay.lean](Velocity/Replay.lean) compares two times separated by p. Suppose the headings match and the later board, aligned by the full displacement v, agrees on the entire earlier half-space. Suppose x(v) > 0 and every read in the intervening block lies in the half-space. Induction transports each write and the next pose. Once a period has passed, the head is a forward translate of an earlier position. It therefore stays in the region. This proves indefinite repetition, including the transverse coordinate.

### Encoding cheap records

Fix positive integers b and K. For the record at a(i+b) consider the half-space x ≥ B+i. At time a(i), **before** the first read there, the whole region is blank. Call the record cheap if a(i+b)−a(i) ≤ D = Kb. With alphabet size A the proof uses at most

$$
S=4 A^D
$$

codes. A code is the heading at a(i) and the next D old reads, including any excursions outside the half-space. [Records.lean](Velocity/Records.lean) uses an infinite run, so short histories can use actual subsequent reads for padding. Equal codes force equal relative paths up to the earlier of the two first hits of relative height b. At that moment both have hit it, so their elapsed lengths agree. This saves a length field. The reconstruction then uses only the common prefix ending at that hit. This counting device need not be available online at the record time.

### Paying for a failed replay

Suppose the walk reaches B+N at time T or earlier and has no repeating tail with positive x drift. Consider indices i with 0 ≤ i < N−b. Sliding windows of b consecutive record passages count each step at most b times. Thus at most ⌊T/K⌋ windows are expensive.

Take M = 4S. A cheap index is isolated for this count if no later cheap index of the same code occurs within M indices. Each such i reserves the M pairs (i+u, code(i)) for 0 ≤ u < M. These pairs are distinct, so there are at most (N−b+M)/4 isolated indices when N ≥ b. This argument in [Counting.lean](Velocity/Counting.lean) replaces the fixed blocks of the original proof.

For every remaining i choose a later match j ≤ i+M. Replay would succeed unless the walk falls below B+i before a(j+b). Charge i to the **first** such downward step after a(i+b). The landing has coordinate B+i−1, which determines i. Its depth below the running maximum of x is strictly greater than b and at most b+M. The upper bound follows because the later record has yet to be reached. [Depth.lean](Velocity/Depth.lean) proves both the injection and the budget for all downward steps.

### Disjoint intervals and the limit

Let D(b) count downward steps through time T that land more than b below the running maximum. The single-scale inequality is

$$
3N + 4D(b+M) \le 4b+M+4\lfloor T/K\rfloor+4D(b).
$$

For a positive integer k, take K = 2k and set b₀ = 1, bᵢ₊₁ = bᵢ + 16 A^(K bᵢ). The depth intervals telescope. At a horizon with x(T) ≥ B+N, twice the total number of downward steps is at most T−N. [Scales.lean](Velocity/Scales.lean) gives the effective implication

$$
N\ge 4b_k \quad\Longrightarrow\quad (k+1)N\le 2T
$$

in the absence of a positive translating tail in this direction. The horizon T here runs from the initial state. The threshold grows very quickly.

Applying this estimate to all four signs at every earlier time gives R(T) ≤ Cₖ + ⌊T/k⌋ on a non-highway for each positive k. On a highway the two components of p(P(T)−P(0))−Tv have bounded error, including within periods and in the initial segment. [Radius.lean](Velocity/Radius.lean) transfers the bound to the running maximum. [Limits.lean](Velocity/Limits.lean) takes the real limits and [Velocity.lean](Velocity.lean) combines the alternatives.

The formalisation covers the literal two-dimensional walker. McNamara’s broader machine model, higher dimensions, iterated-logarithm rate, strip argument and enumeration of fast highways are outside this study.

## Replay

Use a fresh checkout of the [registered revision](../verification/studies.csv). From the repository root run

```sh
python3 -B studies/velocity/check.py
```

The checker needs Python 3.10+, Git, elan and access to the pinned dependencies. It stages unchanged local walker and certificate sources in a temporary directory, uses Lean 4.37.0 and [pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a), builds the study, compares [58 axiom reports](axioms.txt) and runs `leanchecker` on the local modules. The replay log must name exactly the modules built locally. A trusted, already built dependency cache can be supplied with `--packages /path/to/.lake/packages`. The checker verifies the dependency revisions and tracked working files in this mode.

The [study hashes](SHA256SUMS) cover the Lean files, checker, build configuration and expected reports. The registered repository commit pins the sibling studies. Only Lean’s standard `propext`, `Classical.choice` and `Quot.sound` are permitted in the reports. The imported toolchain and Mathlib build are trusted. The default repository build checks a separate library.
