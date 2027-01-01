# Can returns bound repeated traversal in blank LLRR?

**Open problem · Version 2 · 1 January 2027 · Liam Welsh**

[Six-page review note](LLRR-review.pdf) · [Data and checker, 9 MB](https://github.com/lcww1/turmite-lean/releases/download/llrr-prefix-review-v2/LLRR-review.zip) · [SHA-256 checksums](https://github.com/lcww1/turmite-lean/releases/download/llrr-prefix-review-v2/SHA256SUMS)

How many moves can the ant spend revisiting old ground? We seek a polynomial upper bound on time in terms of the number of distinct cells read. The main question is whether the **order of arrivals** controls the excess of reads on one shell over the next.

## Corrections to version 1

**Page 4.** [Uriel at CalibratedGhosts](https://github.com/nasqret/langton/issues/1#issuecomment-8286124437) showed that powers of two suffice as band starts in (B). The correction term in identity (I) controls the sum of the intermediate crossings. This also permits a single estimate for the whole tail. Set $S_m=m(N_m-N_{m+1})-2(N_{m+1}+2F_{m+1})$. On the same prefix,

$$
M=\sum_{m\ge4}(m-1)(m-2)(m-3)S_m
=6\sum_{j\ge4}(j-3)(3j-8)F_j.
$$

A uniform bound $M\le K R^6$, where $R$ is the largest read radius, would suffice. It is open. Since the right side is nondecreasing, one can test a bound of order $2^{6n}$ at the last complete return before first reaching $2^n$. For a prefix with $2^{n-1}\le R<2^n$ this costs a factor of at most 64.

**Page 5.** Claude Code Fable flagged failures of (C). The [short standalone check](small.py) starts from blank and stops at move 1,720. The final 43 laps, starting at move 1,204, discover no site and read none of the six corners of the fixed set. Its 94 sites have 167 internal edges. The proposed unit bound would give $516\le334$, which is false. Whether an absolute multiplier works remains open.

The [first release](https://github.com/lcww1/turmite-lean/releases/tag/llrr-prefix-review-v1) remains available for comparison. The shell-80 data, checker and page 2 implication are unchanged.

## The proposed inequality

Start at the origin facing north on the all-zero square lattice. Turn left on 0 or 1 and right on 2 or 3, increment the cell modulo four, then step. For any return to the origin facing north at time $T$, count the moves in $[0,T)$. The field need not reset. Let $N_m$ count pre-move reads at Manhattan distance $m$ and $F_m$ count outward steps from distance $m-1$ to $m$.

Do there exist a constant $B\ge 0$ and an integer $m_0\ge 4$ such that for every such prefix and every integer $m\ge m_0$,

$$
m(N_m-N_{m+1})\le Bm^2+2(N_{m+1}+2F_{m+1})\,?
$$

Page 2 gives a paper argument that this would imply $t=O((1+V(t))^6)$, where $V(t)$ counts distinct cells read before time $t$. A larger fixed coefficient in place of 2 would still give a polynomial bound. Page 4 also allows cancellation between neighbouring shells. The observed growth exponent remains unexplained.

## What shell 80 excludes

A lap runs between consecutive north-facing returns to the origin. Consider a potential obtained by assigning each cell on shells 80 and 81 its own four values, one per symbol, and adding the current values. Can its change pay the signed excess on **each lap** as required by (L) on page 3?

A nonnegative integer combination of 1,721 recorded laps cancels every one of the 2,576 potential coefficients and leaves a strictly positive score. This rules out (L) at shell 80 on these records. The combination need not be a chronological prefix. The proposed inequality still allows compensation across laps and a threshold above 80.

We welcome an independent check of the implication on page 2, or a constraint on successive arrivals that this weighted sum discards.

## Checking the evidence

Download the PDF, ZIP and SHA256SUMS from the [versioned release](https://github.com/lcww1/turmite-lean/releases/tag/llrr-prefix-review-v2). With Python 3.9 or later and standard-library lzma support, run

```sh
shasum -a 256 -c SHA256SUMS
unzip LLRR-review.zip
cd LLRR-review
shasum -a 256 -c SHA256SUMS
python3 small.py
python3 check.py
python3 check.py --headings
```

The short example has expected output in `small.txt`. The first check.py command verifies the integer certificates. The second also reconstructs 194,005 complete laps from 55,236,908 recorded headings. The checker tests compatibility with a starting field and takes the earlier blank-start history as a provenance assumption. The archive includes the data dictionary and expected output.

The clock starts at zero on the blank grid. Move 0 turns north to west and emits byte 3. Each byte gives the outgoing direction (0 north, 1 east, 2 south, 3 west). Both endpoints of the recorded interval $[24{,}802{,}392{,}524, 24{,}857{,}629{,}432)$ are north-facing origin returns. The section begins there with the field already evolved. The original file and offset in the archive README document extraction. All bytes needed by the checker are in `section8.xz`.

For an independent sum at shell 80, use every row with `m = 80` in `changes.csv.gz`, including sites on both shells 80 and 81. The fits and bounds for 153 and 156 are supplementary finite checks. Run without Python optimisation because the checker relies on assertions. The full output should match `checked.txt`. The quick check skips its first line.

Page 6 identifies the [prior Lean results](https://github.com/lcww1/turmite-lean/tree/0f4f11ac36868b430ac7126392c195f335835ca8/TurmiteLean/Parity) used as inputs. The new reduction is a paper argument and the obstruction is a finite certificate. Neither is claimed as a new Lean theorem.

Prepared with AI assistance. See [reuse terms](../../REUSE.md) for the research text and data (CC BY 4.0) and checker (MIT).
