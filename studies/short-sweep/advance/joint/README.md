# The LLRR overflow-square conjecture has two finite counterexamples

[Full measurements and clocks](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/advance/joint) · [Independent checks](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/advance/joint/REPLAY.md) · [Radial assignment explorer](https://lcww1.github.io/turmite-highway-atlas/data/sweep/advance/packing.html)

The [earlier conjecture](https://github.com/lcww1/turmite-lean/blob/23949e62679c38ddfd8125df6734f2d72def29d6/docs/llrr_outward_excursions.md) states that O² ≤ 40s₃₂ for blank LLRR discovery gaps. O counts outward clipping units. The light population s₃₂ counts distinct departure sites with at most 32 departures during the gap. The full population s counts every distinct departure site. Both discovery departures are excluded.

| Opening area | O² | 40s₃₂ | 64O | s |
|---:|---:|---:|---:|---:|
| 7,472,366 | 163,891,204 | 115,273,480 | 819,328 | 4,416,741 |
| 8,063,730 | 156,625,225 | 144,831,080 | 800,960 | 5,418,567 |

The two rows contradict the pointwise square estimate. Both satisfy the desired linear bound. Conditional implications, including eventual results with a sufficiently late threshold, are unaffected. The all-site square estimate and a direct radial argument merit separate tests.

[Terminal](Terminal.lean), [Combined](Combined.lean) and [Boundary](Boundary.lean) concern the last partial lap, restarting discovery history and the ring of light neighbours. [Ledger](Ledger.lean) separates the two joint failures from the direct older-gain failure. [Overflow](Overflow.lean) checks the parent budgets numerically. [Radii](Radii.lean) verifies when a quota is optimal for given cumulative data.

Run the following in this directory using Lean 4.34.1 with its matching leanchecker. Choose an unused build directory.

~~~sh
set -eu
mkdir build
export LEAN_PATH="$PWD/build"
for module in Terminal Boundary Combined Ledger Overflow Radii
do
  lean -R . -o "build/$module.olean" "$module.lean"
  leanchecker --verbose "$module"
done
~~~

The [full reproducible study](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/advance/joint) contains these identical six files, the generators and the physical evidence. Kernel replay covers 65,587 positive older-gain rows, the line sums at both counterexamples, their maximum quotas of 225 and 289 without retreat, and the transition from failure to success in all 13 cases requiring retreat for quota 64. The physical simulation, completeness of the extracted records and mapping to the counts are external computations.
