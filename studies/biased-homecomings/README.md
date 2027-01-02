# How often does a biased mirror ant come home?

**TurmiteLean · 2 January 2027 · Human-reviewed by Liam Welsh**

Read [the paper](PAPER.md), [the verification guide](Verification.md) and [the calculation notes](calculation/README.md). Download the [standalone reading copy](PAPER.html) for the paper, chart, calculation code and formal statements in one file.

## Reproduction

The root module is ReturnLaw.lean. Rate/ contains the seven required source modules copied unchanged from [the preceding study](https://github.com/lcww1/turmite-lean/tree/ddfaa55b857cfec7e321478e1d9b6ae3f4b00c2f/studies/homecomings/Rate). The checks are adapted from that study. No separate TurmiteLean checkout is needed. Use Lean 4.34.1 with the supplied Lake manifest, Python 3.10 or later and the tool versions below. Lake fetches the pinned dependencies. The [study workflow](../../.github/workflows/biased_homecomings.yml) checks the file hashes, builds the Lean development, compares the axiom report and reproduces the computations.

```sh
set -e
sha256sum -c SHA256SUMS
lake exe cache get $(grep -h '^import Mathlib' Rate/*.lean ReturnLaw/*.lean | cut -d' ' -f2 | sort -u)
lake build ReturnLaw
python3 -B checks/replay.py "$PWD" "$PWD/new-audit" --nanoda-only
```

Set LEAN4EXPORT to the executable inside its [lean4export 3.1.0 build](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), made with this Lean version. Set NANODA_BIN to nanoda_bin from [Nanoda 0.4.32](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929), built with cargo build --locked --release. Choose a fresh output directory. Nanoda follows a regular Lean build. A further leanchecker run is outside the evidence reported here. Use [the finite reproduction instructions](calculation/README.md) for §5. Rendering the reading copy requires Python markdown-it-py with tables enabled, as used in render.py.
