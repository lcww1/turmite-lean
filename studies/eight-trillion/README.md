# From the first turn to an expanding square

[Illustrated study](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/eight-trillion/) · [Previous strip geometry](../../docs/ExpandingStrips.md) · [Evidence, experiments and forecasts](https://github.com/lcww1/turmite-field-atlas/tree/main/data/short-sweep/eight-trillion) · [Highway Atlas](https://lcww1.github.io/turmite-highway-atlas/sweep.html#squares)

Start at the origin facing north. The head reads the departure label, turns, increments the label modulo the word length and moves one cell. Time counts completed moves. Area counts distinct head positions including the final arrival. The first four results below begin with all labels zero.

| Question | Kernel-checked result | Statement and explanation |
|---|---|---|
| How long can a walk stay on just 52 sites? | For the two rotations with right turns at indices p and n−3+p (p = 1 or 2), lengths n and m > n first diverge on the move after 4n + 32p steps for n ≥ 8. For n ≥ p+12 a quadratic interval has exactly the same 52 visited sites throughout. | [First read](theory/FirstRead.lean) · [Plateau](theory/PlateauLaw.lean) · [Exact clocks](theory/) |
| How long until the east square? | For n = 6k+3, k ≥ 9 and p = 2, the first arrival at height 10 takes 48k³ + 120k² + 264k + 2,184 moves. Area there is 403 and the limiting area per move is 1/6. Shorter cases have separate clocks. | [Cubic.cubic_square](cubic/Conclusions.lean) · [Proof guide](cubic/) |
| What follows the 12-letter entrance? | `LRLLLLLLLLRL` reaches height 44 after 17,582,860 moves. Its last positive return is at 17,565,564. The area rate tends to 1/4 and fill to one. | [Blank12.from_blank](twelve/TkFinal.lean) · [Statement](twelve/TkResult.lean) · [Details](twelve/) |
| Can 1,276 sites at 100 million moves still lead to an expanding square? | `LRLLLLLLLLLLLLRL` reaches height 32 after 124,255,940 moves. The last of 10,412,132 positive returns is at 124,245,760. Area per move tends to 1/4 and fill to one. Both clockwise squares exclude every eventual translation. | [Blank16.from_blank](sixteen/Final.lean) · [Statement](sixteen/Result.lean) · [Details](sixteen/) |
| How many highways can one word support? | For each k ≥ 0 a **finite initial colouring** for `LLRLRRLR` gives least period 272 + 64k and displacement (−2,+2). The construction extends to any nonempty word whose infinite repetition begins `LLRLRRLRL`. | [Strip.eight_letter and Strip.full_family](highway/Family.lean) · [Construction and prior work](highway/) · [Interactive example](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/eight-trillion/#family) |

The [strip library](squares/) also treats finite seeds. Its original study predates the blank-start supplements in [cubic](cubic/), [twelve](twelve/) and [sixteen](sixteen/). Their statements above give the updated proof status. The separate six-letter `LRRRLR` computation checks the published rim. It leaves the long approach from blank outside Lean. The finite census and the 22 walks followed to eight trillion moves are empirical.

## Reproduce the proofs

Use Lean 4.34.1, Python 3.11 or later, Bash and a C++17 compiler. Start in this directory. Choose a writable scratch parent and allow time for the literal simulations. Each script creates a new subdirectory. The two small Lake projects and the standalone kernel commands are independent of the root library build.

~~~sh
scratch=$(mktemp -d)
(cd theory && lake build && lake env leanchecker FirstRead Plateau PlateauCert PlateauLaw)
(cd highway && lake build && lake env leanchecker Trajectory Band Family)
bash cubic/kernel.sh "$PWD/squares" "$scratch/cubic" full
bash twelve/check.sh "$PWD/squares" "$PWD/cubic" "$scratch/twelve"
bash sixteen/check.sh "$PWD/squares" "$PWD/cubic" "$scratch/sixteen"
~~~

The [validation logs](validation/) include the second 16-letter replay and additional checks with Lean 4.36.0. Each source directory carries its own SHA-256 manifest. For the portable numerical checks and the full experiment archive, see the [Field Atlas evidence guide](https://github.com/lcww1/turmite-field-atlas/tree/main/data/short-sweep/eight-trillion#portable-verification).
