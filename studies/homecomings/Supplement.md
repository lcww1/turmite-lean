# A test for fast returns after any history

*Technical supplement to [How often does the mirror ant come home?](PAPER.md)*

**TurmiteLean · 2 January 2027 · Human-reviewed by Liam Welsh**

The ant has just come home, leaving some cells locked. How much does that history matter? Combining the phase paper’s lap-finiteness result with §§3–6 of the main paper, we can choose the constants in Theorem 2 **independently of the entire history up to this homecoming**. We give a second proof of Lemma 1 that establishes this stronger conclusion. The equivalent probability test below is uniform over starting histories and over a neighbourhood of balance.

### 1. What to test

Let *s* be any state reached from blank after finitely many completed laps, possibly none. Keep its locks. At each new lap fill the free tiles independently with right-turn probability *p*, as in §2 of the paper. Write *Tₖ(s)* and *Hₛ(t)* for elapsed moves and completed laps measured from this new start. Work throughout with 0 < *p* < 1. Every finite admissible history then has positive probability for every such *p*. Each subsequent lap finishes with probability one by [the phase paper, §§1–3](https://github.com/lcww1/turmite-lean/blob/03c87bfc04f2ce49137bda990e68961c46fcaa43/studies/phase-transition/PAPER.md). An arbitrary assignment of locks need not be reachable.

**Criterion.** The following three statements are equivalent. Each neighbourhood is centred at ½ and is common to all the indicated starts.

1. For every ε > 0, in some neighbourhood, the probability of *Hₛ(t)* ≥ ε*t* is at most ½ for all sufficiently large integer *t*, uniformly in *s* and *p*.
2. For every *A* > 0 there are a positive integer *n* and a neighbourhood such that for all *s* and *p* there,

   > Eₚ min(*Tₙ(s)*, *n*²) ≥ 4*An*.

3. For every ε > 0 there are δ, *c*, *C* > 0, depending only on ε, such that for every reachable *s*, every *p* with |*p* − ½| ≤ δ and every integer *t* ≥ 1,

   > Pₚ{*Hₛ(t)* ≥ ε*t*} ≤ *C* exp(−*ct*).

The ½ in the test is a probability threshold for a run of given duration. It has no connection to [Uriel’s fraction of completed laps](sources/Uriel.md). The factor four in the estimate simply pays for two inequalities.

**Proof.** The third statement implies the first by decay. For the first to imply the second, take an integer *L* > 8*A* and use ε = 1/*L*. Choose *n* ≥ *L* so large that the test applies at *t* = *Ln*. With probability at least ½, fewer than *n* laps finish by that time. On this event the capped clock is at least *Ln*, as required.

For the last implication put *A* = 1/ε and λ = 1/*n*². For *u* ≥ 0 we have exp(−*u*) ≤ 1 − min(*u*,1)/2, by exp(*u*) ≥ 1 + *u*. Hence

> Eₚ exp(−λ*Tₙ(s)*) ≤ 1 − 2*A*λ*n* ≤ exp(−2*A*λ*n*).

This holds conditionally after each block of *n* completed laps. The current locks are retained and the next field is independent of the past. Iterating and discarding a remainder shorter than one block gives

> Eₚ exp(−λ*Tₖ(s)*) ≤ exp(2*A*λ*n* − 2*A*λ*k*).

If *Hₛ(t)* ≥ ε*t*, then *Tₖ(s)* ≤ *t* for *k* = ⌈ε*t*⌉. On this event the exponential is at least exp(−λ*t*). The probability is therefore at most

> exp(2/(ε*n*)) exp(−*t*/*n*²).

This holds from the first move. It gives no numerical value for *n*. ∎

### 2. Why a suitable block exists

Suppose the second statement fails at a fixed *A*. Here 4*A* plays the role of the physical budget *B* in Lemma 1. For each *n* ≥ 1 choose a reachable start and a probability 0 < *pₙ* < 1 within 1/*n* of ½ violating the bound. Average the **laws** of the first *n* triples (initial state, arc, final state), giving each lap weight 1/*n*. We use the original redraw probabilities throughout. We never condition on a fast run.

For each positive integer *m* ≤ *n* the sum of the *n* durations clipped separately at *m* is at most the total duration. It is also bounded by *nm* ≤ *n*². Hence under this averaged law the expected duration clipped at *m* is at most 4*A*, and the probability of duration at least *m* is at most 4*A*/*m*.

Take a subsequential limit on cylinders as in §2 of the paper. The state bits and parity range over a compact product. Only finitely many arcs have any bounded length. The tail estimate prevents any loss of mass. For fixed *m*, the clipped duration equals *m* minus a finite sum of corrections for shorter arcs. Its expectation therefore passes to the limit. Increasing *m* gives mean physical duration at most 4*A*. The start and end probabilities of any cylinder differ by at most 1/*n* by telescoping. For each specified finite arc its conditional probability given the start is exactly the product in §2 of the paper at *pₙ*. It depends on finitely many bits and converges uniformly to the balanced product. Integrating against any starting cylinder and passing to the limit gives the required conditional law.

Finite support need not survive. The local label rules, the even port conditions and the flip for each fixed arc do survive. Stationarity and the incoming finite arc from the even sector supply the odd port conditions. Parity alternates. We have the stationary law ruled out in §§3–6 of the paper, a contradiction. Together with lap finiteness and that exclusion, the criterion proves the strengthened bound for the ideal redraw model, including irrational probabilities. The clock conclusions of §1 of the paper follow as before.

### 3. What Lean constructs

The new proofs use the independent sequence of fields and the finite lock masks of the phase paper. A word containing both letters specifies the distribution of each field. The state is accessible when it can be reached from blank by a finite chain of positive transition probabilities. The code uses the existing physical clock, twice the number of upper reads per lap. The theorem `advances` proves that this clock strictly advances with probability one. The definition `shortMoves` counts only the moves already taken in an unfinished short lap.

`thresholdCriterion` proves the equivalence of the first and third statements. `fromHalf` and `richTail` supply the middle steps. `actualClock` derives all three physical limits from the block estimates at the given word, including the contribution of a partially completed short lap. In particular, `fairClock` assumes the uniform bound `fastTail` and an exactly fair word. The formalisation proves the equivalences and implications. Establishing that the bound holds still needs the written exclusion argument.

There is a second exact criterion. For each bounded test of the word and the current mask, take the expected test value averaged over the first *n* starts. Passing to one common ultrafilter limit along the violating blocks gives a positive, normalised linear average *M*. It respects inequalities valid on reachable states throughout any neighbourhood of balance. Applying one redraw step before the test changes the finite average by at most twice its absolute bound divided by *n*. Thus *M* is stationary. For every *m* it assigns at most 4*A* to the conditional expected duration clipped at *m*. The Lean definitions are `predict` for a one-step expectation, `price` for this clipped cost and `block` for the lower bound on the capped total.

Conversely, a stationary average with that bound precludes the block estimate at any strictly larger budget. Clipping each lap at *n*² and summing costs at least as much as clipping their sum once there. Stationarity bounds the average cost of the former by 4*A* per lap. `stationaryCriterion` proves that the uniform exponential bound is equivalent to the absence of any such *M* at finite positive budget.

**From averages to probabilities.** The average need only be finitely additive on discrete masks. Encode each mask by a sequence of bits. Record the initial and final codes, the filled board and, for each *j* ≥ 0, a bit saying that the physical duration exceeds *j*. This is a compact product. Apply *M* to the conditional expectation of each continuous test of that record. The Riesz representation theorem yields an ordinary Borel probability measure. The corresponding declarations are `observe`, `compactLaw` and `framed`. `failureLaw` proves that failure of the uniform bound supplies such a measure for every chosen code. Its endpoint codes agree in law on continuous tests, the sum of probabilities of the duration bits is at most 4*A*, and the bits are eventually zero with probability one. Continuous tests whose conditional means tend uniformly to zero near balance have integral zero.

**Where the written proof takes over.** The Lean statement allows any code, even a constant one. To use it, we must relate `accessible` to actual histories, identify the static filling and the update, and choose a code retaining the side information.

A positive transition from a reachable mask has a completed finite arc as witness. Conversely, a specified admissible arc needs only finitely many draws of positive probability, so the corresponding mask transition has positive probability. This identifies the two notions of accessibility by induction from blank. The phase model’s board keeps the specified letters at the locks and fills the free cells independently. Its update toggles membership for each upper read, so two reads cancel. The passage argument in §2 of the paper identifies this with the side flip.

Encode all side labels and parity as a sequence of bits, in a fixed enumeration. Values on inaccessible masks may be chosen arbitrarily. On a reachable mask the labels are determined uniquely. At a free tile all four bits agree. At a lock its letter fixes the two passages and their bits are opposite. Two valid labellings thus differ by a single common bit on each tile, hence on the connected half-plane. Both vanish outside a finite region, fixing that bit. The home port gives the parity.

Consider the indicator of a local violation. For every reachable start, the filled board agrees with the locked letters, both endpoint codes obey the tile rules, and the even sector has all line labels zero. A failure of any one of these conditions at a specified location is a cylinder event with conditional probability zero. Its probability in the limiting law is therefore zero. The same argument rules out any consecutive duration bits going from zero to one.

With probability one there is a first zero, say at index *j*, counting from zero. The events that *j* is zero or odd have probability zero by the same cylinder test. For each positive even *j*, tracing *j*/2 upper steps checks that the first exit is at exactly that step. An earlier exit or a failure to exit by then is again detected by finitely many bits. For each finite arc, test the prescribed flip separately at each side, including the unchanged sides. Only countably many tests are needed. The home port flips, so parity alternates. The expected physical duration is the sum of the probabilities of the duration bits, at most 4*A*. The mean upper length is therefore at most 2*A*.

Finally use the continuous test from §2 of the paper for each finite arc and starting cylinder. Subtract the balanced product probability on that cylinder. The conditional mean tends uniformly to zero because the finite product depends on only finitely many free tiles. The transfer rule recovers the balanced arc probabilities. Stationarity supplies the odd port conditions from the incoming arc. Thus the coded record yields the stationary alternating law, even though its support need not consist of finitely reachable states.

The formal proof leaves this identification and the remaining geometric and reversal constructions in §8 of the paper to the written argument. The criteria in Lean range over finite words. The assertion for arbitrary real probabilities uses the argument in §2 of this supplement.
