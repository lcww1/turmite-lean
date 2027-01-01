# Reading the conditional results

Each block below is extracted verbatim from the checked source. The examples explain how to supply the arguments on paper. They are separate from the formal proof and are not additional postulates. All corner coordinates are integers.

## A through port

[Pocket](Phase/Pocket.lean)

```lean
def pocket (I : Finset ℤ) (P : EventP) (J : ℤ → EventP) (E : Patch) :=
  ∀ A ⊆ E, P A → ∃ X ⊆ I, ∃ Y : Finset ℤ, Y.card < X.card ∧
    ∃ f : ℤ → ℤ, Set.InjOn f X ∧ ∀ i ∈ X, f i ∉ Y → J i A
```

In Figure 1 choose the event that the two specified arches are present in the finite box. Use the three left entries −10, −8 and −6 for X and the local exits −9 and −7 for Y. Map each entry to the exit reached by its finite upper trace, extending the function arbitrarily off X. There are no repeated exits by reversibility. Every exit outside Y is on the other side. For J require such a completed trace in the box. The sample map takes the three entries to −9, 7 and −5. For the large-scale event in the paper the interval and hence X and Y may depend on the configuration. The geometry supplying this injection is in §4.

## Capacity and query certificates

[Reveal](Phase/Reveal.lean)

```lean
def bridge (s : Rotor) (L R : Patch) : EventP := fun A =>
  ∃ x ∈ L, ∃ y ∈ R, Net s A x y
def asked (s : Rotor) (S : Patch) (c : Cell) : EventP := fun A =>
  ∃ x ∈ S, ∃ u w, link s c u w ∧ Net s A x u
```

[Congestion](Phase/Congestion.lean)

```lean
def threads (s : Rotor) (L R E : Patch) (m : ℕ) :=
  ∃ D : Fin m → Patch, (∀ i, D i ⊆ E ∧ bridge s L R (D i)) ∧
    ∀ c ∈ E, (Finset.univ.filter fun i => c ∈ D i).card ≤ 2
```

[Switching](Phase/Switching.lean)

```lean
def Tests (E : Patch) (P : EventP) (H : Cell → EventP) :=
  ∀ A ⊆ E, ∀ B ⊆ E, A ⊆ B → ¬P A → P B → ∃ e ∈ B, e ∉ A ∧ H e A
```

For one right-colour bond in tile (0,0) take L and R to be the singleton corners (0,0) and (1,1). When this bond is open we can take two copies of its singleton edge set. Each is a bridge and congestion is exactly two. When closed take zero copies. For the same one-bond graph take the shell consisting of (0,0). The query condition always holds for that bond by the empty path at its first endpoint. Any change from failure to success necessarily adds the bond. For general crossing graphs the Lean theorem `shellTests` supplies Tests from the stated shell separation property. The geometric construction of the family of crossings and the single-arm bound in §5 supply the other hypotheses of `manyStarts`.

## Branches with extra children

[Branching](Phase/Branching.lean)

```lean
def branching (m : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0,b,L => b = 0 ∧ 1 ≤ L
  | j+1,b,L => ∃ d ≥ m, ∃ f : Fin d → ℕ,
      L = ∑ i, f i ∧ ∀ i, branching m j (if d = m then b else b-1) (f i)
```

Take m = 2 and depth two. Give the root two children and each child three leaves. This witnesses branching 2 2 1 6. At the first node the remaining obligation stays at one, at each second node it drops to zero and each of six terminal nodes has weight one. The leaf inequality is an equality. The passage from a polygonal curve to such a tree in §6 is a separate argument.

## Circuits and the dyadic level bound

[Gates](Phase/Gates.lean)

```lean
def boxV (j : ℕ) := squareV (2^j)
def boxE (s : Rotor) (j : ℕ) := incident s (boxV j)
def outTo (s : Rotor) (j k : ℕ) : EventP := fun A => ∃ a ∈ boxV j, farNet s (boxV k) a A
def blockInput (s : Rotor) (q : ℝ) := ∀ k,
  prob (1/2) (boxE s (k+2)) (outTo s (k+1) (k+2)) ≤ q^2
```

[Annuli](Phase/Annuli.lean)

```lean
def crossing (s : Rotor) (j n : ℕ) : Set Tiles :=
  {g | ∃ a ∈ squareV (2^j), ∃ b ∉ squareV (2^(j+n)), Joined s g a b}
def Annuli (v : Word) (s : Rotor) (C q : ℝ) :=
  ∀ j n, plane v (crossing s j n) ≤ ENNReal.ofReal (C*q^n)
```

Take the tracked colour to be R for a balanced RL word. For each dyadic ratio-two annulus, the event of an odd surrounding circuit strictly between the two square boundaries prevents outTo. Box crossing gives a lower bound ε₁ on that circuit probability for all sufficiently large scales. For each of the finitely many remaining k, closing every bond incident to the inner square works with probability 2 to the power minus the number of incident bonds. Choose ε as the minimum of those positive probabilities, ε₁ and 1/2. Then q = √(1−ε) is in (0,1) and witnesses blockInput. Repeat for L and take the larger q. The box-crossing step is external. Annuli then has the witnesses C = 1/q and q by the Lean theorem `annulusLaw` for any word on which the chosen colour has probability at most 1/2. The argument does not infer an infinite family of inequalities from a finite experiment.

## A reflected event

In `tapeBound` the finite set E indexes independent signs. Label N signs by the distinct cells (1,0) through (N,0). The event that the first two signs agree has probability p²+(1−p)² for either parameter p or 1−p, a simple example with the required symmetry for N at least two. For the more demanding event in §7 the same symmetry follows by reflecting every turn of the path and its lock mask. The interpretation of these labels as an ordered list and the stopping rule appear in §7.
