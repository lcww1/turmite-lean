import TurmiteLean.Highways.PlateauRowZero.UnmaskedWitnesses

/-!
# Four cells and fourteen visits at gap eight

For odd returns `u < v` of the blank LLRR start with equal return data (`BlankReturnDataEq u v`) and first single-pass
offset `ρ`, put `r = u + ρ`, `s = r + 1` and `L = v − 1`, and assume `v = r + 8`. The difference `v − u` is otherwise
arbitrary. Write `Γ_t` for `OnGamma` at `t`, `q = ⟨(i, 0), p⟩` and `K` for the component of `q` in the tiling at `u`.

* `beta_four_cells`: under the β schedule, if no return-mask cell is a `BetaExchangeWitness` and some half-edge of `K` is
  on `Γ_s`, there are half-edges `a`, `b`, `d`, `c` of `K` in four pairwise distinct cells with `GapEightFourCells`.
* `four_cells_visit_lower_bound`: the visit totals over `[u, v)` of the cells of any such `a`, `b`, `d`, `c` sum to at
  least fourteen.
* `beta_four_cells_fourteen`: both conclusions, for the same four half-edges.

**What the definition retains.** `GapEightFourCells` keeps the original half-edges and their full witness data; the bound
is not part of it, but is derived from it.

* *Positive rows*: the first clause of `MaskedContact` for `a` and `b`, and of `UnmaskedWitness` for `d` and `c`.
* *Incidence to `K`*: `a` and `b` are entries of `K` by `NextLapChange`, `c` is one by `FinalLapChange`, and `d` is
  connected to `q` in the tiling at `u` by `BetaDeparture`.
* *The masked cells, of `a` and `b`*: `MaskedContact` puts them in the return mask, with a single pass and an exchange at
  `r` and a single pass at `s`; `MaskedTail` makes them unvisited on the final two laps, `v − 2` and `v − 1`; and each
  visit total is three or seven, independently of the other.
* *The unmasked cells, of `d` and `c`*: `UnmaskedWitness` puts them off the return mask, with an exchange at `L` (in
  `BetaExchangeWitness`). Its `IntermediaryProfile` makes them unvisited on `[u, r]`, both ends included, with visit
  total a positive multiple of four.
* *The single pass at `L`* is asserted for the cell of `c` only. The cell of `d` is exchanged at `L`, but might be passed
  twice.

**Route.** Each pair is distinct by the theorem that supplies it. A cell of the first pair is in the return mask and a cell
of the second is not, so the four cross inequalities need no counting. The bound is `3 + 3 + 4 + 4`.

**Reading the bound.** Fourteen counts visits with multiplicity, summed over the four cells. It is not a number of distinct
laps, since one lap may visit several of the cells or one of them twice, and it is not a number of uses of sides of `K`,
since a visit to one of the cells need not use a half-edge of `K`.

**Not claimed**: that `c` is a second departure, being only a change of membership of `Γ_L` across an arc of the tiling at
`u`; that equality holds in the bound, or that any of the totals is attained; that the hypothesis on `Γ_s` follows from the
others, since it is assumed here and says only that `K` meets `Γ_s`; that the β schedule is excluded; that a masked
`BetaExchangeWitness` is possible or impossible; or that a configuration satisfying the hypotheses is reachable.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap

/-! ## Definitions -/

/-- The four cells are pairwise distinct. -/
def FourDistinctCells (x y z w : Cell) : Prop :=
  x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w

/-- Four half-edges in pairwise distinct cells: two masked witnesses `a` and `b`, a departure `d` and a change `c` on the
final lap, both in unmasked witness cells, the cell of `c` being passed once at `v − 1`. -/
def GapEightFourCells (u v ρ : Nat) (i : Int) (p : Side)
    (a b d c : LatticeHalfEdge) : Prop :=
  FourDistinctCells a.cell b.cell d.cell c.cell ∧
  GapEightMaskedWitness u v ρ ⟨(i,0),p⟩ a ∧
  GapEightMaskedWitness u v ρ ⟨(i,0),p⟩ b ∧
  BetaDeparture u v i p d ∧ UnmaskedWitness u v ρ i p d.cell ∧
  FinalLapChange u v ⟨(i,0),p⟩ c ∧ UnmaskedWitness u v ρ i p c.cell ∧
  visitCount (lapIter (v - 1) Parity.blank) c.cell = 1

/-! ## Masked against unmasked -/

/-- The cell of a masked witness is not an unmasked witness cell: the first is in the return mask, the second is not. -/
private theorem fourCells_masked_ne_unmasked (u v ρ : Nat) (i : Int) (p : Side) (q a : LatticeHalfEdge) (x : Cell)
    (ha : GapEightMaskedWitness u v ρ q a) (hx : UnmaskedWitness u v ρ i p x) : a.cell ≠ x := by
  intro e
  have hm : returnMask u v a.cell := ha.2.1.2.1.1
  exact hx.2.2.1 (e ▸ hm)

/-! ## The four cells -/

/-- **Four cells**: under the β schedule at gap eight, if no return-mask cell is a `BetaExchangeWitness` and the component
of `⟨(i, 0), p⟩` in the tiling at `u` meets `Γ` at `u + ρ + 1`, the two masked and the two unmasked witnesses lie in four
pairwise distinct cells. -/
theorem beta_four_cells (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p)
    (hNA : ¬ (∃ x : Cell, BetaExchangeWitness u v i p x ∧ returnMask u v x))
    (hH : ∃ b : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ b ∧
      OnGamma (lapIter (u + ρ + 1) Parity.blank) b) :
    ∃ a b d c : LatticeHalfEdge, GapEightFourCells u v ρ i p a b d c := by
  obtain ⟨a, b, hab, ha, hb⟩ := beta_two_masked_witnesses u v hu hv huv h ρ hρ hg i hX p hp hd hβ hNA hH
  obtain ⟨d, c, hcd, hD, hUd, hc, hUc, hV⟩ := beta_two_unmasked_witnesses u v hu hv huv h ρ hρ hg i hX p hp hd hβ hNA hH
  have cross := fourCells_masked_ne_unmasked u v ρ i p ⟨(i, 0), p⟩
  exact ⟨a, b, d, c,
    ⟨hab, cross a d.cell ha hUd, cross a c.cell ha hUc, cross b d.cell hb hUd, cross b c.cell hb hUc, hcd.symm⟩,
    ha, hb, hD, hUd, hc, hUc, hV⟩

/-! ## The visit bound -/

/-- **Fourteen visits**: the visit totals of the four cells over `[u, v)`, counted with multiplicity, sum to at least
fourteen: at least three for each masked cell and at least four for each unmasked cell. -/
theorem four_cells_visit_lower_bound (u v ρ : Nat) (i : Int) (p : Side)
    (a b d c : LatticeHalfEdge) (hf : GapEightFourCells u v ρ i p a b d c) :
    14 ≤ visitTotal u v a.cell + visitTotal u v b.cell +
      visitTotal u v d.cell + visitTotal u v c.cell := by
  obtain ⟨_, ⟨_, _, _, ha⟩, ⟨_, _, _, hb⟩, _, ⟨_, _, _, _, hd⟩, _, ⟨_, _, _, _, hc⟩, _⟩ := hf
  have hd4 : 4 ≤ visitTotal u v d.cell := hd.2.2.1
  have hc4 : 4 ≤ visitTotal u v c.cell := hc.2.2.1
  omega

/-- **Four cells with fourteen visits**: under the hypotheses of `beta_four_cells`, the same four half-edges carry the full
witness data and the bound. -/
theorem beta_four_cells_fourteen (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p)
    (hNA : ¬ (∃ x : Cell, BetaExchangeWitness u v i p x ∧ returnMask u v x))
    (hH : ∃ b : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ b ∧
      OnGamma (lapIter (u + ρ + 1) Parity.blank) b) :
    ∃ a b d c : LatticeHalfEdge, GapEightFourCells u v ρ i p a b d c ∧
      14 ≤ visitTotal u v a.cell + visitTotal u v b.cell +
        visitTotal u v d.cell + visitTotal u v c.cell := by
  obtain ⟨a, b, d, c, hf⟩ := beta_four_cells u v hu hv huv h ρ hρ hg i hX p hp hd hβ hNA hH
  exact ⟨a, b, d, c, hf, four_cells_visit_lower_bound u v ρ i p a b d c hf⟩

end TurmiteLean.Highways.PlateauRowZero
