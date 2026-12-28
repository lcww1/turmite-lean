import TurmiteLean.Highways.PlateauBoundary.EndpointTests
import TurmiteLean.Highways.PlateauBoundary.LocalBounds
import TurmiteLean.Highways.PlateauSixteenLap.BalanceAndClosure

/-!
# The short and long endpoint closures

**Setting.** One lap `lapIter t Parity.blank` of the blank LLRR history, with t arbitrary, a row k ≥ 0 and adjacent columns I and z.
Put d = `linkSide I z`, the horizontal side of column z towards column I, and write -d for its opposite. The cells are
Z = (z, k), P = (I, k), H = (z, k+1), U = (I, k+1), L = (2z-I, k+1), H₂ = (z, k+2) and C = (2z-I, k+2). Below, `~` is the crossing
of an edge and `—` the pairing by a tile.

**Results.** Both theorems prove `EndpointCondition` at the lap t with M = L, T = H₂ and the common neighbour C, from the use of L.d,
the pairing L.d — L.N and the pairings along one of two routes from L.d to H₂.S.
* `short_endpoint_condition`: L.d ~ H.(-d) — H.N ~ H₂.S.
* `long_endpoint_condition`: L.d ~ H.(-d) — H.S ~ Z.N — Z.d ~ P.(-d) — P.N ~ U.S — U.(-d) ~ H.d — H.N ~ H₂.S.

**Route of proof.** Following the route shows that H₂.S is used. If H₂ paired S with -d while C paired S with d, the path
H₂.S — H₂.(-d) ~ C.d — C.S ~ L.N — L.d would close the route to a loop of eight, respectively sixteen, ports. The south ports of either
loop lie in the rows k+1 and k+2, so for k ≥ 0 the axis port, the south port of the origin, is not among them. A set of ports closed
under both matchings that omits the axis port contains no port of Γ, against the use of L.d.

**Scope.** The pairings along the routes are hypotheses, except H.d — H.N on the long route, which follows from H.S — H.(-d) by the tile
table. The long route uses both arcs of H; no visit count is assumed at any cell. No return pair, schedule, distance or window is
assumed. It is not shown that either route occurs, and no profile is realised or excluded.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixteenLap

/-! ## Loops given by their crossings and their arcs -/

/-- The ports occurring in a list of pairs. -/
private def ends (l : List (LatticeHalfEdge × LatticeHalfEdge)) : List LatticeHalfEdge :=
  l.flatMap (fun x => [x.1, x.2])

/-- An involution that exchanges the two entries of each pair of a list preserves the set of entries. -/
private theorem ends_closed (f : LatticeHalfEdge → LatticeHalfEdge) (hf : ∀ p, f (f p) = p)
    (l : List (LatticeHalfEdge × LatticeHalfEdge)) (h : ∀ x, x ∈ l → f x.1 = x.2) :
    ∀ p, p ∈ ends l → f p ∈ ends l := by
  intro p hp
  obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp hp
  refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
  have e := h x hx
  rcases List.mem_cons.mp hpx with rfl | hpx
  · rw [e]
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  · rw [List.mem_singleton.mp hpx, ← e, hf]
    exact List.mem_cons_self

/-- If the pairs of X are crossings, the pairs of A are arcs, both lists have the same ports, and the axis port is not among them, then
none of these ports is on Γ. No two ports or cells of the lists are assumed distinct. -/
private theorem loop_off_gamma (σ : SymbolField) (X A : List (LatticeHalfEdge × LatticeHalfEdge))
    (hX : ∀ x, x ∈ X → cross x.1 = x.2) (hA : ∀ x, x ∈ A → (tiling σ).internal x.1 = x.2)
    (hXA : ∀ p, p ∈ ends X → p ∈ ends A) (hAX : ∀ p, p ∈ ends A → p ∈ ends X)
    (haxis : ∀ p, p ∈ ends X → p ≠ axisEdge) : ∀ p, p ∈ ends X → ¬ OnGamma σ p := by
  intro p hp hg
  exact haxis axisEdge ((closed_ports_iff (tiling σ) (· ∈ ends X) (ends_closed cross cross_involutive X hX)
    (fun r hr => hAX _ (ends_closed _ (tiling σ).internal_involutive A hA r (hXA r hr))) axisEdge p hg).mpr hp) rfl

/-! ## Local geometry -/

/-- In every row, column z is the neighbour of column 2z-I across d, and column I is the neighbour of column z across d. -/
private theorem link_neighbours (I z : Int) (hz : z = I - 1 ∨ z = I + 1) (j : Int) :
    neighbour (2*z-I,j) (linkSide I z) = (z,j) ∧ neighbour (z,j) (linkSide I z) = (I,j) := by
  rcases link_cases I z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩ <;> rw [r]
  · exact ⟨Prod.ext (show 2*z-I+1 = z by omega) rfl, Prod.ext (show z+1 = I by omega) rfl⟩
  · exact ⟨Prod.ext (show 2*z-I-1 = z by omega) rfl, Prod.ext (show z-1 = I by omega) rfl⟩

/-- The crossing of an edge between two named cells. -/
private theorem cross_to {X Y : Cell} {s : Side} (h : neighbour X s = Y) : cross ⟨X,s⟩ = ⟨Y,s.opposite⟩ := by
  subst h; rfl

private theorem cross_up (i j : Int) : cross ⟨(i,j),Side.north⟩ = ⟨(i,j+1),Side.south⟩ := rfl

/-- Copied from the private declaration of this name in BalanceAndClosure.lean. -/
private theorem internal_eq (T : Configuration) {c : Cell} {s s' : Side} (h : (T c).mate s = s') :
    T.internal ⟨c,s⟩ = ⟨c,s'⟩ := congrArg (HalfEdge.mk c) h

/-- If the south side is paired with one horizontal side, the north side is paired with the other. -/
private theorem north_of_south : ∀ (T : Tile) (d : Side), d = Side.east ∨ d = Side.west →
    T.mate Side.south = d.opposite → T.mate Side.north = d := by
  intro T d
  cases T <;> cases d <;> decide

/-- Paired sides are used together. Adapted from the private `use_mate` in EndpointTests.lean. -/
private theorem use_arc {σ : SymbolField} {X : Cell} {x y : Side} (h : (tiling σ X).mate x = y) :
    OnGamma σ ⟨X,y⟩ ↔ OnGamma σ ⟨X,x⟩ := by
  subst h
  exact onGamma_mate σ X x

/-- The two ports of an edge are used together. -/
private theorem use_edge {σ : SymbolField} {p q : LatticeHalfEdge} (h : cross p = q) : OnGamma σ q ↔ OnGamma σ p := by
  subst h
  exact onGamma_cross σ p

/-! ## The two closures -/

/-- **Short closure.** Suppose the lap uses L.d and pairs L.d with L.N and H.N with H.(-d). Then the endpoint condition holds with
M = L, T = H₂ and common neighbour C: H₂.S is used, and H₂.S — H₂.(-d) and C.S — C.d do not hold together, since they would complete a
loop of eight ports without the axis port. -/
theorem short_endpoint_condition (t : Nat) (I z k : Int) (hk : 0 ≤ k) (hz : z = I - 1 ∨ z = I + 1)
    (hL : OnGamma (lapIter t Parity.blank) ⟨(2*z-I,k+1),linkSide I z⟩)
    (mL : (tiling (lapIter t Parity.blank) (2*z-I,k+1)).mate (linkSide I z) = Side.north)
    (mH : (tiling (lapIter t Parity.blank) (z,k+1)).mate Side.north = (linkSide I z).opposite) :
    EndpointCondition t (2*z-I,k+1) (z,k+2) (2*z-I,k+2)
      (linkSide I z) Side.south Side.north (linkSide I z).opposite := by
  have hd := linkSide_horizontal I z
  have xL := cross_to (link_neighbours I z hz (k+1)).1
  have xC := cross_to (link_neighbours I z hz (k+2)).1
  have up : k + 1 + 1 = k + 2 := by omega
  have xLC := cross_up (2*z-I) (k+1)
  have xHH := cross_up z (k+1)
  rw [up] at xLC xHH
  generalize linkSide I z = d at *
  refine ⟨hL, (use_edge xHH).mpr ((use_arc mH).mp ((use_edge xL).mpr hL)), mL, ?_⟩
  rintro ⟨mT, mC⟩
  rw [Side.opposite_involutive] at mC
  change (tiling (lapIter t Parity.blank) (2*z-I,k+2)).mate Side.south = d at mC
  refine loop_off_gamma (lapIter t Parity.blank)
    [(⟨(2*z-I,k+1),d⟩, ⟨(z,k+1),d.opposite⟩),
     (⟨(z,k+1),Side.north⟩, ⟨(z,k+2),Side.south⟩),
     (⟨(2*z-I,k+2),d⟩, ⟨(z,k+2),d.opposite⟩),
     (⟨(2*z-I,k+1),Side.north⟩, ⟨(2*z-I,k+2),Side.south⟩)]
    [(⟨(2*z-I,k+1),d⟩, ⟨(2*z-I,k+1),Side.north⟩),
     (⟨(z,k+1),Side.north⟩, ⟨(z,k+1),d.opposite⟩),
     (⟨(z,k+2),Side.south⟩, ⟨(z,k+2),d.opposite⟩),
     (⟨(2*z-I,k+2),Side.south⟩, ⟨(2*z-I,k+2),d⟩)]
    ?_ ?_ ?_ ?_ ?_ ⟨(2*z-I,k+1),d⟩ (by simp [ends]) hL
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact xL
    · exact xHH
    · exact xC
    · exact xLC
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact internal_eq _ mL
    · exact internal_eq _ mH
    · exact internal_eq _ mT
    · exact internal_eq _ mC
  · intro p hp
    simp only [ends, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ends]
  · intro p hp
    simp only [ends, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ends]
  · intro p hp e
    have es : p.side = Side.south := congrArg HalfEdge.side e
    have er : p.cell.2 = 0 := congrArg (fun q : LatticeHalfEdge => q.cell.2) e
    simp only [ends, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hd with rfl | rfl <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | (cases es; done)
        | (change k + 2 = 0 at er; omega)

/-- **Long closure.** Suppose the lap uses L.d and pairs L.d with L.N, H.S with H.(-d), U.S with U.(-d), P.N with P.(-d) and Z.N with
Z.d. Then H also pairs N with d, and the endpoint condition holds with M = L, T = H₂ and common neighbour C: H₂.S is used, and
H₂.S — H₂.(-d) and C.S — C.d do not hold together, since they would complete a loop of sixteen ports without the axis port. The cells P
and Z of the row k contribute no south port, so k = 0 is allowed. -/
theorem long_endpoint_condition (t : Nat) (I z k : Int) (hk : 0 ≤ k) (hz : z = I - 1 ∨ z = I + 1)
    (hL : OnGamma (lapIter t Parity.blank) ⟨(2*z-I,k+1),linkSide I z⟩)
    (mL : (tiling (lapIter t Parity.blank) (2*z-I,k+1)).mate (linkSide I z) = Side.north)
    (mH : (tiling (lapIter t Parity.blank) (z,k+1)).mate Side.south = (linkSide I z).opposite)
    (mU : (tiling (lapIter t Parity.blank) (I,k+1)).mate Side.south = (linkSide I z).opposite)
    (mP : (tiling (lapIter t Parity.blank) (I,k)).mate Side.north = (linkSide I z).opposite)
    (mZ : (tiling (lapIter t Parity.blank) (z,k)).mate Side.north = linkSide I z) :
    EndpointCondition t (2*z-I,k+1) (z,k+2) (2*z-I,k+2)
      (linkSide I z) Side.south Side.north (linkSide I z).opposite := by
  have hd := linkSide_horizontal I z
  have xL := cross_to (link_neighbours I z hz (k+1)).1
  have xH := cross_to (link_neighbours I z hz (k+1)).2
  have xC := cross_to (link_neighbours I z hz (k+2)).1
  have xZ := cross_to (link_neighbours I z hz k).2
  have up : k + 1 + 1 = k + 2 := by omega
  have xLC := cross_up (2*z-I) (k+1)
  have xHH := cross_up z (k+1)
  have xZH := cross_up z k
  have xPU := cross_up I k
  rw [up] at xLC xHH
  have mH' := north_of_south _ _ hd mH
  generalize linkSide I z = d at *
  have u1 := (use_arc mH).mp ((use_edge xL).mpr hL)
  have u2 := (use_arc mZ).mpr ((use_edge xZH).mp u1)
  have u3 := (use_arc mP).mp ((use_edge xZ).mpr u2)
  have u4 := (use_arc mU).mpr ((use_edge xPU).mpr u3)
  have u5 := (use_arc mH').mp ((use_edge xH).mp u4)
  refine ⟨hL, (use_edge xHH).mpr u5, mL, ?_⟩
  rintro ⟨mT, mC⟩
  rw [Side.opposite_involutive] at mC
  change (tiling (lapIter t Parity.blank) (2*z-I,k+2)).mate Side.south = d at mC
  refine loop_off_gamma (lapIter t Parity.blank)
    [(⟨(2*z-I,k+1),d⟩, ⟨(z,k+1),d.opposite⟩),
     (⟨(z,k),Side.north⟩, ⟨(z,k+1),Side.south⟩),
     (⟨(z,k),d⟩, ⟨(I,k),d.opposite⟩),
     (⟨(I,k),Side.north⟩, ⟨(I,k+1),Side.south⟩),
     (⟨(z,k+1),d⟩, ⟨(I,k+1),d.opposite⟩),
     (⟨(z,k+1),Side.north⟩, ⟨(z,k+2),Side.south⟩),
     (⟨(2*z-I,k+2),d⟩, ⟨(z,k+2),d.opposite⟩),
     (⟨(2*z-I,k+1),Side.north⟩, ⟨(2*z-I,k+2),Side.south⟩)]
    [(⟨(2*z-I,k+1),d⟩, ⟨(2*z-I,k+1),Side.north⟩),
     (⟨(z,k+1),Side.south⟩, ⟨(z,k+1),d.opposite⟩),
     (⟨(z,k),Side.north⟩, ⟨(z,k),d⟩),
     (⟨(I,k),Side.north⟩, ⟨(I,k),d.opposite⟩),
     (⟨(I,k+1),Side.south⟩, ⟨(I,k+1),d.opposite⟩),
     (⟨(z,k+1),Side.north⟩, ⟨(z,k+1),d⟩),
     (⟨(z,k+2),Side.south⟩, ⟨(z,k+2),d.opposite⟩),
     (⟨(2*z-I,k+2),Side.south⟩, ⟨(2*z-I,k+2),d⟩)]
    ?_ ?_ ?_ ?_ ?_ ⟨(2*z-I,k+1),d⟩ (by simp [ends]) hL
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact xL
    · exact xZH
    · exact xZ
    · exact xPU
    · exact xH
    · exact xHH
    · exact xC
    · exact xLC
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact internal_eq _ mL
    · exact internal_eq _ mH
    · exact internal_eq _ mZ
    · exact internal_eq _ mP
    · exact internal_eq _ mU
    · exact internal_eq _ mH'
    · exact internal_eq _ mT
    · exact internal_eq _ mC
  · intro p hp
    simp only [ends, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ends]
  · intro p hp
    simp only [ends, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ends]
  · intro p hp e
    have es : p.side = Side.south := congrArg HalfEdge.side e
    have er : p.cell.2 = 0 := congrArg (fun q : LatticeHalfEdge => q.cell.2) e
    simp only [ends, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hd with rfl | rfl <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | (cases es; done)
        | (change k + 1 = 0 at er; omega)
        | (change k + 2 = 0 at er; omega)

end TurmiteLean.Highways.PlateauBoundary
