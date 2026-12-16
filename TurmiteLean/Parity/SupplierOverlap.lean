import TurmiteLean.Parity.SupplierPacking
import TurmiteLean.Parity.SupplierCapacity

/-! Avoid choosing a different lap for every heavy unit. Count the
number of eligible laps exposing each destination, with a cap to
limit the influence of repeated access to the same small region. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread

variable {σ : SymbolField} {hb : BlockAligned σ} {a n : Nat} {os : List Offer}

/-- A lap with two visits to a candidate and two visits to a centre
incident to z. Several centres and several candidates still give one
incidence at (i,z). No lower bound on N(z) enters the definition. -/
def Exposes (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (os : List Offer) (i : Nat) (z : Cell) :=
  let N := departureCount σ a n
  (∃ c ∈ (active σ a n os).flatMap Offer.sites, ∃ s v, Twice σ hb a n i c s v) ∧
  ∃ x t u, Twice σ hb a n i x t u ∧ Adjacent x z ∧ N z ≤ 32 ∧
    (Core N x ∨ (Boundary N x ∧ ¬ Boundary N z))

theorem exposed {i : Nat} {z : Cell} (w : Exposes σ hb a n os i z) :
    z ∈ bothRings σ a n := by
  classical
  obtain ⟨_,x,t,u,h,adj,low,side⟩ := w
  have pos := h.positive adj
  have lit := light σ a n z pos low
  rcases side with core|edge
  · have b : Boundary (departureCount σ a n) z := ⟨pos,low,x,core,adj⟩
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨lit,by simpa using b⟩)
  · have b : Second (departureCount σ a n) z := ⟨pos,low,edge.2,x,edge.1,adj⟩
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨lit,by simpa using b⟩)

def tally (r : Nat) (js : List Nat) := min r js.length

def mass (r : Nat) (S : List Cell) (js : Cell → List Nat) :=
  (S.map fun z => tally r (js z)).sum

def collisions (r : Nat) (S : List Cell) (js : Cell → List Nat) :=
  (S.map fun z => tally r (js z) * tally r (js z)).sum

/-- A subcollection of laps is allowed. In particular, one can
discard the entire collection of pieces already used in U. -/
structure Supports (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) (os : List Offer)
    (S : List Cell) (js : Cell → List Nat) : Prop where
  clean : S.Nodup
  used : ∀ z ∈ S, js z ≠ []
  unique : ∀ z ∈ S, (js z).Nodup
  hit : ∀ z ∈ S, ∀ i ∈ js z, Exposes σ hb a n os i z

theorem Supports.area {S js} (w : Supports σ hb a n os S js) :
    S.length ≤ (bothRings σ a n).length := by
  apply w.clean.length_le_of_subset
  intro z hz
  obtain ⟨i,mem⟩ := List.exists_mem_of_ne_nil _ (w.used z hz)
  exact exposed (w.hit z hz i mem)

private theorem square (x y : Nat) : 2*x*y ≤ x*x+y*y := by
  have aux (x y : Nat) (le : y ≤ x) : 2*x*y ≤ x*x+y*y := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    have eq : (y+k)*(y+k)+y*y = 2*(y+k)*y+k*k := by grind
    omega
  rcases Nat.le_total y x with l|l
  · exact aux _ _ l
  · have := aux _ _ l
    rw [Nat.mul_right_comm,Nat.add_comm]
    exact this

private theorem energy (r : Nat) (S : List Cell) (js : Cell → List Nat) (b c : Nat) :
    2*b*c*mass r S js ≤ b*b*S.length + c*c*collisions r S js := by
  induction S with
  | nil => simp [mass,collisions]
  | cons z zs ih =>
    have step : 2*b*c*tally r (js z) ≤ b*b+c*c*(tally r (js z)*tally r (js z)) := by
      have := square b (c*tally r (js z))
      rw [Nat.mul_assoc (2*b),show c*c*(tally r (js z)*tally r (js z)) =
        c*tally r (js z)*(c*tally r (js z)) by ac_rfl]
      exact this
    rw [List.length_cons,Nat.mul_succ]
    simp only [mass,collisions,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

theorem second_moment {S js} (w : Supports σ hb a n os S js) (r : Nat) :
    mass r S js * mass r S js ≤ (bothRings σ a n).length * collisions r S js := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ w.area)
  by_cases empty : S = []
  · simp [mass,empty]
  let t := mass r S js
  let c := collisions r S js
  let k := S.length
  have pos : 0 < k := by unfold k; cases S <;> simp_all
  have e : 2*t*k*t ≤ t*t*k + k*k*c := energy r S js t k
  rw [show 2*t*k*t = 2*(t*t*k) by ac_rfl,show k*k*c = k*c*k by ac_rfl] at e
  exact Nat.le_of_mul_le_mul_right (show t*t*k ≤ k*c*k by omega) pos

private theorem weights (r : Nat) (S : List Cell) (js : Cell → List Nat) :
    mass r S js ≤ r * S.length ∧
    2*r*mass r S js ≤ r*r*S.length + collisions r S js := by
  refine ⟨?_,by simpa using energy r S js r 1⟩
  induction S with
  | nil => simp [mass]
  | cons z zs ih =>
    have low : tally r (js z) ≤ r := Nat.min_le_left _ _
    rw [List.length_cons,Nat.mul_succ]
    simp only [mass,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- The second estimate discounts destinations reached only rarely.
Its slack per touched site is the square of the unused capacity. -/
theorem overlap {S js} (w : Supports σ hb a n os S js) (r : Nat) :
    mass r S js ≤ r * (bothRings σ a n).length ∧
    2*r*mass r S js ≤ r*r*(bothRings σ a n).length + collisions r S js := by
  have bound := weights r S js
  exact ⟨Nat.le_trans bound.1 (Nat.mul_le_mul_left _ w.area),
    Nat.le_trans bound.2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ w.area) _)⟩

theorem square_of_overlap (σ : SymbolField) (hb : BlockAligned σ) (a n U : Nat)
    (ks : List LineKey) :
    let os := offers (W σ a).symbols (touched (trace σ a n)) ks (lapPartition σ hb a n)
    let H := heavyCost (isLight σ a n) os
    (U < H*H → ∃ S js, Supports σ hb a n os S js ∧
      (3*(H*H) ≤ mass 3 S js ∨ 16*(H*H) + collisions 4 S js ≤ 8*mass 4 S js)) →
    H*H ≤ max U ((ring σ a n false).length + (ring σ a n true).length) := by
  intro os H supply
  rcases Nat.lt_or_ge U (H*H) with small|big
  · obtain ⟨S,js,ok,rich⟩ := supply small
    have three := (overlap ok 3).1
    have four := (overlap ok 4).2
    rw [bothRings,List.length_append] at three four
    omega
  · exact Nat.le_trans big (Nat.le_max_left _ _)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread
