import TurmiteLean.Highways.PlateauEighteenLap.F1WFourSchedules

/-!
# Upper corners of the links in row one, and the links and south sides of row two

**General helpers.** `corner_eligibility_step` and `upper_corner_forces_side` hold for every configuration T, every half-edge g
and every potential k of the curve of g. No walk, lap or return is assumed. The private lemmas of the first three sections hold
for an arbitrary configuration, symbol field or lap of the actual blank history. The later private lemmas `uz_full` and
`J_double` have F1 premises.

**Conditional scope of the F1 results.** `f1_upper_corner_restrictions` assumes only the common clock and the links
`F1LinksAt`. In the other F1 theorems `u` and `v` = u + 18 are odd returns of the actual blank history with equal return data, in
the case where the outward weight of X is 0 (`ZeroOut18`). The conclusions are necessary conditions on such a hypothetical pair,
for both physical orientations b, and with the same b, p, E, `slots` and the same visit count at V at E throughout. The further
premises w = 4, q = 4 and a double visit to J are stated where they are used, and none is derived. It is not shown that a pair or
any of these cases occurs, or that none does. No periodicity is assumed, and no stage is evaluated.

**Notation.** As in `F1Links`: m = `pairSide b` points from O to X, and U, V, J lie in row one above O, X, P. `above18` gives the
cells U₂, V₂, J₂ of row two. Offsets k refer to `lap18 u p k` and are not stages.

**F1 results.**
* `f1_upper_corner_restrictions`: a use of another side at the upper corner of U-V forces U-V except at 10 and 11, and one at the
  upper corner of V-J forces V-J except at E. If U-V or V-J is used, a use of a north side of row two at the upper corner of the
  link above it forces that link. At E a use of the outward side of J₂ forces the outward side of J.
* `f1_row_two_A`, `f1_row_two_B`: bounds for the offsets of the links U₂-V₂ and, for w = 4, V₂-J₂. These are inclusions only. It is
  not claimed that a link in row two is used.
* `f1_row_two_south`: the exact offsets of the south sides of V₂ for w = 4, of U₂ if also q = 4, and of J₂ if J has a double visit.
* `f1_row_two_pattern_II`: the case E = 0 without a visit to V at E, with q = 4 and a double visit to J as premises. A use of V₂-J₂
  at the offset 0 is not excluded.

**Argument.** A corner is eligible if k plus the colour has the common value of the curve. Both ends of a used side are eligible,
and exactly one end of an unused side is. So a used side at the upper end of a side with eligible lower end forces that side. For
U-V the lower end is the upper end of the link O-X. For V-J it is the upper end of the inward side of P, whose lower end is not
eligible unless the lap crosses row zero at X. Away from E such a crossing forces a reflected loop, which misses row one. At E
the lower end of the outward side of P is not eligible, which gives the step at J. The south sides of row two are the north sides
of row one, and north plus south equals the sum of the two horizontal uses.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

/-- The corner x is eligible: k plus the colour has the same value at x as at the low end of g. -/
def CornerEligible18 (g : LatticeHalfEdge) (k : Cell → Fin 2) (x : Cell) : Prop :=
  k x + cornerColour x = k (cornerLow g) + cornerColour (cornerLow g)

/-- The cell immediately above x. -/
def above18 (x : Cell) : Cell := (x.1, x.2 + 1)

/-- The curve uses the side m of the cell above x, or the north side of x or y. For y next to x in the horizontal direction m
these are the three other sides at the upper end of the side m of x. -/
def UpperUse18 (σ : SymbolField) (x y : Cell) (m : Side) : Prop :=
  OnGamma σ ⟨above18 x,m⟩ ∨ OnGamma σ ⟨x,Side.north⟩ ∨ OnGamma σ ⟨y,Side.north⟩

/-! ## Corners in an arbitrary configuration -/

/-- Corners whose entry sums have different parities have different colours. -/
private theorem colour_ne (x y : Cell) (h : (x.1 + x.2) % 2 ≠ (y.1 + y.2) % 2) : cornerColour x ≠ cornerColour y := by
  unfold cornerColour
  split <;> split <;> first | decide | (exfalso; omega)

/-- The two ends of every side have different colours. -/
private theorem colour_ends_ne (z : LatticeHalfEdge) : cornerColour (cornerLow z) ≠ cornerColour (cornerHigh z) := by
  obtain ⟨⟨a, d⟩, s⟩ := z
  apply colour_ne
  cases s <;> simp only [cornerLow, cornerHigh] <;> omega

/-- **One side.** Both ends of a used side are eligible. For an unused side, the high end is eligible exactly when the low end is
not. -/
theorem corner_eligibility_step (T : Configuration) (g : LatticeHalfEdge) (k : Cell → Fin 2)
    (hk : ∀ z : LatticeHalfEdge, k (cornerLow z) ≠ k (cornerHigh z) ↔ T.CurveConnected g z)
    (z : LatticeHalfEdge) :
    (T.CurveConnected g z →
      CornerEligible18 g k (cornerLow z) ∧ CornerEligible18 g k (cornerHigh z)) ∧
    (¬ T.CurveConnected g z →
      (CornerEligible18 g k (cornerHigh z) ↔ ¬ CornerEligible18 g k (cornerLow z))) := by
  have table : ∀ x y c d w : Fin 2, x = y → c ≠ d → (y + d = w ↔ ¬ x + c = w) := by decide
  refine ⟨component_corner_invariant T g k hk z, fun h => ?_⟩
  exact table _ _ _ _ _ (Classical.byContradiction fun e => h ((hk z).mp e)) (colour_ends_ne z)

/-- **The upper corner.** If the low end of z is eligible and a used side r ends at the high end of z, then z is used. -/
theorem upper_corner_forces_side (T : Configuration) (g : LatticeHalfEdge) (k : Cell → Fin 2)
    (hk : ∀ z : LatticeHalfEdge, k (cornerLow z) ≠ k (cornerHigh z) ↔ T.CurveConnected g z)
    (z r : LatticeHalfEdge) (hl : CornerEligible18 g k (cornerLow z))
    (hi : cornerHigh z = cornerLow r ∨ cornerHigh z = cornerHigh r)
    (hr : T.CurveConnected g r) :
    T.CurveConnected g z := by
  have e := (corner_eligibility_step T g k hk r).1 hr
  have hh : CornerEligible18 g k (cornerHigh z) := by
    rcases hi with i | i <;> rw [i]
    · exact e.1
    · exact e.2
  exact Classical.byContradiction fun h => ((corner_eligibility_step T g k hk z).2 h).mp hh hl

/-- If the low end of a side is not eligible, then the high end is. -/
private theorem high_of_not_low (T : Configuration) (g : LatticeHalfEdge) (k : Cell → Fin 2)
    (hk : ∀ z : LatticeHalfEdge, k (cornerLow z) ≠ k (cornerHigh z) ↔ T.CurveConnected g z)
    (z : LatticeHalfEdge) (h : ¬ CornerEligible18 g k (cornerLow z)) : CornerEligible18 g k (cornerHigh z) :=
  ((corner_eligibility_step T g k hk z).2 fun c => h ((corner_eligibility_step T g k hk z).1 c).1).mpr h

/-! ## Horizontal links and their upper corners -/

/-- y is the neighbour of x in the horizontal direction m. -/
private def Beside (m : Side) (x y : Cell) : Prop :=
  (m = Side.east ∧ y = (x.1 + 1, x.2)) ∨ (m = Side.west ∧ y = (x.1 - 1, x.2))

private theorem beside_above {m : Side} {x y : Cell} (h : Beside m x y) : Beside m (above18 x) (above18 y) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact Or.inl ⟨e, rfl⟩
  · exact Or.inr ⟨e, rfl⟩

section links
variable {σ : SymbolField} {k : Cell → Fin 2}
  (hk : ∀ z : LatticeHalfEdge, k (cornerLow z) ≠ k (cornerHigh z) ↔ (tiling σ).CurveConnected axisEdge z)
  {m : Side} {x y : Cell} (h : Beside m x y)
include hk h

/-- If the lower end of the link x-y is eligible, a use at its upper end forces the link. -/
private theorem upper_use (hl : CornerEligible18 axisEdge k (cornerLow ⟨x,m⟩)) (hu : UpperUse18 σ x y m) :
    OnGamma σ ⟨x,m⟩ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu with g | g | g
  · exact upper_corner_forces_side _ _ k hk _ _ hl (Or.inl (by simp [cornerLow, cornerHigh, above18])) g
  · exact upper_corner_forces_side _ _ k hk _ _ hl (Or.inr (by simp [cornerHigh])) g
  · exact upper_corner_forces_side _ _ k hk _ _ hl (Or.inl (by simp [cornerLow, cornerHigh])) g
  · exact upper_corner_forces_side _ _ k hk _ _ hl (Or.inl (by simp [cornerLow, cornerHigh, above18])) g
  · exact upper_corner_forces_side _ _ k hk _ _ hl (Or.inl (by simp [cornerLow, cornerHigh])) g
  · exact upper_corner_forces_side _ _ k hk _ _ hl (Or.inr (by simp [cornerHigh])) g

/-- If the link x-y is used, a north side of a cell above x or y forces the link one row higher. -/
private theorem next_row (hx : OnGamma σ ⟨x,m⟩)
    (hu : OnGamma σ ⟨above18 x,Side.north⟩ ∨ OnGamma σ ⟨above18 y,Side.north⟩) : OnGamma σ ⟨above18 x,m⟩ := by
  refine upper_use hk (beside_above h) ?_ (Or.inr hu)
  have e := ((corner_eligibility_step _ _ k hk _).1 hx).2
  have c : cornerLow ⟨above18 x,m⟩ = cornerHigh ⟨x,m⟩ := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [cornerLow, cornerHigh, above18]
  rw [c]
  exact e

end links

private theorem beside_UV (b : Rotor) : Beside (pairSide b) cellU18 (cellV18 b) := by
  cases b
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

private theorem beside_VJ (b : Rotor) : Beside (pairSide b) (cellV18 b) (cellJ18 b) := by
  cases b
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- Some cell lies next to J in the direction m. -/
private theorem beside_J (b : Rotor) : ∃ y, Beside (pairSide b) (cellJ18 b) y := by
  cases b
  · exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩

/-! ## Eligible lower ends in row one, on an arbitrary lap -/

section lower
variable (t : Nat) (b : Rotor) {k : Cell → Fin 2}
  (hk : ∀ z : LatticeHalfEdge, k (cornerLow z) ≠ k (cornerHigh z) ↔
    (tiling (lapIter t Parity.blank)).CurveConnected axisEdge z)
include hk

/-- A use of O-X makes the lower end of U-V eligible. -/
private theorem lower_U (h : OnGamma (lapIter t Parity.blank) ⟨pairCell b,(pairSide b).opposite⟩) :
    CornerEligible18 axisEdge k (cornerLow ⟨cellU18,pairSide b⟩) := by
  have e : cross ⟨(0,0),pairSide b⟩ = ⟨pairCell b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e] at h
  have g := ((corner_eligibility_step _ _ k hk _).1 ((onGamma_cross _ _).mp h)).2
  cases b <;> exact g

/-- If the lap does not cross row zero at X, the lower end of V-J is eligible. -/
private theorem lower_V (h : ¬ OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩) :
    CornerEligible18 axisEdge k (cornerLow ⟨cellV18 b,pairSide b⟩) := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  cases b
  · have ne : a ≠ -1 := fun e => h ((hc (-1)).mpr (Or.inr e.symm))
    refine high_of_not_low _ _ k hk ⟨(-2,0),Side.east⟩ fun g => ?_
    have w := (corner_eligibility_iff _ axisEdge a ha hc k hk (-2) (by decide) (by decide)).2.mp g
    unfold EastOK at w
    omega
  · have ne : a ≠ 1 := fun e => h ((hc 1).mpr (Or.inr e.symm))
    refine high_of_not_low _ _ k hk ⟨(2,0),Side.west⟩ fun g => ?_
    have w := (corner_eligibility_iff _ axisEdge a ha hc k hk 2 (by decide) (by decide)).1.mp g
    unfold WestOK at w
    omega

/-- If the lap crosses row zero at X, the lower end of the outward side of J is eligible. -/
private theorem lower_J (h : OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩) :
    CornerEligible18 axisEdge k (cornerLow ⟨cellJ18 b,pairSide b⟩) := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  cases b
  · have e : a = -1 := by have := (hc (-1)).mp h; omega
    refine high_of_not_low _ _ k hk ⟨(-2,0),Side.west⟩ fun g => ?_
    have w := (corner_eligibility_iff _ axisEdge a ha hc k hk (-2) (by decide) (by decide)).1.mp g
    unfold WestOK at w
    omega
  · have e : a = 1 := by have := (hc 1).mp h; omega
    refine high_of_not_low _ _ k hk ⟨(2,0),Side.east⟩ fun g => ?_
    have w := (corner_eligibility_iff _ axisEdge a ha hc k hk 2 (by decide) (by decide)).2.mp g
    unfold EastOK at w
    omega

end lower

/-- A lap with a reflected loop has no use at the upper end of a link in row one. -/
private theorem loop_silent {c : Rotor} {t : Nat} (h : Loop18 c t) {x y : Cell} (hx : x.2 = 1) (hy : y.2 = 1) (m : Side) :
    ¬ UpperUse18 (lapIter t Parity.blank) x y m := by
  have hl : WestLoopAt t ∨ EastLoopAt t := by
    cases c
    · exact Or.inl h
    · exact Or.inr h
  have z : ∀ w : Cell, 1 ≤ w.2 → ∀ s, ¬ OnGamma (lapIter t Parity.blank) ⟨w,s⟩ := fun w hw =>
    (visitCount_zero_iff _ _).mp (reflected_loop_above_zero t hl w hw)
  rintro (g | g | g)
  · exact z _ (by show 1 ≤ x.2 + 1; omega) _ g
  · exact z _ (by omega) _ g
  · exact z _ (by omega) _ g

/-! ## The restrictions at the upper corners -/

/-- **The upper corners by offsets.** A use at the upper end of U-V forces U-V except at the offsets 10 and 11, and a use at the
upper end of V-J forces V-J except at E. If one of these links is used, a north side of row two at its two columns forces the
link above it. At E a use of the outward side of J₂ forces the outward side of J. -/
theorem f1_upper_corner_restrictions (u v : Nat) (b : Rotor) (p : Nat)
    (hc : CommonClock18 u v b p) (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots) :
    ∀ k, k < 18 →
      let σ := lapIter (lap18 u p k) Parity.blank
      let m := pairSide b
      let U := cellU18
      let V := cellV18 b
      let J := cellJ18 b
      (UpperUse18 σ U V m → OnGamma σ ⟨U,m⟩ ∨ k = 10 ∨ k = 11) ∧
      (UpperUse18 σ V J m → OnGamma σ ⟨V,m⟩ ∨ k = E) ∧
      (OnGamma σ ⟨U,m⟩ → (OnGamma σ ⟨above18 U,Side.north⟩ ∨ OnGamma σ ⟨above18 V,Side.north⟩) → OnGamma σ ⟨above18 U,m⟩) ∧
      (OnGamma σ ⟨V,m⟩ → (OnGamma σ ⟨above18 V,Side.north⟩ ∨ OnGamma σ ⟨above18 J,Side.north⟩) → OnGamma σ ⟨above18 V,m⟩) ∧
      (k = E → OnGamma σ ⟨above18 J,m⟩ → OnGamma σ ⟨J,m⟩) := by
  intro k hk σ m U V J
  obtain ⟨-, -, -, c4, -⟩ := hc.2.2.2 k hk
  obtain ⟨-, -, -, -, -, x, act, loops, -⟩ := hl.2 k hk
  obtain ⟨f, hf⟩ := exists_component_corner_potential (tiling σ) axisEdge
  refine ⟨fun g => ?_, fun g => ?_, next_row hf (beside_UV b), next_row hf (beside_VJ b), fun e g => ?_⟩
  · by_cases i : k ∈ [0,1,2,3,4,5,8,9,12,13,16,17]
    · exact Or.inl (upper_use hf (beside_UV b) (lower_U _ b hf (c4.mpr i)) g)
    · refine Or.inr (Classical.byContradiction fun n => ?_)
      have q : k ≠ E ∧ k ∉ slots := by
        rcases hl.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at i ⊢ <;> omega
      rcases loops q.1 (fun a => (act.mp a).elim q.2 n) with l | l <;> exact loop_silent l rfl rfl _ g
  · by_cases e : k = E
    · exact Or.inr e
    · refine Or.inl (upper_use hf (beside_VJ b) (lower_V _ b hf fun s => ?_) g)
      exact e (x.mp ⟨s, fun l => loop_silent l rfl rfl _ g⟩)
  · obtain ⟨y, hy⟩ := beside_J b
    exact upper_use hf hy (lower_J _ b hf (x.mpr e).1) (Or.inl g)

/-- **Bounds for the link U₂-V₂.** It can be used only at the offsets of U-V and at 10 and 11. -/
theorem f1_row_two_A (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots) :
    let hit := 0 < visitCount (lapIter (lap18 u p E) Parity.blank) (cellV18 b)
    ∀ k, k < 18 →
      OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨above18 cellU18,pairSide b⟩ →
        F1UVOffsets18 E hit k ∨ k = 10 ∨ k = 11 := by
  intro hit k hk g
  exact ((f1_upper_corner_restrictions u v b p hc E slots hl k hk).1 (Or.inl g)).imp_left
    (f1_uv_offsets u v hu hv huv h18 h b p hb hc hz E slots hl k hk).mp

/-- **Bounds for the link V₂-J₂.** For w = 4 it can be used only at the offsets of V-J and at E. -/
theorem f1_row_two_B (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots) :
    let hit := 0 < visitCount (lapIter (lap18 u p E) Parity.blank) (cellV18 b)
    ∀ k, k < 18 →
      OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨above18 (cellV18 b),pairSide b⟩ →
        F1VJOffsets18 E hit k ∨ k = E := by
  intro hit k hk g
  exact ((f1_upper_corner_restrictions u v b p hc E slots hl k hk).2.1 (Or.inl g)).imp_left
    (f1_w_four_links u v hu hv huv h18 h b p hb hc hz hw E slots hl k hk).2.mp

/-! ## The south sides of row two -/

/-- The south side of the cell above x is the north side of x. -/
private theorem south_of_above (σ : SymbolField) (x : Cell) :
    OnGamma σ ⟨above18 x,Side.south⟩ ↔ OnGamma σ ⟨x,Side.north⟩ := onGamma_cross σ ⟨x,Side.north⟩

/-- The north side of a cell in terms of the other three: n, s, m, z are the uses of north, south, m and the opposite of m. -/
private theorem four_sides (t : Nat) (x : Cell) (m : Side) :
    ∃ n s i z : Nat, n + s = i + z ∧ n ≤ 1 ∧ s ≤ 1 ∧ i ≤ 1 ∧ z ≤ 1 ∧
      (n = 1 ↔ OnGamma (lapIter t Parity.blank) ⟨x,Side.north⟩) ∧ (s = 1 ↔ OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩) ∧
      (i = 1 ↔ OnGamma (lapIter t Parity.blank) ⟨x,m⟩) ∧ (z = 1 ↔ OnGamma (lapIter t Parity.blank) ⟨x,m.opposite⟩) :=
  ⟨_, _, _, _, (ind_ns t 0 x).trans (ind_opp t 0 x m).symm, ind_le_one t 0 _, ind_le_one t 0 _, ind_le_one t 0 _,
    ind_le_one t 0 _, ind_one_iff t 0 _, ind_one_iff t 0 _, ind_one_iff t 0 _, ind_one_iff t 0 _⟩

/-- For q = 4 the link U-Z is used at all four possible offsets. -/
private theorem uz_full {u v p : Nat} {b : Rotor} {E : Nat} {slots : List Nat} (h18 : v = u + 18)
    (hl : F1LinksAt u p b E slots) (hq : q18 u v b = 4) (k : Nat) (hk : k < 18) :
    OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellU18,(pairSide b).opposite⟩ ↔ k ∈ [0,3,10,11] := by
  refine ⟨(hl.2 k hk).2.2.2.2.1, fun i => (ind_one_iff (lap18 u p k) 0 _).mp ?_⟩
  have full := slotSum_saturated (fun k => ind (lap18 u p k) 0 ⟨cellU18,(pairSide b).opposite⟩)
    (fun k => if k ∈ [0,3,10,11] then 1 else 0) 18 (fun j hj => ?_)
    (Nat.le_of_eq ((show _ = 4 by decide).trans (hq.symm.trans (edgeWeight_slots u v p h18 _)))) k hk
  · exact full.trans (ite_eq_left i)
  · by_cases o : OnGamma (lapIter (lap18 u p j) Parity.blank) ⟨cellU18,(pairSide b).opposite⟩
    · show _ ≤ if j ∈ [0,3,10,11] then 1 else 0
      rw [ite_eq_left ((hl.2 j hj).2.2.2.2.1 o)]
      exact ind_le_one _ 0 _
    · exact Nat.le_trans (Nat.le_of_eq ((ind_zero_iff (lap18 u p j) 0 _).mpr o)) (Nat.zero_le _)

/-- The two lists of the links at V cover the south uses of V and the visited exceptional offset, which is no south use. -/
private theorem lists_cover {E : Nat} {slots : List Nat} (tab : F1Table18 E slots) (hit : Prop) (k : Nat) :
    (F1UVOffsets18 E hit k ∨ F1VJOffsets18 E hit k ↔ k ∈ slots ∨ (k = E ∧ hit)) ∧ (k ∈ slots → k ≠ E) := by
  unfold F1UVOffsets18 F1VJOffsets18
  rcases tab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases h : hit <;> simp [h] <;> omega

/-- With a double visit to J, the north and the inward side of J are used on the same laps, and the outward side only on these. -/
private theorem J_double (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2) :
    ∀ j, u ≤ j → j < v →
      (OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,Side.north⟩ ↔ OnGamma (lapIter j Parity.blank) ⟨cellV18 b,pairSide b⟩) ∧
      (OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,pairSide b⟩ → OnGamma (lapIter j Parity.blank) ⟨cellV18 b,pairSide b⟩) := by
  obtain ⟨_, _, L, a, d, n, f, -, -, -, -, -, -, order⟩ := f1_w_four_profile u v hu hv huv h18 h b p hb hc hz hw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, uses⟩ := order
  obtain ⟨t, t1, t2, dbl⟩ := hd
  have e : n = L := ((uses t t1 t2).2.2.2.2.1.mp dbl).2
  intro j j1 j2
  obtain ⟨inward, north, -, outward, -⟩ := uses j j1 j2
  have c : cross ⟨cellV18 b,pairSide b⟩ = ⟨cellJ18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← c, onGamma_cross] at inward
  rw [inward, north, outward, e]
  exact ⟨Iff.rfl, fun g => Or.inr (Or.inr (Or.inl g))⟩

/-- **The south sides of row two for w = 4.** All south uses of V₂, those of U₂ if also q = 4, and those of J₂ if J has a double
visit in [u, v). -/
theorem f1_row_two_south (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots) :
    let hit := 0 < visitCount (lapIter (lap18 u p E) Parity.blank) (cellV18 b)
    ∀ k, k < 18 →
      let σ := lapIter (lap18 u p k) Parity.blank
      (q18 u v b = 4 →
        (OnGamma σ ⟨above18 cellU18,Side.south⟩ ↔ F1UVOffsets18 E hit k ∨ k = 10 ∨ k = 11)) ∧
      (OnGamma σ ⟨above18 (cellV18 b),Side.south⟩ ↔
        (F1UVOffsets18 E hit k ∧ F1VJOffsets18 E hit k) ∨ (k = E ∧ hit)) ∧
      ((∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2) →
        (OnGamma σ ⟨above18 (cellJ18 b),Side.south⟩ ↔ F1VJOffsets18 E hit k)) := by
  intro hit k hk σ
  obtain ⟨uv, vj⟩ := f1_w_four_links u v hu hv huv h18 h b p hb hc hz hw E slots hl k hk
  obtain ⟨sU, sV, -⟩ := hl.2 k hk
  refine ⟨fun hq => (south_of_above σ _).trans ?_, (south_of_above σ _).trans ?_, fun hd => (south_of_above σ _).trans ?_⟩
  · have full := uz_full h18 hl hq k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at full
    obtain ⟨n, s, i, z, sum, n1, s1, i1, z1, en, es, ei, ez⟩ := four_sides (lap18 u p k) cellU18 (pairSide b)
    refine en.symm.trans ?_
    replace es := es.trans sU
    replace ez := ez.trans full
    replace ei := ei.trans uv
    by_cases g : F1UVOffsets18 E hit k
    · have := ei.mpr g
      exact ⟨fun _ => Or.inl g, fun _ => by omega⟩
    · have : i ≠ 1 := fun e => g (ei.mp e)
      exact ⟨fun _ => Or.inr (by omega), fun o => by have := o.resolve_left g; omega⟩
  · obtain ⟨n, s, i, z, sum, n1, s1, i1, z1, en, es, ei, ez⟩ := four_sides (lap18 u p k) (cellV18 b) (pairSide b)
    refine en.symm.trans ?_
    have c : cross ⟨cellU18,pairSide b⟩ = ⟨cellV18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
    rw [← c, onGamma_cross] at ez
    replace es := es.trans sV
    replace ez := ez.trans uv
    replace ei := ei.trans vj
    obtain ⟨cover, apart⟩ := lists_cover hl.1 hit k
    by_cases gE : k = E ∧ hit
    · have s0 : s ≠ 1 := fun e => apart (es.mp e) gE.1
      have one : i = 1 ∨ z = 1 := (cover.mpr (Or.inr gE)).symm.imp ei.mpr ez.mpr
      exact ⟨fun _ => Or.inr gE, fun _ => by omega⟩
    · have on : i = 1 ∨ z = 1 ↔ s = 1 := by
        rw [ei, ez, es]
        exact Or.comm.trans (cover.trans ⟨fun o => o.resolve_right gE, Or.inl⟩)
      refine ⟨fun e => Or.inl ⟨ez.mp (by omega), ei.mp (by omega)⟩, fun o => ?_⟩
      obtain ⟨g1, g2⟩ := o.resolve_right gE
      have := ez.mpr g1
      have := ei.mpr g2
      omega
  · have w := (lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.1 k hk
    exact (J_double u v hu hv huv h18 h b p hb hc hz hw hd _ w.1 w.2.1).1.trans vj

/-! ## The pattern with E = 0 and no visit to V at E -/

/-- **Row two for E = 0 without a visit to V at E**, for w = 4, q = 4 and a double visit to J. The horizontal statements are bounds
only. At the offset 0 the outward side of J₂ is not used. The use of V₂-J₂ there is left open. -/
theorem f1_row_two_pattern_II (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2) :
    ∀ k, k < 18 →
      let σ := lapIter (lap18 u p k) Parity.blank
      (OnGamma σ ⟨above18 cellU18,pairSide b⟩ → k ∈ [2,3,8,9,10,11]) ∧
      (OnGamma σ ⟨above18 (cellV18 b),pairSide b⟩ → k ∈ [0,2,3,16,17]) ∧
      (OnGamma σ ⟨above18 cellU18,Side.south⟩ ↔ k ∈ [2,3,8,9,10,11]) ∧
      (OnGamma σ ⟨above18 (cellV18 b),Side.south⟩ ↔ k ∈ [2,3]) ∧
      (OnGamma σ ⟨above18 (cellJ18 b),Side.south⟩ ↔ k ∈ [2,3,16,17]) ∧
      (k = 0 → ¬ OnGamma σ ⟨above18 (cellJ18 b),pairSide b⟩) := by
  intro k hk σ
  have A := f1_row_two_A u v hu hv huv h18 h b p hb hc hz 0 slots hl k hk
  have B := f1_row_two_B u v hu hv huv h18 h b p hb hc hz hw 0 slots hl k hk
  obtain ⟨sU, sV, sJ⟩ := f1_row_two_south u v hu hv huv h18 h b p hb hc hz hw 0 slots hl k hk
  have vj := (f1_w_four_links u v hu hv huv h18 h b p hb hc hz hw 0 slots hl k hk).2
  have miss : ¬ 0 < visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) := by omega
  have eU : F1UVOffsets18 0 (0 < visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b)) k ↔ k ∈ [2,3,8,9] := by
    unfold F1UVOffsets18
    simp [miss]
  have eJ : F1VJOffsets18 0 (0 < visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b)) k ↔ k ∈ [2,3,16,17] := by
    unfold F1VJOffsets18
    simp [miss]
  refine ⟨fun g => ?_, fun g => ?_, (sU hq).trans ?_, sV.trans ?_, (sJ hd).trans eJ, fun e g => ?_⟩
  · have := A g
    rw [eU] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    omega
  · have := B g
    rw [eJ] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    omega
  · rw [eU]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · rw [eU, eJ]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · have w := (lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.1 k hk
    have o := (f1_upper_corner_restrictions u v b p hc 0 slots hl k hk).2.2.2.2 e g
    have i := eJ.mp (vj.mp ((J_double u v hu hv huv h18 h b p hb hc hz hw hd _ w.1 w.2.1).2 o))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at i
    omega

end TurmiteLean.Highways.PlateauEighteenLap
