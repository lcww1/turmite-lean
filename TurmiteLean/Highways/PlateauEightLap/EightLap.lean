import TurmiteLean.Highways.PlateauRowZero.CornerStrip
import TurmiteLean.Highways.PlateauRowZero.ModuloEight
import TurmiteLean.Highways.PlateauSixLap.SixLap

/-!
# Exclusion of separation eight and the ten-lap lower bound

For odd returns u < v of the blank history with `BlankReturnDataEq u v`:

* `reflected_loop_no_north`: for any reflection-invariant symbol field, if the origin tile and the tile of one row
  neighbour pair their sides through south, the distinguished curve is an eight-port loop around that corner of the
  mirror line, and it uses no north side of row zero.
* `eight_lap_extremes`: if v = u + 8, the marked columns (`EightMarked`: column 0 and the even columns with eight visits)
  have a least member a ≤ -2 and a greatest member b ≥ 2. The columns a - 1 and b + 1 have north weight 2 and outward
  weight 0; on each of the eight laps the north sides at a and b are used, and the one odd south crossing lies in
  [a - 1, b + 1].
* `eight_lap_exclusion`: hence v ≠ u + 8, by the finite strip applied to each lap.
* `gap_ten`: with the earlier bound u + 8 ≤ v and parity, u + 10 ≤ v.

**Scope.** Necessary conditions on a pair of returns with equal data. Nothing is said about the existence of such a pair,
about sharpness of the bound, or about injectivity. No stage is evaluated. The separation v - u is not the offset ρ of
the first single pass; ρ enters only through 3 ≤ ρ, which puts v = u + 8 inside the range v ≤ u + ρ + 6 of
`mask_weights`.

**Route.** `row_cases` and `even_column` give the weights of row zero over the eight laps. At an odd column whose outward
weight vanishes every visit is single, so its visits run through consecutive symbols; `high_count` counts those made at
the symbols 2 and 3, and the inward weight, 4 or 8, splits equally between north and south. A north side used on all
eight laps exists at a marked nonzero column, or at the origin when no other column is marked; it is still used at v
because the two tilings agree. If an extreme were 0, the neighbouring end column would have a visit at the symbol 0 (on
the west) or 2 (on the east), and the loop of `reflected_loop_no_north` would close at that lap or at the next one,
which may be v itself. The package is proved without the strip lemma. Only per-lap facts and `gap_eight` are taken from
`PlateauSixLap`; neither its standing hypotheses nor its six-lap weights are used.
-/

namespace TurmiteLean.Highways.PlateauEightLap
open TurmiteLean.Parity PlateauFirstContact PlateauSeparation PlateauSixLap PlateauRowZero

/-- The marked columns of row zero: column 0, and every even column whose cell is visited eight times over [u, v). -/
def EightMarked (u v : Nat) (i : Int) : Prop :=
  i = 0 ∨ (i % 2 = 0 ∧ visitTotal u v (i,0) = 8)

/-! ## The reflected loop -/

/-- A set of ports containing the axis port and closed under both matchings contains the distinguished curve. -/
private theorem onGamma_subset (σ : SymbolField) (l : List LatticeHalfEdge) (h0 : axisEdge ∈ l)
    (hc : ∀ p, p ∈ l → cross p ∈ l) (hi : ∀ p, p ∈ l → (tiling σ).internal p ∈ l) :
    ∀ p, OnGamma σ p → p ∈ l := by
  intro p hp
  induction hp with
  | refl => exact h0
  | segment _ ih => exact hc _ ih
  | repairing _ ih => exact hi _ ih

/-- The eight ports of the loop through the origin and the column -1. -/
private def westLoop : List LatticeHalfEdge :=
  [⟨(0,0),.south⟩, ⟨(0,0),.west⟩, ⟨(-1,0),.east⟩, ⟨(-1,0),.south⟩,
   ⟨(-1,-1),.north⟩, ⟨(-1,-1),.east⟩, ⟨(0,-1),.west⟩, ⟨(0,-1),.north⟩]

/-- The eight ports of the loop through the origin and the column 1. -/
private def eastLoop : List LatticeHalfEdge :=
  [⟨(0,0),.south⟩, ⟨(0,0),.east⟩, ⟨(1,0),.west⟩, ⟨(1,0),.south⟩,
   ⟨(1,-1),.north⟩, ⟨(1,-1),.west⟩, ⟨(0,-1),.east⟩, ⟨(0,-1),.north⟩]

private theorem tile_neSw : ∀ T : Tile, T.mate Side.south = Side.west ∨ T.mate Side.west = Side.south → T = .neSw := by
  intro T; cases T <;> decide

private theorem tile_nwSe : ∀ T : Tile, T.mate Side.south = Side.east ∨ T.mate Side.east = Side.south → T = .nwSe := by
  intro T; cases T <;> decide

/-- **The reflected loop.** Let the origin pair south with west and (-1, 0) pair east with south, or let the origin pair
south with east and (1, 0) pair west with south. By reflection the two cells below row zero carry the switched tiles, so
the distinguished curve closes after eight ports, none of them a north side of row zero. -/
theorem reflected_loop_no_north (σ : SymbolField) (hr : ReflInvariant σ)
    (hloop : ((tiling σ (0,0)).mate Side.south = Side.west ∧
              (tiling σ (-1,0)).mate Side.east = Side.south) ∨
             ((tiling σ (0,0)).mate Side.south = Side.east ∧
              (tiling σ (1,0)).mate Side.west = Side.south)) :
    ∀ i : Int, ¬ OnGamma σ ⟨(i,0),Side.north⟩ := by
  intro i hg
  have r0 : tiling σ (0,-1) = (tiling σ (0,0)).switch := tiling_reflect hr (0,0)
  rcases hloop with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have t0 := tile_neSw _ (Or.inl h0)
    have t1 := tile_nwSe _ (Or.inr h1)
    have r1 : tiling σ (-1,-1) = (tiling σ (-1,0)).switch := tiling_reflect hr (-1,0)
    rw [t0] at r0
    rw [t1] at r1
    have hm := onGamma_subset σ westLoop (by decide) (by decide) (by
      intro p hp
      simp only [westLoop, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Configuration.internal, t0, t1, r0, r1, Tile.switch, Tile.mate] <;> decide) _ hg
    have noNorth : ∀ p, p ∈ westLoop → p.side = Side.north → p.cell.2 ≠ 0 := by decide
    exact noNorth _ hm rfl rfl
  · have t0 := tile_nwSe _ (Or.inl h0)
    have t1 := tile_neSw _ (Or.inr h1)
    have r1 : tiling σ (1,-1) = (tiling σ (1,0)).switch := tiling_reflect hr (1,0)
    rw [t0] at r0
    rw [t1] at r1
    have hm := onGamma_subset σ eastLoop (by decide) (by decide) (by
      intro p hp
      simp only [eastLoop, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Configuration.internal, t0, t1, r0, r1, Tile.switch, Tile.mate] <;> decide) _ hg
    have noNorth : ∀ p, p ∈ eastLoop → p.side = Side.north → p.cell.2 ≠ 0 := by decide
    exact noNorth _ hm rfl rfl

/-! ## Tiles read from visit totals -/

private theorem rotor_low (a : Symbol) (h : a.val < 2) : rotorOf a = .left := by
  unfold rotorOf; simp [h]

private theorem rotor_high (a : Symbol) (h : 2 ≤ a.val) : rotorOf a = .right := by
  unfold rotorOf; simp [Nat.not_lt.mpr h]

private theorem colour_even (i : Int) (hi : i % 2 = 0) : oddColour (i,0) = false := by
  unfold oddColour; simp [hi]

private theorem colour_odd (i : Int) (hi : i % 2 = 1) : oddColour (i,0) = true := by
  unfold oddColour; simp [hi]

/-- The tile of a row-zero cell: at an even column it is neSw exactly at the symbols 0 and 1, at an odd column exactly at
2 and 3. The symbol is the visit total modulo four. -/
private theorem row_tile (t : Nat) (i : Int) :
    (i % 2 = 0 → blankVisitTotal t (i,0) % 4 < 2 → tiling (lapIter t Parity.blank) (i,0) = .neSw) ∧
    (i % 2 = 0 → 2 ≤ blankVisitTotal t (i,0) % 4 → tiling (lapIter t Parity.blank) (i,0) = .nwSe) ∧
    (i % 2 = 1 → blankVisitTotal t (i,0) % 4 < 2 → tiling (lapIter t Parity.blank) (i,0) = .nwSe) ∧
    (i % 2 = 1 → 2 ≤ blankVisitTotal t (i,0) % 4 → tiling (lapIter t Parity.blank) (i,0) = .neSw) := by
  rw [← blank_symbol_val_eq_visitTotal_mod_four t (i,0)]
  refine ⟨fun hi h => ?_, fun hi h => ?_, fun hi h => ?_, fun hi h => ?_⟩
  · rw [tiling_apply, colour_even i hi, rotor_low _ h]; rfl
  · rw [tiling_apply, colour_even i hi, rotor_high _ h]; rfl
  · rw [tiling_apply, colour_odd i hi, rotor_low _ h]; rfl
  · rw [tiling_apply, colour_odd i hi, rotor_high _ h]; rfl

private theorem ind_neSw (u k : Nat) (x : Cell) (h : tiling (lapIter (u+k) Parity.blank) x = .neSw) :
    ind u k ⟨x,Side.north⟩ = ind u k ⟨x,Side.east⟩ ∧ ind u k ⟨x,Side.south⟩ = ind u k ⟨x,Side.west⟩ := by
  have e := gammaIndicator_mate (lapIter (u+k) Parity.blank) x Side.east
  have w := gammaIndicator_mate (lapIter (u+k) Parity.blank) x Side.west
  rw [h] at e w
  exact ⟨e, w⟩

private theorem ind_nwSe (u k : Nat) (x : Cell) (h : tiling (lapIter (u+k) Parity.blank) x = .nwSe) :
    ind u k ⟨x,Side.north⟩ = ind u k ⟨x,Side.west⟩ ∧ ind u k ⟨x,Side.south⟩ = ind u k ⟨x,Side.east⟩ := by
  have e := gammaIndicator_mate (lapIter (u+k) Parity.blank) x Side.east
  have w := gammaIndicator_mate (lapIter (u+k) Parity.blank) x Side.west
  rw [h] at e w
  exact ⟨w, e⟩

/-! ## Sums of indicators and runs of single visits -/

private theorem total_step (u k : Nat) (x : Cell) :
    blankVisitTotal (u + (k + 1)) x = blankVisitTotal (u + k) x + vis u k x :=
  Parity.blankVisitTotal_succ (u + k) x

private theorem indSum_succ (u : Nat) (p : LatticeHalfEdge) (n : Nat) :
    indSum u p (n + 1) = indSum u p n + ind u n p := rfl

private theorem indSum_le_length (u : Nat) (p : LatticeHalfEdge) : ∀ n, indSum u p n ≤ n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [indSum_succ]
    have := ind_le_one u n p
    omega

private theorem ind_le_indSum (u : Nat) (p : LatticeHalfEdge) (n k : Nat) (hk : k < n) : ind u k p ≤ indSum u p n := by
  by_cases h : indSum u p n = 0
  · rw [indSum_zero_terms u p n h k hk]; exact Nat.zero_le _
  · have := ind_le_one u k p
    omega

/-- A side used on as many laps as there are is used on each of them. -/
private theorem ind_of_full (u : Nat) (p : LatticeHalfEdge) :
    ∀ n, indSum u p n = n → ∀ k, k < n → ind u k p = 1 := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro hs k hk
    rw [indSum_succ] at hs
    have h1 := ind_le_one u n p
    have h2 := indSum_le_length u p n
    rcases (show k < n ∨ k = n by omega) with hk' | rfl
    · exact ih (by omega) k hk'
    · omega

/-- If exactly one of two sides is used on each lap, their weights add up to the number of laps. -/
private theorem indSum_complement (u : Nat) (p q : LatticeHalfEdge) :
    ∀ n, (∀ k, k < n → ind u k p + ind u k q = 1) → indSum u p n + indSum u q n = n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have h1 := ih fun k hk => h k (by omega)
    have h2 := h n (by omega)
    rw [indSum_succ, indSum_succ]
    omega

/-- The number of integers in [0, n) congruent to 2 or 3 modulo four. -/
private def highBelow (n : Nat) : Nat := 2 * (n / 4) + (n % 4 - 2)

/-- Let every visit to x be single and use p, and let q be used exactly at the visits whose pre-visit symbol is 2 or 3.
Then the weight of q counts the high symbols in the run of consecutive symbols traversed. -/
private theorem high_count (u : Nat) (x : Cell) (p q : LatticeHalfEdge) (m : Nat)
    (hvis : ∀ k, k < m → vis u k x = ind u k p)
    (hlow : ∀ k, k < m → blankVisitTotal (u+k) x % 4 < 2 → ind u k q = 0)
    (hhigh : ∀ k, k < m → 2 ≤ blankVisitTotal (u+k) x % 4 → ind u k q = ind u k p) :
    ∀ n, n ≤ m → blankVisitTotal (u+n) x = blankVisitTotal u x + indSum u p n ∧
      indSum u q n + highBelow (blankVisitTotal u x) = highBelow (blankVisitTotal (u+n) x) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨rfl, Nat.zero_add _⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hs := total_step u n x
    have hv := hvis n (by omega)
    have hl := hlow n (by omega)
    have hh := hhigh n (by omega)
    have h3 := ind_le_one u n p
    rw [indSum_succ, indSum_succ]
    refine ⟨by omega, ?_⟩
    rw [hs, hv]
    unfold highBelow at h2 ⊢
    by_cases hc : blankVisitTotal (u+n) x % 4 < 2
    · have := hl hc
      omega
    · have := hh (by omega)
      omega

/-- Over at least four single visits every symbol j occurs as a pre-visit symbol. -/
private theorem exists_visit_at (u : Nat) (x : Cell) (p : LatticeHalfEdge) (m j : Nat) (hj : j < 4)
    (hvis : ∀ k, k < m → vis u k x = ind u k p) (h4 : 4 ≤ indSum u p m) :
    ∃ k, k < m ∧ ind u k p = 1 ∧ blankVisitTotal (u+k) x % 4 = j := by
  apply Classical.byContradiction
  intro hno
  have key : ∀ n, n ≤ m → blankVisitTotal (u+n) x = blankVisitTotal u x + indSum u p n ∧
      indSum u p n ≤ (j + 4 - blankVisitTotal u x % 4) % 4 := by
    intro n
    induction n with
    | zero => intro _; exact ⟨rfl, Nat.zero_le _⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hs := total_step u n x
      have hv := hvis n (by omega)
      have h3 := ind_le_one u n p
      rw [indSum_succ]
      refine ⟨by omega, ?_⟩
      by_cases hi : ind u n p = 1
      · have hne : blankVisitTotal (u+n) x % 4 ≠ j := fun e => hno ⟨n, by omega, hi, e⟩
        omega
      · omega
  have := (key m (Nat.le_refl _)).2
  omega

/-! ## Row-zero weights over the eight laps -/

private theorem weight_eq (u : Nat) (p : LatticeHalfEdge) : edgeWeight u (u+8) p = indSum u p 8 := by
  rw [edgeWeight_eq u (u+8) (by omega), Nat.add_sub_cancel_left]

private theorem weight_le (u : Nat) (p : LatticeHalfEdge) : edgeWeight u (u+8) p ≤ 8 := by
  rw [weight_eq]; exact indSum_le_length u p 8

private theorem weight_ns_ew (u : Nat) (x : Cell) :
    edgeWeight u (u+8) ⟨x,Side.north⟩ + edgeWeight u (u+8) ⟨x,Side.south⟩ =
      edgeWeight u (u+8) ⟨x,Side.east⟩ + edgeWeight u (u+8) ⟨x,Side.west⟩ := by
  simp only [weight_eq]; exact indSum_ns_ew u x 8

private theorem weight_shared (u v : Nat) (i : Int) :
    edgeWeight u v ⟨(i-1,0),Side.east⟩ = edgeWeight u v ⟨(i,0),Side.west⟩ := by
  rw [edgeWeight_east_west, Int.sub_add_cancel]

private theorem south_origin (u : Nat) : edgeWeight u (u+8) ⟨(0,0),Side.south⟩ = 8 := by
  rw [weight_eq]
  have := indSum_complement u ⟨(0,0),Side.south⟩ ⟨(2,0),Side.south⟩ 8 fun k _ => by
    rw [origin_south_one u k, even_south_zero u k 2 (by decide) (by decide)]
  rw [indSum_zero u ⟨(2,0),Side.south⟩ 8 fun k _ => even_south_zero u k 2 (by decide) (by decide)] at this
  exact this

section Weights
variable (u : Nat) (hu : u % 2 = 1) (h : BlankReturnDataEq u (u+8))
include hu h

/-- The mask weights apply: the least single-pass offset is at least three. -/
private theorem mask_row (i : Int) (hx : returnMask u (u+8) (i,0)) :
    edgeWeight u (u+8) ⟨(i,0),Side.south⟩ = 0 ∧ edgeWeight u (u+8) ⟨(i,0),Side.north⟩ = 1 ∧
      edgeWeight u (u+8) ⟨(i,0),Side.east⟩ + edgeWeight u (u+8) ⟨(i,0),Side.west⟩ = 1 := by
  have hv : (u+8) % 2 = 1 := by omega
  obtain ⟨ρ, hρ, _⟩ := firstSinglePass_exists u (u+8) hu hv (by omega) h
  have h3 := firstSinglePass_three_le u (u+8) ρ hu hv h hρ
  obtain ⟨hS, hN, hEW⟩ := mask_weights u (u+8) hu hv (by omega) h ρ hρ (by omega) i hx
  exact ⟨hS, hN, by omega⟩

/-- A row-zero cell is off the mask with both horizontal weights divisible by four, or on it with total weight one and no
south use. -/
private theorem row_cases (i : Int) :
    (edgeWeight u (u+8) ⟨(i,0),Side.east⟩ % 4 = 0 ∧ edgeWeight u (u+8) ⟨(i,0),Side.west⟩ % 4 = 0) ∨
    (edgeWeight u (u+8) ⟨(i,0),Side.south⟩ = 0 ∧
      edgeWeight u (u+8) ⟨(i,0),Side.east⟩ + edgeWeight u (u+8) ⟨(i,0),Side.west⟩ = 1) := by
  by_cases hx : returnMask u (u+8) (i,0)
  · obtain ⟨hS, _, hEW⟩ := mask_row u hu h i hx
    exact Or.inr ⟨hS, hEW⟩
  · have := off_mask_four_dvd u (u+8) hu (by omega) (by omega) h i hx
    omega

/-- A nonzero even column is marked, with weights N = 8 and E = W = 4, or has both horizontal weights at most one. -/
private theorem even_column (i : Int) (hi : i % 2 = 0) (h0 : i ≠ 0) :
    (EightMarked u (u+8) i ∧ edgeWeight u (u+8) ⟨(i,0),Side.north⟩ = 8 ∧
      edgeWeight u (u+8) ⟨(i,0),Side.east⟩ = 4 ∧ edgeWeight u (u+8) ⟨(i,0),Side.west⟩ = 4) ∨
    (¬ EightMarked u (u+8) i ∧ edgeWeight u (u+8) ⟨(i,0),Side.east⟩ ≤ 1 ∧
      edgeWeight u (u+8) ⟨(i,0),Side.west⟩ ≤ 1) := by
  have hv : (u+8) % 2 = 1 := by omega
  have hle : u ≤ u+8 := by omega
  have hvt := visitTotal_eq_east_add_west hle (i,0)
  have hS : edgeWeight u (u+8) ⟨(i,0),Side.south⟩ = 0 := by
    rw [weight_eq]; exact indSum_zero u _ 8 fun k _ => even_south_zero u k i hi h0
  have hns := weight_ns_ew u (i,0)
  have hN := weight_le u ⟨(i,0),Side.north⟩
  by_cases hm : visitTotal u (u+8) (i,0) = 8
  · left
    have n1 := countAt_add_edgeWeight hle ⟨(i,0),Side.north⟩
    have w1 := countAt_add_edgeWeight hle ⟨(i,0),Side.west⟩
    have wu := west_count_exact u i hi h0
    have wv := west_count_exact (u+8) i hi h0
    have hW : edgeWeight u (u+8) ⟨(i,0),Side.west⟩ = 4 := by
      split at wu <;> split at wv <;> omega
    exact ⟨Or.inr ⟨hi, hm⟩, by omega, by omega, hW⟩
  · right
    refine ⟨fun hmk => hmk.elim h0 fun e => hm e.2, ?_⟩
    by_cases hx : returnMask u (u+8) (i,0)
    · have := (mask_row u hu h i hx).2.2
      omega
    · have := off_mask_eight_dvd u (u+8) hu hv (by omega) h i hi h0 hx
      omega

/-- At the origin both horizontal weights are at least four. -/
private theorem origin_weights :
    4 ≤ edgeWeight u (u+8) ⟨(0,0),Side.east⟩ ∧ 4 ≤ edgeWeight u (u+8) ⟨(0,0),Side.west⟩ := by
  have hS := south_origin u
  have hE : edgeWeight u (u+8) ⟨(0,0),Side.east⟩ ≠ 0 := by
    intro hz
    rw [weight_eq] at hz
    exact not_mask_origin_side u Side.east Side.west (Or.inr rfl) (fun k => ind_ew u k (0,0))
      fun k hk => indSum_zero_terms u _ 8 hz k (by omega)
  have hW : edgeWeight u (u+8) ⟨(0,0),Side.west⟩ ≠ 0 := by
    intro hz
    rw [weight_eq] at hz
    exact not_mask_origin_side u Side.west Side.east (Or.inl rfl)
      (fun k => by have := ind_ew u k (0,0); omega) fun k hk => indSum_zero_terms u _ 8 hz k (by omega)
  have := row_cases u hu h 0
  omega

/-- A marked column has both horizontal weights at least four. -/
private theorem marked_weights (i : Int) (hm : EightMarked u (u+8) i) :
    4 ≤ edgeWeight u (u+8) ⟨(i,0),Side.east⟩ ∧ 4 ≤ edgeWeight u (u+8) ⟨(i,0),Side.west⟩ := by
  by_cases h0 : i = 0
  · subst h0; exact origin_weights u hu h
  · rcases even_column u hu h i (hm.elim (fun e => absurd e h0) (·.1)) h0 with ⟨_, _, hE, hW⟩ | ⟨hn, _⟩
    · omega
    · exact absurd hm hn

/-! ## The two end columns -/

/-- An odd column with east weight at least four and an unmarked western neighbour: the west weight is 0, and the east
weight splits equally between north and south. -/
private theorem west_end (i : Int) (hi : i % 2 = 1) (hin : 4 ≤ edgeWeight u (u+8) ⟨(i,0),Side.east⟩)
    (hout : edgeWeight u (u+8) ⟨(i,0),Side.west⟩ ≤ 1) :
    edgeWeight u (u+8) ⟨(i,0),Side.west⟩ = 0 ∧
    2 * edgeWeight u (u+8) ⟨(i,0),Side.north⟩ = edgeWeight u (u+8) ⟨(i,0),Side.east⟩ ∧
    2 * edgeWeight u (u+8) ⟨(i,0),Side.south⟩ = edgeWeight u (u+8) ⟨(i,0),Side.east⟩ := by
  have hc := row_cases u hu h i
  have hW : edgeWeight u (u+8) ⟨(i,0),Side.west⟩ = 0 := by omega
  have hle := weight_le u ⟨(i,0),Side.east⟩
  have hns := weight_ns_ew u (i,0)
  have hz : ∀ k, k < 8 → ind u k ⟨(i,0),Side.west⟩ = 0 := indSum_zero_terms u _ 8 (by rw [← weight_eq]; exact hW)
  obtain ⟨t1, t2⟩ := high_count u (i,0) ⟨(i,0),Side.east⟩ ⟨(i,0),Side.north⟩ 8
    (fun k hk => by have := ind_ew u k (i,0); have := hz k hk; omega)
    (fun k hk hl => by rw [(ind_nwSe u k _ ((row_tile (u+k) i).2.2.1 hi hl)).1]; exact hz k hk)
    (fun k _ hh => (ind_neSw u k _ ((row_tile (u+k) i).2.2.2 hi hh)).1) 8 (Nat.le_refl _)
  rw [← weight_eq] at t1 t2
  unfold highBelow at t2
  have hN : 2 * edgeWeight u (u+8) ⟨(i,0),Side.north⟩ = edgeWeight u (u+8) ⟨(i,0),Side.east⟩ := by
    rcases (show edgeWeight u (u+8) ⟨(i,0),Side.east⟩ = 4 ∨ edgeWeight u (u+8) ⟨(i,0),Side.east⟩ = 8 by omega)
      with e | e <;> omega
  exact ⟨hW, hN, by omega⟩

/-- The mirror statement for an odd column with west weight at least four and an unmarked eastern neighbour. -/
private theorem east_end (i : Int) (hi : i % 2 = 1) (hin : 4 ≤ edgeWeight u (u+8) ⟨(i,0),Side.west⟩)
    (hout : edgeWeight u (u+8) ⟨(i,0),Side.east⟩ ≤ 1) :
    edgeWeight u (u+8) ⟨(i,0),Side.east⟩ = 0 ∧
    2 * edgeWeight u (u+8) ⟨(i,0),Side.north⟩ = edgeWeight u (u+8) ⟨(i,0),Side.west⟩ ∧
    2 * edgeWeight u (u+8) ⟨(i,0),Side.south⟩ = edgeWeight u (u+8) ⟨(i,0),Side.west⟩ := by
  have hc := row_cases u hu h i
  have hE : edgeWeight u (u+8) ⟨(i,0),Side.east⟩ = 0 := by omega
  have hle := weight_le u ⟨(i,0),Side.west⟩
  have hns := weight_ns_ew u (i,0)
  have hz : ∀ k, k < 8 → ind u k ⟨(i,0),Side.east⟩ = 0 := indSum_zero_terms u _ 8 (by rw [← weight_eq]; exact hE)
  obtain ⟨t1, t2⟩ := high_count u (i,0) ⟨(i,0),Side.west⟩ ⟨(i,0),Side.south⟩ 8
    (fun k hk => by have := ind_ew u k (i,0); have := hz k hk; omega)
    (fun k hk hl => by rw [(ind_nwSe u k _ ((row_tile (u+k) i).2.2.1 hi hl)).2]; exact hz k hk)
    (fun k _ hh => (ind_neSw u k _ ((row_tile (u+k) i).2.2.2 hi hh)).2) 8 (Nat.le_refl _)
  rw [← weight_eq] at t1 t2
  unfold highBelow at t2
  have hS : 2 * edgeWeight u (u+8) ⟨(i,0),Side.south⟩ = edgeWeight u (u+8) ⟨(i,0),Side.west⟩ := by
    rcases (show edgeWeight u (u+8) ⟨(i,0),Side.west⟩ = 4 ∨ edgeWeight u (u+8) ⟨(i,0),Side.west⟩ = 8 by omega)
      with e | e <;> omega
  exact ⟨hE, by omega, hS⟩

/-! ## The marked columns are bounded -/

/-- Marked columns lie in a bounded interval: a marked nonzero cell has been visited by the return u + 8. -/
private theorem marked_bounded : ∃ B : Nat, ∀ i : Int, EightMarked u (u+8) i → -(B : Int) ≤ i ∧ i ≤ (B : Int) := by
  obtain ⟨l, hl⟩ := exists_visited_list (u+8)
  obtain ⟨B1, h1⟩ := exists_int_bound_on_list l (fun c => c.1)
  obtain ⟨B2, h2⟩ := exists_int_bound_on_list l (fun c => -c.1)
  refine ⟨B1 + B2, fun i hm => ?_⟩
  have hw := (marked_weights u hu h i hm).2
  cases hvis : visitedIter (u+8) Parity.blank emptyVisited (i,0) with
  | false =>
    have hz := (blank_unvisited_counters_zero (u+8) (i,0) hvis .west).1
    rw [← countAt_eq] at hz
    have := countAt_add_edgeWeight (show u ≤ u+8 by omega) ⟨(i,0),Side.west⟩
    omega
  | true =>
    have hmem := (hl (i,0)).mp hvis
    have a : i < (B1 : Int) := h1 _ hmem
    have b : -i < (B2 : Int) := h2 _ hmem
    omega

end Weights

/-- A nonempty set of integers that is bounded above has a greatest member. -/
private theorem exists_greatest (P : Int → Prop) (B : Int) (hB : ∀ i, P i → i ≤ B) (i₀ : Int) (h₀ : P i₀) :
    ∃ b, P b ∧ ∀ i, P i → i ≤ b := by
  have key : ∀ (n : Nat) (j : Int), P j → B - j ≤ (n : Int) → ∃ b, P b ∧ ∀ i, P i → i ≤ b := by
    intro n
    induction n with
    | zero => intro j hj hn; exact ⟨j, hj, fun i hi => by have := hB i hi; omega⟩
    | succ n ih =>
      intro j hj hn
      by_cases hex : ∃ i, P i ∧ j < i
      · obtain ⟨i, hi, hlt⟩ := hex
        exact ih i hi (by omega)
      · exact ⟨j, hj, fun i hi => Int.not_lt.mp fun hlt => hex ⟨i, hi, hlt⟩⟩
  exact key (B - i₀).toNat i₀ h₀ (by omega)

/-! ## The loop at a lap of the history -/

/-- With the origin and (-1, 0) both at a symbol 0 or 1, the lap uses no north side of row zero. -/
private theorem west_loop_closed (t : Nat) (i : Int) (h0 : blankVisitTotal t (0,0) % 4 < 2)
    (h1 : blankVisitTotal t (-1,0) % 4 < 2) : ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ := by
  refine reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inl ⟨?_, ?_⟩) i
  · rw [(row_tile t 0).1 (by decide) h0]; rfl
  · rw [(row_tile t (-1)).2.2.1 (by decide) h1]; rfl

/-- With the origin and (1, 0) both at a symbol 2 or 3, the lap uses no north side of row zero. -/
private theorem east_loop_closed (t : Nat) (i : Int) (h0 : 2 ≤ blankVisitTotal t (0,0) % 4)
    (h1 : 2 ≤ blankVisitTotal t (1,0) % 4) : ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ := by
  refine reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inr ⟨?_, ?_⟩) i
  · rw [(row_tile t 0).2.1 (by decide) h0]; rfl
  · rw [(row_tile t 1).2.2.2 (by decide) h1]; rfl

/-- A north side of row zero used at all the stages u, …, u + 8 excludes a visit to (-1, 0) through east alone at the
symbol 0: the loop is closed at that lap, or the double visit to the origin closes it for the next. -/
private theorem no_west_visit (u : Nat) (i : Int)
    (hw : ∀ k, k ≤ 8 → OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.north⟩) (k : Nat) (hk : k < 8)
    (hE : ind u k ⟨(-1,0),Side.east⟩ = 1) (hW : ind u k ⟨(-1,0),Side.west⟩ = 0)
    (hs : blankVisitTotal (u+k) (-1,0) % 4 = 0) : False := by
  by_cases h0 : blankVisitTotal (u+k) (0,0) % 4 < 2
  · exact west_loop_closed (u+k) i h0 (by omega) (hw k (by omega))
  · have hc : ind u k ⟨(0,0),Side.west⟩ = ind u k ⟨(-1,0),Side.east⟩ :=
      (ind_cross u k ⟨(0,0),Side.west⟩).symm
    have hN := (ind_nwSe u k _ ((row_tile (u+k) 0).2.1 (by decide) (by omega))).1
    have hS := origin_south_one u k
    have hv0 := ind_ns u k (0,0)
    have hv1 := ind_ew u k (-1,0)
    have s0 := total_step u k (0,0)
    have s1 := total_step u k (-1,0)
    exact west_loop_closed (u+(k+1)) i (by omega) (by omega) (hw (k+1) (by omega))

/-- The opposite sign: such a north side excludes a visit to (1, 0) through west alone at the symbol 2. -/
private theorem no_east_visit (u : Nat) (i : Int)
    (hw : ∀ k, k ≤ 8 → OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.north⟩) (k : Nat) (hk : k < 8)
    (hW : ind u k ⟨(1,0),Side.west⟩ = 1) (hE : ind u k ⟨(1,0),Side.east⟩ = 0)
    (hs : blankVisitTotal (u+k) (1,0) % 4 = 2) : False := by
  by_cases h0 : 2 ≤ blankVisitTotal (u+k) (0,0) % 4
  · exact east_loop_closed (u+k) i h0 (by omega) (hw k (by omega))
  · have hc : ind u k ⟨(1,0),Side.west⟩ = ind u k ⟨(0,0),Side.east⟩ := ind_cross u k ⟨(0,0),Side.east⟩
    have hN := (ind_neSw u k _ ((row_tile (u+k) 0).1 (by decide) (by omega))).1
    have hS := origin_south_one u k
    have hv0 := ind_ns u k (0,0)
    have hv1 := ind_ew u k (1,0)
    have s0 := total_step u k (0,0)
    have s1 := total_step u k (1,0)
    exact east_loop_closed (u+(k+1)) i (by omega) (by omega) (hw (k+1) (by omega))

/-- Equal return data give equal tilings, so the distinguished curve is the same at both returns. -/
private theorem onGamma_return (u v : Nat) (h : BlankReturnDataEq u v) (p : LatticeHalfEdge) :
    OnGamma (lapIter u Parity.blank) p → OnGamma (lapIter v Parity.blank) p := by
  intro hp
  rw [onGamma_eq_of_tiling (tiling_eq_of_rotor h.2.1)]
  exact hp

/-! ## The extreme marked columns -/

/-- **The extreme marked columns.** For equal data at odd returns u and v = u + 8 there are a least marked column a and a
greatest marked column b, both even, with a ≤ -2 and 2 ≤ b. The columns a - 1 and b + 1 have north weight 2 and outward
weight 0. On each of the eight laps the north sides at a and b are used, and the south crossings of row zero are column 0
and one odd column in [a - 1, b + 1]. -/
theorem eight_lap_extremes (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h8 : v = u + 8) (h : BlankReturnDataEq u v) :
    ∃ a b : Int, EightMarked u v a ∧ EightMarked u v b ∧
      (∀ i : Int, EightMarked u v i → a ≤ i ∧ i ≤ b) ∧
      a % 2 = 0 ∧ b % 2 = 0 ∧ a ≤ -2 ∧ 2 ≤ b ∧
      edgeWeight u v ⟨(a-1,0),Side.north⟩ = 2 ∧
      edgeWeight u v ⟨(b+1,0),Side.north⟩ = 2 ∧
      edgeWeight u v ⟨(a-1,0),Side.west⟩ = 0 ∧
      edgeWeight u v ⟨(b+1,0),Side.east⟩ = 0 ∧
      ∀ k : Nat, k < 8 →
        OnGamma (lapIter (u+k) Parity.blank) ⟨(a,0),Side.north⟩ ∧
        OnGamma (lapIter (u+k) Parity.blank) ⟨(b,0),Side.north⟩ ∧
        ∃ j : Int, j % 2 = 1 ∧ a-1 ≤ j ∧ j ≤ b+1 ∧
          ∀ i : Int, OnGamma (lapIter (u+k) Parity.blank) (axisHalfEdge i) ↔ i = 0 ∨ i = j := by
  subst h8
  have mark0 : EightMarked u (u+8) 0 := Or.inl rfl
  have markEven : ∀ i, EightMarked u (u+8) i → i % 2 = 0 := fun i hm => hm.elim (fun e => by omega) (·.1)
  -- The least and the greatest marked column.
  obtain ⟨B, hB⟩ := marked_bounded u hu h
  obtain ⟨b, hb, hbmax⟩ := exists_greatest (EightMarked u (u+8)) B (fun i hi => (hB i hi).2) 0 mark0
  obtain ⟨a', ha', hamax⟩ := exists_greatest (fun i => EightMarked u (u+8) (-i)) B
    (fun i hi => by have := (hB _ hi).1; omega) 0 mark0
  obtain ⟨a, rfl⟩ : ∃ a, a' = -a := ⟨-a', by omega⟩
  have ha : EightMarked u (u+8) a := by simpa using ha'
  have hamin : ∀ i, EightMarked u (u+8) i → a ≤ i := fun i hi => by
    have := hamax (-i) (by simpa using hi)
    omega
  have ha0 := hamin 0 mark0
  have hb0 := hbmax 0 mark0
  have ea := markEven a ha
  have eb := markEven b hb
  -- Even columns outside [a, b] are unmarked.
  have outside : ∀ i : Int, i % 2 = 0 → i < a ∨ b < i →
      edgeWeight u (u+8) ⟨(i,0),Side.east⟩ ≤ 1 ∧ edgeWeight u (u+8) ⟨(i,0),Side.west⟩ ≤ 1 := by
    intro i hi hout
    rcases even_column u hu h i hi (by omega) with ⟨hm, _⟩ | ⟨_, hle⟩
    · have := hamin i hm
      have := hbmax i hm
      omega
    · exact hle
  -- The two end columns.
  have inL := weight_shared u (u+8) a
  have inR := edgeWeight_east_west u (u+8) b
  have mwa := marked_weights u hu h a ha
  have mwb := marked_weights u hu h b hb
  obtain ⟨wL, nL, sL⟩ := west_end u hu h (a-1) (by omega) (by omega) (by
    rw [← weight_shared]; exact (outside (a-1-1) (by omega) (by omega)).1)
  obtain ⟨wR, nR, sR⟩ := east_end u hu h (b+1) (by omega) (by omega) (by
    rw [edgeWeight_east_west]; exact (outside (b+1+1) (by omega) (by omega)).2)
  -- The odd south crossing of each lap lies between them.
  have crossing : ∀ k, k < 8 → ∃ j : Int, j % 2 = 1 ∧ a-1 ≤ j ∧ j ≤ b+1 ∧
      ∀ i : Int, OnGamma (lapIter (u+k) Parity.blank) (axisHalfEdge i) ↔ i = 0 ∨ i = j := by
    intro k hk
    obtain ⟨j, hj, hiff⟩ := lap_crossings u k
    have hone : ind u k ⟨(j,0),Side.south⟩ = 1 := (ind_one_iff u k _).mpr ((hiff j).mpr (Or.inr rfl))
    have hpos := ind_le_indSum u ⟨(j,0),Side.south⟩ 8 k hk
    rw [← weight_eq] at hpos
    have hin : ¬ (j < a-1 ∨ b+1 < j) := by
      intro hout
      have hW := (outside (j-1) (by omega) (by omega)).1
      have hE := (outside (j+1) (by omega) (by omega)).2
      rw [weight_shared] at hW
      rw [← edgeWeight_east_west] at hE
      have := row_cases u hu h j
      have := weight_ns_ew u (j,0)
      omega
    exact ⟨j, hj, by omega, by omega, hiff⟩
  -- A north side of row zero used on all eight laps.
  have northAt : ∀ i, edgeWeight u (u+8) ⟨(i,0),Side.north⟩ = 8 →
      ∀ k, k < 8 → OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.north⟩ := fun i hi k hk =>
    (ind_one_iff u k _).mp (ind_of_full u _ 8 (by rw [← weight_eq]; exact hi) k hk)
  have northMarked : ∀ i, EightMarked u (u+8) i → i ≠ 0 → edgeWeight u (u+8) ⟨(i,0),Side.north⟩ = 8 := by
    intro i hm hi
    rcases even_column u hu h i (markEven i hm) hi with ⟨_, hN, _⟩ | ⟨hn, _⟩
    · exact hN
    · exact absurd hm hn
  have fixed : ∃ i, edgeWeight u (u+8) ⟨(i,0),Side.north⟩ = 8 := by
    by_cases ha1 : a = 0
    · by_cases hb1 : b = 0
      · -- Only column 0 is marked, so all the odd crossings are at -1 and 1.
        subst ha1 hb1
        refine ⟨0, ?_⟩
        have hsum : edgeWeight u (u+8) ⟨(0-1,0),Side.south⟩ + edgeWeight u (u+8) ⟨(0+1,0),Side.south⟩ = 8 := by
          rw [weight_eq, weight_eq]
          refine indSum_complement u _ _ 8 fun k hk => ?_
          obtain ⟨j, hj, h1, h2, hiff'⟩ := crossing k hk
          have hiff : ∀ i : Int, OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.south⟩ ↔ i = 0 ∨ i = j := hiff'
          rcases (show j = 0-1 ∨ j = 0+1 by omega) with rfl | rfl
          · rw [(ind_one_iff u k _).mpr ((hiff (0-1)).mpr (Or.inr rfl)),
              (ind_zero_iff u k _).mpr fun g => by have := (hiff (0+1)).mp g; omega]
          · rw [(ind_one_iff u k _).mpr ((hiff (0+1)).mpr (Or.inr rfl)),
              (ind_zero_iff u k _).mpr fun g => by have := (hiff (0-1)).mp g; omega]
        have := weight_le u ⟨(0,0),Side.east⟩
        have := weight_le u ⟨(0,0),Side.west⟩
        have := weight_ns_ew u (0,0)
        have := south_origin u
        omega
      · exact ⟨b, northMarked b hb hb1⟩
    · exact ⟨a, northMarked a ha ha1⟩
  -- It is still used at the return u + 8.
  obtain ⟨w, hw8⟩ := fixed
  have hw : ∀ k, k ≤ 8 → OnGamma (lapIter (u+k) Parity.blank) ⟨(w,0),Side.north⟩ := by
    intro k hk
    by_cases hk8 : k < 8
    · exact northAt w hw8 k hk8
    · obtain rfl : k = 8 := by omega
      exact onGamma_return u (u+8) h _ (northAt w hw8 0 (by omega))
  -- Neither extreme is 0.
  have hane : a ≠ 0 := by
    intro h0
    subst h0
    have hz : ∀ k, k < 8 → ind u k ⟨(0-1,0),Side.west⟩ = 0 :=
      indSum_zero_terms u _ 8 (by rw [← weight_eq]; exact wL)
    obtain ⟨k, hk, hE, hs⟩ := exists_visit_at u (0-1,0) ⟨(0-1,0),Side.east⟩ 8 0 (by omega)
      (fun k hk => by have := ind_ew u k (0-1,0); have := hz k hk; omega) (by rw [← weight_eq]; omega)
    exact no_west_visit u w hw k hk hE (hz k hk) hs
  have hbne : b ≠ 0 := by
    intro h0
    subst h0
    have hz : ∀ k, k < 8 → ind u k ⟨(0+1,0),Side.east⟩ = 0 :=
      indSum_zero_terms u _ 8 (by rw [← weight_eq]; exact wR)
    obtain ⟨k, hk, hW, hs⟩ := exists_visit_at u (0+1,0) ⟨(0+1,0),Side.west⟩ 8 2 (by omega)
      (fun k hk => by have := ind_ew u k (0+1,0); have := hz k hk; omega) (by rw [← weight_eq]; omega)
    exact no_east_visit u w hw k hk hW (hz k hk) hs
  -- Both extremes are nonzero, so their inward weights are 4 and their north weights 8.
  have w4 : edgeWeight u (u+8) ⟨(a,0),Side.west⟩ = 4 := by
    rcases even_column u hu h a ea hane with ⟨_, _, _, e⟩ | ⟨hn, _⟩
    · exact e
    · exact absurd ha hn
  have e4 : edgeWeight u (u+8) ⟨(b,0),Side.east⟩ = 4 := by
    rcases even_column u hu h b eb hbne with ⟨_, _, e, _⟩ | ⟨hn, _⟩
    · exact e
    · exact absurd hb hn
  exact ⟨a, b, ha, hb, fun i hi => ⟨hamin i hi, hbmax i hi⟩, ea, eb, by omega, by omega, by omega, by omega, wL, wR,
    fun k hk => ⟨northAt a (northMarked a ha hane) k hk, northAt b (northMarked b hb hbne) k hk, crossing k hk⟩⟩

/-! ## The exclusion and the bound -/

/-- **Separation eight is excluded.** On each of the eight laps the finite strip over the columns a - 1, …, b + 1 uses
exactly one of its two end north sides, so their weights add up to 8; by `eight_lap_extremes` they add up to 4. -/
theorem eight_lap_exclusion (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h8 : v = u + 8) : ¬ BlankReturnDataEq u v := by
  intro h
  obtain ⟨a, b, _, _, _, ea, eb, ha, hb, nL, nR, wL, wR, laps⟩ := eight_lap_extremes u v hu hv huv h8 h
  subst h8
  rw [weight_eq] at nL nR wL wR
  have one : ∀ k, k < 8 → ind u k ⟨(a-1,0),Side.north⟩ + ind u k ⟨(b+1,0),Side.north⟩ = 1 := by
    intro k hk
    obtain ⟨na, nb, j, hj, hj1, hj2, hiff⟩ := laps k hk
    have hxor := finite_strip_north_xor (tiling (lapIter (u+k) Parity.blank)) axisEdge 0 (a-1) (b+1) 0 j
      (by omega) (by omega) ⟨hj1, hj2⟩ (by omega) (fun i _ _ => hiff i)
      ((ind_zero_iff u k _).mp (indSum_zero_terms u _ 8 wL k hk))
      ((ind_zero_iff u k _).mp (indSum_zero_terms u _ 8 wR k hk))
      (by rw [Int.sub_add_cancel]; exact na) (by rw [Int.add_sub_cancel]; exact nb)
    rcases hxor with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [(ind_one_iff u k _).mpr hl, (ind_zero_iff u k _).mpr hr]
    · rw [(ind_zero_iff u k _).mpr hl, (ind_one_iff u k _).mpr hr]
  have := indSum_complement u _ _ 8 one
  omega

/-- **The ten-lap lower bound.** Odd blank returns u < v with equal return data satisfy u + 10 ≤ v. -/
theorem gap_ten (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) : u + 10 ≤ v := by
  have g := gap_eight u v hu hv huv h
  have e : v ≠ u + 8 := fun e => eight_lap_exclusion u v hu hv huv e h
  omega

end TurmiteLean.Highways.PlateauEightLap
