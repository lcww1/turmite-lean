import TurmiteLean.Parity.OriginRow

/-! Separate the rectangle centred on the midpoint of the return edge from
the exterior. Keep one range per central line and allow shorter groups outside. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin

/-- Integer cells at horizontal distance at most r from the axis and
vertical distance at most r + 1/2 from the mirror line. -/
def central (r : Nat) (c : Cell) : Bool :=
  decide (-(r : Int) ≤ c.1 ∧ c.1 ≤ r ∧ -(r : Int)-1 ≤ c.2 ∧ c.2 ≤ r)

theorem gate_in_core (r : Nat) : central r gate = true := by
  simp [central,gate]
  omega

theorem core_reflect (r : Nat) (c : Cell) : central r (reflectCell c) = central r c := by
  unfold central
  apply decide_eq_decide.mpr
  simp only [reflectCell]
  omega

def core (r : Nat) (S : List Cell) := S.filter (central r)
def exterior (r : Nat) (S : List Cell) := S.filter (fun c => !(central r c))

/-- The core keeps its own physical clock on each line. A cut at its
boundary may lose cancellation across that boundary. -/
theorem split_range (r : Nat) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (t : List Event) :
    completionRange start S ks t ≤ completionRange start (core r S) ks t +
      completionRange start (exterior r S) ks t := by
  induction ks with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    have single := width_le_groups start S k t [core r S,exterior r S]
      (by simpa [core,exterior] using List.filter_append_perm (central r) S)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at single
    simp only [completionRange,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- A direct certificate. The independent partitions of exterior sites
may be selected after seeing the trace. -/
theorem split_bound (r : Nat) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (t : List Event) (groups : LineKey → List (List Cell))
    (part : ∀ k ∈ ks, (groups k).flatten.Perm
      ((exterior r S).filter fun c => siteLine c == k)) :
    completionRange start S ks t ≤ completionRange start (core r S) ks t +
      groupRange groups start ks t :=
  Nat.le_trans (split_range r start S ks t)
    (Nat.add_le_add_left (completionRange_le_groups groups start _ ks t part) _)

def otherLines (ks : List LineKey) := ks.filter (fun k => !(k == row))

private theorem take_row (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (t : List Event) (nd : ks.Nodup) :
    completionRange start S ks t ≤ completionRange start S (otherLines ks) t +
      completionWidth start S row t := by
  induction ks with
  | nil => simp [completionRange]
  | cons k ks ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    by_cases eq : k = row
    · subst k
      have same : otherLines ks = ks := List.filter_eq_self.mpr (by
        intro j hj
        have ne : j ≠ row := by intro e; exact fresh (e ▸ hj)
        simp [ne])
      have skip : otherLines (row::ks) = ks := by simpa [otherLines] using same
      rw [skip]
      simp [completionRange,Nat.add_comm]
    · have keep : otherLines (k::ks) = k :: otherLines ks := by simp [otherLines,eq]
      rw [keep]
      have := ih nd
      simp only [completionRange,List.map_cons,List.sum_cons] at this ⊢
      omega

/-- A second certificate avoids computing prefix extrema on the return
row. The last term is paid once, however many spatial cuts are used on
the other lines. -/
theorem return_split_bound (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n r : Nat) (S : List Cell) (ks : List LineKey) (nd : S.Nodup) (keys : ks.Nodup)
    (groups : LineKey → List (List Cell))
    (part : ∀ k ∈ otherLines ks, (groups k).flatten.Perm
      ((exterior r S).filter fun c => siteLine c == k)) :
    let t := trace σ a n
    let start := (W σ a).symbols
    let laps := lapIndex σ hb (a+n) - lapIndex σ hb a
    completionRange start S ks t ≤
      completionRange start (core r S) (otherLines ks) t +
      groupRange groups start (otherLines ks) t +
      max (gateBudget laps ((exits gate t).count .south))
        (completedLine start (S.erase gate) row t).natAbs :=
  Nat.le_trans (take_row _ S ks _ keys)
    (Nat.add_le_add (split_bound r _ _ _ _ groups part)
      (row_width_le_returns σ hb hr a n S nd))

/-- The gate and the off-gate pairs can share any common upper bound b.
One choice is half the returns, another discounts the south departures. -/
theorem area_of_return_split (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n r b : Nat) (L : List Cell) (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (groups : LineKey → List (List Cell)) :
    let t := trace σ a n
    let start := (W σ a).symbols
    let S := (t.map Prod.fst).eraseDups
    let ks := otherLines (footprintLines L)
    let laps := lapIndex σ hb (a+n) - lapIndex σ hb a
    (∀ k ∈ ks, (groups k).flatten.Perm ((exterior r S).filter fun c => siteLine c == k)) →
    gateBudget laps ((exits gate t).count .south) ≤ b →
    (completedLine start (S.erase gate) row t).natAbs ≤ b →
    completionRange start (core r S) ks t + groupRange groups start ks t + b ≤
      2*(L.length-S.length) →
    completionRange start S (footprintLines L) t ≤ 2*(L.length-S.length) ∧
    S.length + totalRange (footprintLines L) t / 2 ≤ 2*L.length := by
  intro t start S ks laps part price debt budget
  have h : completionRange start S (footprintLines L) t ≤
      completionRange start (core r S) ks t + groupRange groups start ks t +
        max (gateBudget laps ((exits gate t).count .south))
          (completedLine start (S.erase gate) row t).natAbs :=
    return_split_bound σ hb hr a n r S (footprintLines L) (distinct_keys _)
      (distinct_keys _) groups part
  have bound : completionRange start S (footprintLines L) t ≤ 2*(L.length-S.length) := by omega
  exact ⟨bound,area_budget_of_completions σ a n L inside bound⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin
