import TurmiteLean.Parity.HeightClocks

/-! Separate spatial tests for simultaneous load and drawdown.
The thresholds in this file are sufficient conditions. Their uniform
validity on future discovery gaps remains a dynamical question. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights

variable (start : SymbolField) (S : List Cell) (ks : List LineKey)

theorem bound (p : List Event) :
    let raw := rawAccount start S ks p
    U start S ks p * U start S ks p ≤ raw.1 + raw.2 := by
  have eq := square start S ks p
  have est := raw_bound start S ks p
  exact Nat.le_trans (Nat.le_of_eq eq) (Nat.add_le_add est.1 est.2)

/-- Integer budgets for the whole interval. -/
theorem square_of_raw (t : List Event) :
    let raw := rawAccount start S ks t
    2*raw.1 ≤ 31*S.length → 2*raw.2 ≤ 29*S.length →
    U start S ks t * U start S ks t ≤ 30*S.length := by
  have h := bound start S ks t
  dsimp only at *
  omega

theorem total_mono (p t : List Event) :
    U start S ks p ≤ U start S ks (p++t) := by
  induction t generalizing p with
  | nil => simp
  | cons e es ih =>
    have h := ih (p++[e])
    rw [List.append_assoc,List.singleton_append] at h
    exact Nat.le_trans (step_total start S ks p e).1 h

/-- Choose the first prefix carrying the final sum. The support for
the score function and its tolerances remains that of the whole gap. -/
theorem last_increase (t : List Event) (pos : 0 < U start S ks t) :
    ∃ p e r, (p++[e])++r = t ∧ U start S ks p < U start S ks (p++[e]) ∧
      U start S ks (p++[e]) = U start S ks t ∧
      rawAccount start S ks (p++[e]) = rawAccount start S ks t := by
  rw [← List.reverse_reverse t] at pos ⊢
  generalize t.reverse = xs at pos ⊢
  induction xs with
  | nil =>
    have h := square start S ks []
    change U start S ks [] * U start S ks [] = 0 at h
    exact False.elim (Nat.not_lt.mpr (Nat.le_of_eq h) (Nat.mul_pos pos pos))
  | cons e es ih =>
    rw [List.reverse_cons] at pos ⊢
    have le := (step_total start S ks es.reverse e).1
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · obtain ⟨p,x,r,id,inc,top,raw⟩ := ih (by omega)
      refine ⟨p,x,r++[e],by rw [← List.append_assoc,id],inc,top.trans eq,raw.trans ?_⟩
      rw [rawAccount,rawAccount,history_step]
      simp [← eq]
    · exact ⟨_,_,[],List.append_nil _,lt,rfl,rfl⟩

theorem size_mono (p r : List Event) :
    (touched p).length ≤ (touched (p++r)).length := by
  have clean : (touched p).Nodup := distinct_keys _
  apply clean.length_le_of_subset
  intro c h
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp h)
  exact touched_mem _ e (List.mem_append_left _ m)

/-- A second test can be paid entirely out of sites already touched at
the last rise. Sites first visited afterwards need not enter the bill. -/
theorem at_last (p t : List Event) (top : U start S ks p = U start S ks (p++t)) :
    let raw := rawAccount start S ks p
    let s := (touched p).length
    8*raw.1 ≤ 125*s → 8*raw.2 ≤ 115*s →
      U start S ks (p++t) * U start S ks (p++t) ≤ 30*s := by
  have h := bound start S ks p
  rw [← top]
  dsimp only at *
  omega

/-- Failure forces a particular record clock and a specific bill
already above its spatial allowance at that clock. -/
theorem obstruction (t : List Event) :
    let u := U start S ks t
    30*(touched t).length < u*u →
    ∃ p e r, (p++[e])++r = t ∧ U start S ks p < u ∧ U start S ks (p++[e]) = u ∧
      let s := (touched (p++[e])).length
      let raw := rawAccount start S ks (p++[e])
      125*s < 8*raw.1 ∨ 115*s < 8*raw.2 := by
  intro u bad
  have pos : 0 < u := by
    by_cases h : u = 0
    · simp [h] at bad
    · omega
  obtain ⟨p,e,r,id,inc,top,_⟩ := last_increase start S ks t pos
  refine ⟨p,e,r,id,Nat.lt_of_lt_of_eq inc top,top,?_⟩
  have size := size_mono (p++[e]) r
  have h := at_last start S ks (p++[e]) r (by rw [id]; exact top)
  rw [id] at h size
  dsimp only [u] at *
  omega

def V (t : List Event) :=
  (ks.map fun k => let r := swing start S k t
                   r.falls*r.recovery).sum

theorem envelope_split (t : List Event) :
    envelope start S ks t = U start S ks t + V start S ks t := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [envelope,U,V,List.map_cons,List.sum_cons,Swing.bound] at ih ⊢
    omega

private theorem combine (u v s : Nat) (fine : u*u ≤ 30*s) (rest : v*v ≤ 9*s) :
    (u+v)*(u+v) ≤ 72*s := by
  have am : 4*(u*v) ≤ u*u+4*(v*v) := by
    rcases Nat.le_total u (2*v) with le|le
    · have hh := Nat.mul_le_mul_left (2*v) le
      rw [show 2*v*(2*v) = 4*(v*v) by rw [Nat.mul_mul_mul_comm],
        show 2*v*u = 2*(u*v) by ac_rfl] at hh
      have h := Nat.mul_le_mul_right (2*v-u) le
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_left_comm u 2,show 2*v*(2*v) = 4*(v*v) by
        rw [Nat.mul_mul_mul_comm],show 2*v*u = 2*(u*v) by ac_rfl] at h
      have pos := Nat.mul_le_mul_left u le
      rw [Nat.mul_left_comm] at pos
      omega
    · have hh := Nat.mul_le_mul_left u le
      rw [Nat.mul_left_comm] at hh
      have h := Nat.mul_le_mul_right (u-2*v) le
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_left_comm u 2,show 2*v*(2*v) = 4*(v*v) by
        rw [Nat.mul_mul_mul_comm],show 2*v*u = 2*(u*v) by ac_rfl] at h
      have pos := Nat.mul_le_mul_left (2*v) le
      rw [show 2*v*(2*v) = 4*(v*v) by rw [Nat.mul_mul_mul_comm],
        show 2*v*u = 2*(u*v) by ac_rfl] at pos
      omega
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm v u]
  omega

theorem envelope_square (t : List Event)
    (rise : U start S ks t * U start S ks t ≤ 30*S.length)
    (fall : V start S ks t * V start S ks t ≤ 9*S.length) :
    envelope start S ks t * envelope start S ks t ≤ 72*S.length := by
  rw [envelope_split]
  exact combine _ _ _ rise fall

/-- The resulting sufficient conditions for late openings and long
intervals. The two raw bounds, recovery and exterior remain explicit. -/
theorem eventual_height :
    ∃ M, ∀ a n, Fresh blank a →
      (M < openingArea blank a ∨ durationLimit 385192 < n) →
      let t := trace blank (a+1) n
      let xs := touched t
      let f := (W blank (a+1)).symbols
      let keys := otherLines (footprintLines (touched (trace blank 0 (a+1))))
      let raw := rawAccount f xs keys t
      let v := V f xs keys t
      let es := chargedEvents f xs keys t
      2*raw.1 ≤ 31*xs.length → 2*raw.2 ≤ 29*xs.length →
      v*v ≤ 9*xs.length → 512*(exterior es).length ≤ xs.length →
        64*outside f xs keys t ≤ xs.length := by
  obtain ⟨M,ok⟩ := eventual_raw 512 72 385192 (by decide) (by decide +kernel)
  refine ⟨M,?_⟩
  intro a n fresh late t xs f keys raw v es now past rest ext
  exact ok a n fresh late (envelope_square f xs keys t
    (square_of_raw f xs keys t now past) rest) ext

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights
