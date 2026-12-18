import TurmiteLean.Parity.CentralSwing

/-! A growing central allowance. No central quota or fixed bound on
the total shortage is required in this alternative to RadialQuota. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central

def exterior (es : List Event) := es.filter fun e => decide (512 ≤ landing e)

theorem split_count (es : List Event) :
    es.length = (charges es).count 0 + (exterior es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [charges,List.map_cons,List.count_cons,beq_iff_eq,
      exterior,List.filter_cons,decide_eq_true_eq,List.length_cons] at ih ⊢
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

/-- The exterior hypothesis can itself be supplied by the old local
quota test on positive-index bands alone. -/
theorem exterior_of_bands (q : Nat) (es : List Event) (S : List Cell)
    (ok : ∀ k ∈ charges es, 0 < k → q*(charges es).count k ≤ (stock S).count k) :
    q * (exterior es).length ≤ S.length := by
  have mem (i : Nat) (m : i ∈ charges (exterior es)) : i ∈ charges es ∧ 0 < i := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    have ⟨sub,h⟩ := List.mem_filter.mp he
    refine ⟨List.mem_map.mpr ⟨e,sub,rfl⟩,?_⟩
    simp at h
    omega
  have le (i : Nat) : (charges (exterior es)).count i ≤ (charges es).count i :=
    List.Sublist.count_le i ((List.filter_sublist (l := es)).map _)
  have zero (bins : List Nat) (sub : bins ⊆ charges (exterior es)) :
      missing q (charges (exterior es)) (stock S) bins = 0 := by
    induction bins with
    | nil => rfl
    | cons i is ih =>
      obtain ⟨used,pos⟩ := mem i (sub (by simp))
      have h := Nat.le_trans (Nat.mul_le_mul_left q (le i)) (ok i used pos)
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [missing,List.map_cons,List.sum_cons,Nat.sub_eq_zero_of_le h] at tail ⊢
      omega
  have h := budget q (exterior es) S
  rw [deficit,zero _ (fun _ m => List.mem_eraseDups.mp m),Nat.add_zero] at h
  exact h

private theorem square_split (s d x z q C R : Nat)
    (qhi : 64 < q) (size : (64*q)*(64*q)*C ≤ (q-64)*(q-64)*R)
    (wide : R ≤ s) (core : d ≤ x) (raw : x*x ≤ C*s) (outer : q*z ≤ s) :
    64*(d+z) ≤ s := by
  have sq (i j : Nat) : i*j*(i*j) = i*i*(j*j) := by ac_rfl
  have target : 64*q*x ≤ (q-64)*s := by
    have high : (64*q*x)*(64*q*x) ≤ (q-64)*s*((q-64)*s) := by
      rw [sq (64*q) x,sq (q-64) s]
      calc
        _ ≤ (64*q)*(64*q)*(C*s) := Nat.mul_le_mul_left _ raw
        _ = (64*q)*(64*q)*C*s := by ac_rfl
        _ ≤ (q-64)*(q-64)*R*s := Nat.mul_le_mul_right _ size
        _ ≤ (q-64)*(q-64)*s*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ wide)
        _ = _ := by ac_rfl
    exact Nat.le_of_not_lt fun lt => Nat.not_lt.mpr high (Nat.mul_lt_mul_of_lt_of_lt lt lt)
  have small := Nat.le_trans (Nat.mul_le_mul_left (64*q) core) target
  rw [Nat.mul_assoc,Nat.sub_mul] at small
  have h : q*(64*(d+z)) ≤ q*s := by
    rw [Nat.mul_left_comm,Nat.mul_add]
    have paid := Nat.mul_le_mul_right s (Nat.le_of_lt qhi)
    omega
  exact Nat.le_of_mul_le_mul_left h (by omega)

/-- Sufficient for any physical interval. Unlike the fixed central
stock, the core allowance can grow with the entire touched population. -/
theorem area_from_raw (σ : SymbolField) (a n : Nat) (ks : List LineKey)
    (q C R : Nat) (qhi : 64 < q) (size : (64*q)*(64*q)*C ≤ (q-64)*(q-64)*R) :
    let tr := trace σ a n
    let S := touched tr
    let start := (W σ a).symbols
    let x := envelope start S ks tr
    let es := chargedEvents start S ks tr
    R ≤ S.length → x*x ≤ C*S.length → q*(exterior es).length ≤ S.length →
      64*outside start S ks tr ≤ S.length := by
  intro tr S start x es wide raw outer
  have eq : es.length = outside start S ks tr := events_count σ a n S (distinct_keys _) ks
  rw [← eq,split_count]
  exact square_split _ _ _ _ _ _ _ qhi size wide (central_le start S ks tr) raw outer

theorem eventual_raw (q C R : Nat) (qhi : 64 < q)
    (size : (64*q)*(64*q)*C ≤ (q-64)*(q-64)*R) :
    ∃ M, ∀ a n, Fresh blank a →
      (M < openingArea blank a ∨ durationLimit R < n) →
      let tr := trace blank (a+1) n
      let S := touched tr
      let start := (W blank (a+1)).symbols
      let ks := otherLines (footprintLines (touched (trace blank 0 (a+1))))
      let x := envelope start S ks tr
      let es := chargedEvents start S ks tr
      x*x ≤ C*S.length → q*(exterior es).length ≤ S.length →
        64*outside start S ks tr ≤ S.length := by
  obtain ⟨M,large⟩ := positive_spread blank blank_blockAligned R
  refine ⟨M,?_⟩
  intro a n fresh late tr S start ks x es raw outer
  by_cases positive : 0 < outside start S ks tr
  · apply area_from_raw blank (a+1) n ks q C R qhi size _ raw outer
    rcases late with early|long
    · exact large a n ks fresh early positive
    · exact Nat.le_of_lt (duration_spread blank (a+1) n R long)
  · omega

/-- Example thresholds. Both dynamical premises of eventual_raw
still need proofs for the blank walk. -/
theorem numerical :
    (64*512)*(64*512)*40 ≤ (512-64)*(512-64)*213996 ∧
    (64*77)*(64*77)*40 ≤ (77-64)*(77-64)*5776000 := by decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central
