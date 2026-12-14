import TurmiteLean.Parity.HeavyBoundary

/-! The canonical physical partition supplies the two cut clocks
required by the local excursion result. The first piece may be a
fragment. No positive older demand can precede the second cut. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access

open Excursion

def Witnessed (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) (c : Cell) :=
  ∃ p : Span σ a n c, (W σ p.u).heading = (W σ p.v).heading ∧
    lapIndex σ hb p.u + 3 ≤ lapIndex σ hb p.v ∧
    directionSign (exitSide (W σ p.u)) = outsideSign (siteLine c)

private theorem cut (σ : SymbolField) (hb : BlockAligned σ) (s r : Nat)
    (pos : 0 < r) :
    let q := nextCut σ hb s r
    0 < q ∧ q ≤ r ∧ Within σ hb s q (lapIndex σ hb s) ∧
      (q < r → s+q = returnTime σ hb.finiteRotorSupport (lapIndex σ hb s + 1)) := by
  obtain ⟨l,h⟩ := (clock_in_lap σ hb s).choose_spec
  unfold nextCut Within lapIndex
  dsimp only
  omega

private theorem no_prefix (σ : SymbolField) (a : Nat) (S : List Cell) (k : LineKey)
    (r b : List Event) (c : Cell) :
    c ∉ suppliers (W σ a).symbols S k (trace σ a 0) r b := by
  intro h
  have one : carriedAt (W σ a).symbols k (trace σ a 0) r b c = 1 :=
    by simpa using (List.mem_filter.mp h).2
  unfold carriedAt at one
  split at one
  · simp [trace,matchAt,exits,meets,pending,leftover] at one
  · omega

private theorem batch_spans (σ : SymbolField) (hb : BlockAligned σ) (a N : Nat)
    (S : List Cell) (k : LineKey) (n m r d : Nat) (total : n+m+r = N)
    (first : 0 < n → ∃ i, a+n = returnTime σ hb.finiteRotorSupport i)
    (sep : 0 < n → 0 < m)
    (last : 0 < n+m → ∃ j, a+n+m = returnTime σ hb.finiteRotorSupport j) :
    ∀ o ∈ batches (W σ a).symbols S k (trace σ a n) (trace σ (a+n) m) d
        (lapPartition σ hb (a+n+m) r), ∀ c ∈ o.sites, Witnessed σ hb a N c := by
  induction r using Nat.strongRecOn generalizing n m d with
  | ind r ih =>
    rw [lapPartition]
    by_cases zero : r = 0
    · simp [zero,batches]
    have pos : 0 < r := by omega
    simp only [zero,dite_false,batches]
    let q := nextCut σ hb (a+n+m) r
    let b := trace σ (a+n+m) q
    let past := trace σ a n ++ trace σ (a+n) m
    let d' := (entry (W σ a).symbols S k past b d).next
    obtain ⟨qpos,qle,within,atEnd⟩ := cut σ hb (a+n+m) r pos
    change 0 < q at qpos
    change q ≤ r at qle
    have tail : ∀ o ∈ batches (W σ a).symbols S k
        (if contact k b then past else trace σ a n)
        (if contact k b then b else trace σ (a+n) m ++ b) d'
        (lapPartition σ hb (a+n+m+q) (r-q)), ∀ c ∈ o.sites, Witnessed σ hb a N c := by
      by_cases done : q = r
      · rw [show r-q = 0 by omega,lapPartition]
        simp [batches]
      have endCut := atEnd (show q < r by omega)
      by_cases yes : contact k b = true
      · rw [ite_eq_left yes,ite_eq_left yes]
        have h := ih (r-q) (by omega) (n+m) q d' (by omega)
          (by rw [← Nat.add_assoc]; exact last) (fun _ => qpos)
          (by intro; exact ⟨_,by rw [← Nat.add_assoc]; exact endCut⟩)
        rw [trace_append σ a n m,← Nat.add_assoc a n m] at h
        exact h
      · rw [ite_eq_right yes,ite_eq_right yes]
        have h := ih (r-q) (by omega) n (m+q) d' (by omega) first (by intros; omega)
          (by intro; exact ⟨_,by rw [← Nat.add_assoc]; exact endCut⟩)
        rw [trace_append σ (a+n) m q,← Nat.add_assoc (a+n) m q] at h
        exact h
    split
    · intro o ho c hc
      rcases List.mem_cons.mp ho with eq|rest
      · subst o
        by_cases none : n = 0
        · subst n
          exact False.elim (no_prefix σ a S k _ _ c hc)
        obtain ⟨i,prior⟩ := first (by omega)
        obtain ⟨j,later⟩ := last (by omega)
        have gap := sep (by omega)
        have lt : i < j := by
          rcases Nat.lt_trichotomy i j with lt|eq|gt
          · exact lt
          · rw [eq] at prior; omega
          · have := returnTime_lt_of_lt σ hb.finiteRotorSupport gt
            omega
        have jEq : lapIndex σ hb (a+n+m) = j := by rw [later,lapIndex_at_return]
        rw [jEq] at within
        have line : siteLine c = k := by simpa using (List.mem_filter.mp (List.mem_filter.mp hc).1).2
        have h := from_supplier σ hb a n m q (r-q) i j S k c prior later lt within hc
        rw [show n+m+q+(r-q) = N by omega,← line] at h
        exact h
      · exact tail o rest c hc
    · exact tail

theorem physical_spans (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (S : List Cell) (ks : List LineKey) :
    ∀ o ∈ offers (W σ a).symbols S ks (lapPartition σ hb a n),
      ∀ c ∈ o.sites, Witnessed σ hb a n c := by
  intro o ho
  obtain ⟨k,_,h⟩ := List.mem_flatMap.mp ho
  have all := batch_spans σ hb a n S k 0 0 n (tolerance S k) (by omega)
    (by omega) (by omega) (by omega)
  simpa only [trace,Nat.add_zero] using all o (by simpa only [trace,Nat.add_zero] using h)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access
