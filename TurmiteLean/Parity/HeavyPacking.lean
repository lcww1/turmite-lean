import TurmiteLean.Parity.HeavyAccess

/-! Two light clocks per span outside the heavy component.
A clock may serve several sites. The bound retains that overlap. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access

open Excursion

structure Trip (σ : SymbolField) (a n : Nat) where
  site : Cell
  span : Span σ a n site
  heavy : 32 < departureCount σ a n site
  far : ¬ Core (departureCount σ a n) site

variable {σ : SymbolField} {a n : Nat}

def covers (p : Trip σ a n) (k : Nat) := decide (p.span.u < a+k ∧ a+k < p.span.v)

def clocks (ps : List (Trip σ a n)) :=
  (List.range n).filter fun k =>
    decide ((W σ (a+k)).cell ∈ pool 32 (trace σ a n)) && ps.any (fun p => covers p k)

def area (ps : List (Trip σ a n)) :=
  ((clocks ps).map fun k => (W σ (a+k)).cell).eraseDups

private theorem need (ps : List (Trip σ a n)) (p : Trip σ a n) (hp : p ∈ ps) :
    2 ≤ (clocks ps).countP (covers p) := by
  obtain ⟨x,y,l,m,r,hx,hy⟩ := two_crossings σ a n p.site p.span p.heavy p.far
  have low := p.span.start
  have high := p.span.stop
  have mem (t : Nat) (u : p.span.u < t) (v : t < p.span.v)
      (light : (W σ t).cell ∈ pool 32 (trace σ a n)) :
      t-a ∈ (clocks ps).filter (covers p) := by
    have yes : covers p (t-a) = true := by simp only [covers,decide_eq_true_eq]; omega
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,yes⟩
    rw [Bool.and_eq_true,decide_eq_true_eq,show a+(t-a) = t by omega]
    exact ⟨light,List.any_eq_true.mpr ⟨p,hp,yes⟩⟩
  have nd : [x-a,y-a].Nodup := by simp; omega
  rw [List.countP_eq_length_filter]
  apply nd.length_le_of_subset
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact mem x l (by omega) hx
  · exact mem y (by omega) r hy

theorem swap {α : Type} (bs : List Nat) (ps : List α) (f : α → Nat → Bool) :
    (ps.map fun p => bs.countP (f p)).sum =
      (bs.map fun b => ps.countP (fun p => f p b)).sum := by
  induction ps with
  | nil =>
    induction bs with
    | nil => rfl
    | cons b bs h =>
      rw [List.map_cons,List.sum_cons,List.countP_nil,Nat.zero_add]
      exact h
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction bs with
    | nil => simp
    | cons b bs tail =>
      simp only [List.countP_cons,List.map_cons,List.sum_cons] at tail ⊢
      omega

theorem cap {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (lim : ∀ x ∈ xs, f x ≤ k) : (xs.map f).sum ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ih (fun y h => lim y (List.mem_cons_of_mem x h))
    have := lim x (by simp)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem selected_volume (σ : SymbolField) (a n : Nat) (bs : List Nat) (S : List Cell)
    (ss : bs.Sublist (List.range n)) (nd : S.Nodup)
    (inside : ∀ k ∈ bs, (W σ (a+k)).cell ∈ S)
    (small : ∀ c ∈ S, departureCount σ a n c ≤ 32) :
    bs.length ≤ 32 * S.length := by
  let sites := bs.map fun k => (W σ (a+k)).cell
  have sub : sites ⊆ S := by
    intro c h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact inside k hk
  have atMost (c : Cell) (hc : c ∈ S) : sites.count c ≤ 32 := by
    have part : sites.Sublist ((List.range n).map fun k => (W σ (a+k)).cell) :=
      List.Sublist.map _ ss
    apply Nat.le_trans (part.count_le c)
    rw [List.count_eq_countP,List.countP_map]
    have eq (x : Cell) : (x == c) = decide (x = c) := by
      by_cases hx : x = c <;> simp [hx]
    simpa only [departureCount,Function.comp_def,eq] using small c hc
  have freq := cap S (fun c => sites.count c) 32 atMost
  rw [sum_occurrences S nd sites sub,show sites.length = bs.length by simp [sites]] at freq
  exact freq

theorem volume (ps : List (Trip σ a n)) :
    area ps ⊆ pool 32 (trace σ a n) ∧ (clocks ps).length ≤ 32 * (area ps).length := by
  have sub : area ps ⊆ pool 32 (trace σ a n) := by
    intro c h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp h)
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hk).2).1
  refine ⟨sub,selected_volume σ a n _ _ List.filter_sublist (distinct_keys _) ?_ ?_⟩
  · intro k hk
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨k,hk,rfl⟩)
  · intro c hc
    simpa only [trace_count] using of_decide_eq_true (List.mem_filter.mp (sub hc)).2

/-- Distinct light area pays for excursions outside the core.
The width only counts simultaneous open intervals at light clocks. -/
theorem packing (ps : List (Trip σ a n)) (w : Nat)
    (width : ∀ k ∈ clocks ps, ps.countP (fun p => covers p k) ≤ w) :
    ps.length ≤ 16 * w * (area ps).length := by
  have needAll (xs : List (Trip σ a n)) (sub : xs ⊆ ps) :
      2 * xs.length ≤ (xs.map fun p => (clocks ps).countP (covers p)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := need ps x (sub (by simp))
      have := ih (fun _ h => sub (List.mem_cons_of_mem x h))
      rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
      omega
  have total := needAll ps (fun _ h => h)
  rw [swap] at total
  have h := Nat.le_trans total (cap (clocks ps) _ w width)
  have bound := Nat.le_trans h (Nat.mul_le_mul_left w (volume ps).2)
  rw [← Nat.mul_assoc,Nat.mul_comm w 32,show 32 = 2 * 16 by decide,
    Nat.mul_assoc 2 16 w,Nat.mul_assoc 2 (16*w)] at bound
  omega

/-- Distinct openings at the same supplier cannot be open together. -/
theorem exclusive (p q : Trip σ a n) (same : p.site = q.site) (k : Nat)
    (left : covers p k = true) (right : covers q k = true) :
    p.span.u = q.span.u := by
  simp only [covers,decide_eq_true_eq] at left right
  rcases Nat.lt_trichotomy p.span.u q.span.u with lt|eq|gt
  · exact False.elim (p.span.next _ lt (by omega) (q.span.first.trans same.symm))
  · exact eq
  · exact False.elim (q.span.next _ gt (by omega) (p.span.first.trans same))

theorem one_site (ps : List (Trip σ a n)) (c : Cell)
    (site : ∀ p ∈ ps, p.site = c)
    (fresh : (ps.map fun p => p.span.u).Nodup) :
    ps.length ≤ 16 * (area ps).length := by
  have width (k : Nat) : ps.countP (fun p => covers p k) ≤ 1 := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp fresh
      rw [List.countP_cons]
      split
      · rename_i yes
        have none : ¬ 0 < ps.countP (fun q => covers q k) := by
          intro pos
          obtain ⟨q,hq,hit⟩ := List.countP_pos_iff.mp pos
          have eq := exclusive p q ((site p (by simp)).trans
            (site q (List.mem_cons_of_mem p hq)).symm) k yes hit
          exact no (List.mem_map.mpr ⟨q,hq,eq.symm⟩)
        omega
      · exact ih (fun _ h => site _ (List.mem_cons_of_mem p h)) nd
  exact packing ps 1 (fun k _ => width k)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access
