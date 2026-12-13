import TurmiteLean.Parity.OutwardExcursions

/-! A global certificate for outward overflow. The eligible sites come
from the whole gap, not necessarily from inside a charged excursion.
Because radial eligibility sets are nested, comparing their counts gives
a constructive disjoint allocation. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion

/-- Repeat each charged event q times. Even two identical events remain
distinct occurrences in this list. -/
def requests (q : Nat) (es : List Event) :=
  es.flatMap fun e => List.replicate q e

def landing (e : Event) := (radius (neighbour e.1 e.2)).toNat
def reach (d : Nat) (c : Cell) := (radius c).toNat + d

def above {α : Type} (f : α → Nat) (j : Nat) (xs : List α) :=
  (xs.filter fun x => decide (j ≤ f x)).length

theorem request_count (q : Nat) (es : List Event) :
    (requests q es).length = q*es.length := by
  induction es with
  | nil => simp [requests]
  | cons e es ih =>
    simp only [requests,List.flatMap_cons,List.length_append,List.length_replicate,
      List.length_cons,Nat.mul_add,Nat.mul_one] at ih ⊢
    omega

theorem request_above (q j : Nat) (es : List Event) :
    above landing j (requests q es) = q*above landing j es := by
  induction es with
  | nil => simp [requests,above]
  | cons e es ih =>
    by_cases h : j ≤ landing e <;>
      simp [above,requests,h,Nat.mul_add] at ih ⊢ <;> omega

/-- An actual assignment contains one eligible cell per request. -/
inductive Meets (d : Nat) : List Event → List Cell → Prop where
  | nil : Meets d [] []
  | cons {e c es cs} : landing e ≤ reach d c → Meets d es cs → Meets d (e::es) (c::cs)

theorem Meets.sizes {d : Nat} {es : List Event} {cs : List Cell} (good : Meets d es cs) :
    es.length = cs.length := by
  induction good with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem Meets.subset_count {d : Nat} {es : List Event} {cs : List Cell}
    (good : Meets d es cs) (j : Nat) : above landing j es ≤ above (reach d) j cs := by
  induction good with
  | nil => exact Nat.le_refl _
  | @cons e c es cs h _ ih =>
    by_cases top : j ≤ landing e
    · simpa [above,top,Nat.le_trans top h] using Nat.add_le_add_right ih 1
    · by_cases side : j ≤ reach d c <;> simp [above,top,side] at ih ⊢ <;> omega

/-- The requested blocks of cells are disjoint across all times, both
axes, both directions and all cuts, including nested excursions. -/
def Packing (q d : Nat) (es : List Event) (pool : List Cell) : Prop :=
  ∃ work paid, List.Perm work (requests q es) ∧ List.Nodup paid ∧
    paid ⊆ pool ∧ Meets d work paid

def ShellTest (q d : Nat) (es : List Event) (pool : List Cell) : Prop :=
  ∀ j, q * above landing j es ≤ above (reach d) j pool

theorem Packing.test {q d : Nat} {es : List Event} {pool : List Cell}
    (p : Packing q d es pool) : ShellTest q d es pool := by
  obtain ⟨work,paid,order,nd,sub,ok⟩ := p
  intro j
  have count : above landing j work = above landing j (requests q es) :=
    (order.filter (fun e => decide (j ≤ landing e))).length_eq
  rw [← request_above,← count]
  have le : above (reach d) j paid ≤ above (reach d) j pool := by
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro c hc
    have ⟨h,k⟩ := List.mem_filter.mp hc
    exact List.mem_filter.mpr ⟨sub h,k⟩
  exact Nat.le_trans (ok.subset_count j) le

private def decreasing {α : Type} (f : α → Nat) (x y : α) := decide (f y ≤ f x)

private theorem sorted {α : Type} (f : α → Nat) (xs : List α) :
    (xs.mergeSort (decreasing f)).Pairwise (fun x y => f y ≤ f x) := by
  have trans (a b c : α) : decreasing f a b = true → decreasing f b c = true →
      decreasing f a c = true := by simp [decreasing]; omega
  have total (a b : α) : (decreasing f a b || decreasing f b a) = true := by
    simp [decreasing]; omega
  exact (List.pairwise_mergeSort trans total xs).imp (fun h => of_decide_eq_true h)

/-- Take the largest eligible depth first. At levels above this request
there is no other demand. Below it both counts lose one. -/
private theorem take_deepest (d : Nat) (es : List Event) (cs : List Cell)
    (work : es.Pairwise (fun x y => landing y ≤ landing x))
    (supply : cs.Pairwise (fun x y => reach d y ≤ reach d x))
    (fits : ∀ j, above landing j es ≤ above (reach d) j cs) :
    Meets d es (cs.take es.length) := by
  induction es generalizing cs with
  | nil => simp; exact .nil
  | cons e es ih =>
    have h := fits (landing e)
    cases cs with
    | nil => simp [above] at h
    | cons c cs =>
      have ⟨hi,tail⟩ := List.pairwise_cons.mp work
      have ⟨best,more⟩ := List.pairwise_cons.mp supply
      have enough : landing e ≤ reach d c := by
        apply Nat.le_of_not_lt
        intro bad
        have empty : (cs.filter fun x => decide (landing e ≤ reach d x)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have := best x hx
          simp; omega
        simp [above,empty,Nat.not_le.mpr bad] at h
      rw [List.length_cons,List.take_succ_cons]
      apply Meets.cons enough
      apply ih cs tail more
      intro j
      by_cases need : j ≤ landing e
      · simpa [above,need,Nat.le_trans need enough] using fits j
      · have empty : (es.filter fun x => decide (j ≤ landing x)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have := hi x hx
          simp; omega
        simp [above,empty]


theorem packing_iff (q d : Nat) (es : List Event) (pool : List Cell) (nd : pool.Nodup) :
    Packing q d es pool ↔ ShellTest q d es pool := by
  refine ⟨Packing.test,?_⟩
  intro fits
  let work := (requests q es).mergeSort (decreasing landing)
  let supply := pool.mergeSort (decreasing (reach d))
  have p : work.Perm (requests q es) := List.mergeSort_perm _ _
  have s : supply.Perm pool := List.mergeSort_perm _ _
  have used : (supply.take work.length).Sublist supply := List.take_sublist _ _
  refine ⟨work,supply.take work.length,p,used.nodup (s.symm.nodup nd),
    fun _ h => s.subset (used.subset h),?_⟩
  apply take_deepest d work supply (sorted _ _) (sorted _ _)
  intro j
  have a : above landing j work = above landing j (requests q es) :=
    (p.filter (fun e => decide (j ≤ landing e))).length_eq
  have b : above (reach d) j supply = above (reach d) j pool :=
    (s.filter (fun c => decide (j ≤ reach d c))).length_eq
  rw [a,b,request_above]
  exact fits j

/-- Limit on departures during this gap, independent of the number of
visits before either discovery. -/
def pool (limit : Nat) (t : List Event) :=
  (touched t).filter fun c => decide ((exits c t).length ≤ limit)

theorem quota_bound (σ : SymbolField) (a n : Nat) (ks : List LineKey) (q d limit : Nat) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let es := chargedEvents start S ks t
    ShellTest q d es (pool limit t) →
    Packing q d es (pool limit t) ∧ q*outside start S ks t ≤ S.length := by
  intro t S start es fit
  have nd : S.Nodup := distinct_keys _
  have good := (packing_iff q d es (pool limit t) (nd.filter _)).mpr fit
  refine ⟨good,?_⟩
  obtain ⟨work,paid,order,nd',sub,ok⟩ := good
  have size : paid.length ≤ S.length := List.Nodup.length_le_of_subset nd'
    (fun _ h => (List.mem_filter.mp (sub h)).1)
  have tally : es.length = outside start S ks t := events_count σ a n S nd ks
  rw [← tally,← request_count,← order.length_eq,ok.sizes]
  exact size

/-- It suffices to supply a shell certificate for intervals with at
least one return. No estimate on the number of omitted intervals enters. -/
theorem outward_bound (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) (d limit : Nat) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    (0 < (exits gate t).count .north →
      ShellTest 64 d (chargedEvents start S ks t) (pool limit t)) →
    64*outside start S ks t ≤ S.length := by
  intro t S start test
  by_cases zero : (exits gate t).count .north = 0
  · have h : outside start S ks t = 0 := no_return σ hb a n S ks zero
    simp [h]
  exact (quota_bound σ a n ks 64 d limit (test (by omega))).2

/-- Feed the packing theorem directly into the earlier distance budget.
Only the other three geometric inequalities are needed in addition to
the shell count test. The scope is the original LLRR walker. -/
theorem budget_of_shells (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (L : List Cell) (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) (d limit : Nat) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let ks := otherLines (footprintLines L)
    let r := lapIndex σ hb (a+n) - lapIndex σ hb a
    let u := L.length-S.length
    0 ≤ tailSum start S ks t + 2*held start S ks t →
    S.length ≤ 4*u →
    4*((centralCount t : Int) + radius (W σ a).cell + r) ≤ 7*(u : Int) →
    (0 < (exits gate t).count .north →
      ShellTest 64 d (chargedEvents start S ks t) (pool limit t)) →
    gateBudget r ((exits gate t).count .south) + spill start S ks t ≤ u := by
  intro t S start ks r u finish small centre test
  exact budget_of_sparse_outward σ a n L S inside r _ finish small
    (outward_bound σ hb a n ks d limit test) centre

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion
