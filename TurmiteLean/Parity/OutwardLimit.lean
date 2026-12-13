import TurmiteLean.Parity.OutwardPacking
import TurmiteLean.Parity.InteriorDuration

/-! Large opening areas. A positively charged gap must travel from a new
site back to the gate. Only finitely many such openings can lie within
any fixed distance of the gate. The rate of this escape is unspecified. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion

/-- Area immediately after the discovery departure at clock a. -/
def openingArea (σ : SymbolField) (a : Nat) := (touched (trace σ 0 (a+1))).length

private theorem fresh_late (σ : SymbolField) (L : List Cell) :
    ∃ M, ∀ a, Fresh σ a → (W σ a).cell ∈ L → openingArea σ a ≤ M := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons c cs ih =>
    obtain ⟨m,bound⟩ := ih
    have once (i j : Nat) (f : Fresh σ j) (hi : (W σ i).cell = (W σ j).cell) : j ≤ i := by
      apply Nat.le_of_not_lt
      intro lt
      have hit := (W_visited_iff σ j _).mpr ⟨i,lt,hi⟩
      unfold Fresh at f
      simp [f] at hit
    by_cases seen : ∃ i, Fresh σ i ∧ (W σ i).cell = c
    · obtain ⟨i,fi,hi⟩ := seen
      refine ⟨m + openingArea σ i,?_⟩
      intro a fresh mem
      rcases List.mem_cons.mp mem with eq|rest
      · have same := Nat.le_antisymm (once i a fresh (hi.trans eq.symm))
          (once a i fi (eq.trans hi.symm))
        rw [same]; omega
      · exact Nat.le_trans (bound _ fresh rest) (Nat.le_add_right ..)
    · exact ⟨m,fun a f mem => bound a f ((List.mem_cons.mp mem).resolve_left
        (fun e => seen ⟨a,f,e⟩))⟩

theorem escape (σ : SymbolField) (R : Nat) :
    ∃ M, ∀ a, Fresh σ a → M < openingArea σ a → (R : Int) < radius (W σ a).cell := by
  let coord := (List.range (2*R+1)).map fun (i : Nat) => (i : Int)-R
  have covers (x : Int) (h : x.natAbs ≤ R) : x ∈ coord :=
    List.mem_map.mpr ⟨(x+R).toNat,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨M,old⟩ := fresh_late σ (coord.flatMap fun x => coord.map fun y => (x,y-1))
  refine ⟨M,?_⟩
  intro a f late
  apply Int.lt_of_not_ge
  intro near
  unfold radius at near
  apply Nat.not_le.mpr late
  apply old a f
  exact List.mem_flatMap.mpr ⟨(W σ a).cell.1,covers _ (by omega),
    List.mem_map.mpr ⟨(W σ a).cell.2+1,covers _ (by omega),by simp⟩⟩

/-- Pay for the step from the opening discovery separately. The trip
from the next cell to the gate costs distinct departure radii. -/
theorem gate_distance (σ : SymbolField) (a n : Nat)
    (returns : 0 < (exits gate (trace σ (a+1) n)).count .north) :
    radius (W σ a).cell ≤ ((touched (trace σ (a+1) n)).length : Int) + 1 := by
  have mem := List.count_pos_iff.mp returns
  obtain ⟨⟨c,d⟩,seen,exit⟩ := List.mem_filterMap.mp mem
  simp at exit
  obtain ⟨j,bound,atj⟩ := List.mem_iff_getElem.mp seen
  have loc : (W σ (a+1+j)).cell = gate := by
    have h := VisitOrder.trace_at σ (a+1) n j _ ((List.getElem?_eq_getElem bound).trans
      (congrArg some atj))
    exact (congrArg Prod.fst h).trans exit.1
  rw [trace_length] at bound
  let S := touched (trace σ (a+1) n)

  have cover (e : Event) (h : e ∈ trace σ (a+1) j) : e.1 ∈ S := by
    apply touched_mem
    rw [← Nat.add_sub_of_le (Nat.le_of_lt bound),trace_append]
    exact List.mem_append_left _ h
  have loss := radius_loss σ (a+1) j S cover
  rw [loc,show radius gate = 0 by decide] at loss
  have step : radius (W σ a).cell ≤ radius (W σ (a+1)).cell + 1 := by
    change radius (W σ a).cell ≤ radius (neighbour (W σ a).cell (exitSide (W σ a))) + 1
    cases exitSide (W σ a) <;> simp [radius,neighbour] <;> omega
  unfold S at loss
  omega


/-- Uniformly in the length, selecting *any* lines. No assumption about
the distribution of overflows. -/
theorem positive_spread (σ : SymbolField) (hb : BlockAligned σ) (R : Nat) :
    ∃ M, ∀ a n (ks : List LineKey), Fresh σ a → M < openingArea σ a →
      let t := trace σ (a+1) n
      let S := touched t
      0 < outside (W σ (a+1)).symbols S ks t → R ≤ S.length := by
  obtain ⟨M,far⟩ := escape σ R
  refine ⟨M,?_⟩
  intro a n ks fresh late t S pos
  have back : 0 < (exits gate t).count .north :=
    Nat.pos_of_ne_zero (fun no => Nat.ne_of_gt pos (no_return σ hb (a+1) n S ks no))
  have h := gate_distance σ a n back
  have f := far a fresh late
  unfold S t
  omega

/-- Every fixed number of charged excursions can eventually be paid
for. Any sequence of arbitrarily late exceptions needs unbounded O. -/
theorem eventual_bounded (σ : SymbolField) (hb : BlockAligned σ) (q C : Nat) :
    ∃ M, ∀ a n (ks : List LineKey), Fresh σ a → M < openingArea σ a →
      let t := trace σ (a+1) n
      let S := touched t
      let o := outside (W σ (a+1)).symbols S ks t
      o ≤ C → q*o ≤ S.length := by
  obtain ⟨M,spread⟩ := positive_spread σ hb (q*C)
  refine ⟨M,?_⟩
  intro a n ks fresh late t S o small
  by_cases zero : o = 0
  · simp [zero]
  exact Nat.le_trans (Nat.mul_le_mul_left q small)
    (spread a n ks fresh late (Nat.pos_of_ne_zero zero))

/-- Once s is large, a failure forces O² > K s. The constant K need
not be sharp. -/
theorem large_failure (q K o s : Nat) (large : q*q*K ≤ s) (bad : s < q*o) :
    K*s < o*o := by
  have h : q*(q*K) < q*o := by rw [← Nat.mul_assoc]; exact Nat.lt_of_le_of_lt large bad
  have big : q*K < o := Nat.lt_of_mul_lt_mul_left h
  have pos : 0 < o := Nat.lt_of_le_of_lt (Nat.zero_le _) big
  calc
    K*s ≤ K*(q*o) := Nat.mul_le_mul_left _ (Nat.le_of_lt bad)
    _ = q*K*o := by rw [← Nat.mul_assoc,Nat.mul_comm K q]
    _ < o*o := Nat.mul_lt_mul_of_pos_right big pos

/-- The threshold depends on the walk, q and K alone. At a large
opening even a pointwise quadratic estimate on this interval suffices.
No inference about such an estimate is made from finite data. -/
theorem eventual_of_square (σ : SymbolField) (hb : BlockAligned σ) (q K : Nat) :
    ∃ M, ∀ a n (ks : List LineKey), Fresh σ a → M < openingArea σ a →
      let t := trace σ (a+1) n
      let S := touched t
      let o := outside (W σ (a+1)).symbols S ks t
      o*o ≤ K*S.length → q*o ≤ S.length := by
  obtain ⟨M,spread⟩ := positive_spread σ hb (q*q*K)
  refine ⟨M,?_⟩
  intro a n ks fresh late t S o fit
  apply Nat.le_of_not_lt
  intro bad
  have pos : 0 < o := Nat.pos_of_ne_zero (by intro zero; simp [zero] at bad)
  exact Nat.not_lt.mpr fit (large_failure q K o _ (spread a n ks fresh late pos) bad)


/-- A separate explicit threshold in elapsed steps. This is intentionally
coarse. Every trajectory with at most R departure sites fits inside the
square of radius R about its first departure. -/
def durationLimit (R : Nat) := R * InteriorDuration.layerCap 4 (1 + (2*R)/2 + (2*R)/2)

theorem duration_spread (σ : SymbolField) (a n R : Nat)
    (long : durationLimit R < n) : R < (touched (trace σ a n)).length := by
  apply Nat.lt_of_not_ge
  intro small
  let S := touched (trace σ a n)
  let p := fun j => (W σ (a+j)).cell
  have stays (j : Nat) (lt : j < n) : p j ∈ S := by
    have b : j < (trace σ a n).length := by rwa [trace_length]
    have h := VisitOrder.trace_at σ a n j _ (List.getElem?_eq_getElem b)
    rw [show p j = (trace σ a n)[j].1 from congrArg Prod.fst h]
    exact touched_mem _ _ (List.getElem_mem b)
  have step (k : Nat) : ((p (k+1)).1 - (p k).1).natAbs ≤ 1 ∧
      ((p (k+1)).2 - (p k).2).natAbs ≤ 1 := by
    have move : p (k+1) = neighbour (p k) (exitSide (W σ (a+k))) := by
      dsimp only [p]; rw [← Nat.add_assoc]; rfl
    rw [move]; cases exitSide (W σ (a+k)) <;> simp [neighbour] <;> omega
  have bound : n ≤ S.length * InteriorDuration.layerCap 4 (1 + (2*R)/2 + (2*R)/2) := by
    apply InteriorDuration.box_duration σ a n S ((p 0).1-R) ((p 0).2-R) (2*R) (2*R) stays
    intro c mem
    obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
    obtain ⟨j,b,h⟩ := List.mem_iff_getElem.mp he
    have pos : p j = c := (congrArg Prod.fst (VisitOrder.trace_at σ a n j _
      ((List.getElem?_eq_getElem b).trans (congrArg some h)))).trans eq
    rw [trace_length] at b
    have x := coordinate_travel (fun k => (p k).1) j (S.map Prod.fst) (fun i _ => (step i).1)
      (fun i hi => List.mem_map.mpr ⟨p i,stays i (by omega),rfl⟩)
    have y := coordinate_travel (fun k => (p k).2) j (S.map Prod.snd) (fun i _ => (step i).2)
      (fun i hi => List.mem_map.mpr ⟨p i,stays i (by omega),rfl⟩)
    rw [pos,List.length_map] at x y
    change S.length ≤ R at small
    omega
  exact Nat.not_le.mpr long (Nat.le_trans bound (Nat.mul_le_mul_right _ small))

/-- For the blank walk, either a large opening area or a long interval
suffices. The only additional condition is a square bound on O relative
to the low-use pool. This also applies before the closing discovery. -/
theorem eventual_64 (K limit : Nat) :
    ∃ M, ∀ a n, Fresh blank a →
      (M < openingArea blank a ∨ durationLimit (64*64*K) < n) →
      let t := trace blank (a+1) n
      let S := touched t
      let L := touched (trace blank 0 (a+1))
      let o := outside (W blank (a+1)).symbols S (otherLines (footprintLines L)) t
      o*o ≤ K*(pool limit t).length → 64*o ≤ S.length := by
  obtain ⟨M,area⟩ := eventual_of_square blank blank_blockAligned 64 K
  refine ⟨M,?_⟩
  intro a n fresh late t S L o fit
  have few : (pool limit t).length ≤ S.length := List.length_filter_le _ _
  have sq : o*o ≤ K*S.length := Nat.le_trans fit (Nat.mul_le_mul_left K few)
  rcases late with wide|long
  · exact area a n _ fresh wide sq
  · have spread := duration_spread blank (a+1) n _ long
    exact Nat.le_of_not_lt fun bad => Nat.not_lt.mpr sq
      (large_failure 64 K o _ (Nat.le_of_lt spread) bad)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion
