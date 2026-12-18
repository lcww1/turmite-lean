import TurmiteLean.Parity.HeightLimit

/-! Retrospective height at a prefix with its own touched population.
The two raw maxima do not depend on the width. A new site can lower
the height on just one line and can remove at most two units. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights

structure Maxima where
  low : Int := 0
  top : Int := 0
  rise : Int := 0

def Maxima.update (m : Maxima) (y : Int) (take : Bool) : Maxima :=
  ⟨min m.low y, if take then max m.top y else m.top,
    if take then max m.rise (y-m.low) else m.rise⟩

def Maxima.value (m : Maxima) (b : Nat) :=
  max (m.top-b).toNat (m.rise-2*(b:Int)).toNat

theorem Maxima.release (m : Maxima) (b : Nat) :
    let h := m.value b
    let v := m.value (b+1)
    v ≤ h ∧ h ≤ v+2 ∧ (0 < h → v < h) := by
  dsimp only [Maxima.value]; omega

variable (start : SymbolField) (S : List Cell) (k : LineKey)

def maxima (p : List Event) :=
  history ({} : Maxima) (fun m u e =>
    m.update (Peak.score start S k (u++[e])) (decide (landing e < 512 ∧
      Peak.score start S k u < Peak.score start S k (u++[e])))) p

theorem maxima_eq (p : List Event) :
    let m := maxima start S k p
    let r := swing start S k p
    m.low = r.low ∧ m.value (tolerance S k) = r.height := by
  rw [← List.reverse_reverse p]
  generalize p.reverse = xs
  induction xs with
  | nil =>
    change (0:Int) = 0 ∧ ({} : Maxima).value (tolerance S k) = 0
    simp [Maxima.value]; omega
  | cons e es ih =>
    rw [List.reverse_cons,next_swing,maxima,history_step]
    simp only [maxima,Maxima.update,Maxima.value,Swing.next,room,gain] at ih ⊢
    split <;> omega

theorem fresh_suffix (p t : List Event) :
    ∃ X : List Cell, touched (p++t) = touched p ++ X ∧ ∀ x ∈ X, x ∉ touched p := by
  have h : ∃ X : List Cell, touched (p++t) = touched p ++ X := by
    unfold touched
    rw [List.map_append,List.eraseDups_append]
    exact ⟨_,rfl⟩
  obtain ⟨X,eq⟩ := h
  have clean : (touched (p++t)).Nodup := distinct_keys _
  rw [eq,List.nodup_append] at clean
  exact ⟨X,eq,fun x hx m => clean.2.2 x m x hx rfl⟩

private theorem untouched_exits (p : List Event) (x : Cell) (h : x ∉ touched p) :
    exits x p = [] := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ bad
  obtain ⟨⟨y,f⟩,m,eq⟩ := List.mem_filterMap.mp hd
  simp at eq
  exact h (eq.1 ▸ touched_mem p (y,f) m)

private theorem score_more (X : List Cell) (p : List Event)
    (new : ∀ x ∈ X, x ∉ touched p) :
    Peak.score start (S++X) k p = Peak.score start S k p := by
  have zero : completedLine start X k p = 0 := by
    unfold completedLine
    induction X with
    | nil => rfl
    | cons c cs ih =>
      have fresh := untouched_exits p c (new _ (by simp))
      have rest := ih (fun x m => new x (List.mem_cons_of_mem _ m))
      have h : completed (start c) (exits c p) = 0 := by
        rw [fresh]; unfold completed; split <;> rfl
      simp only [List.filter_cons]
      split <;> simp [rest,h]
  have add : completedLine start (S++X) k p =
      completedLine start S k p + completedLine start X k p := by
    simp [completedLine,List.sum_append]
  simp [Peak.score,add,zero]

theorem stable_maxima (X : List Cell) (p : List Event)
    (new : ∀ x ∈ X, x ∉ touched p) :
    maxima start (S++X) k p = maxima start S k p := by
  rw [← List.reverse_reverse p] at new ⊢
  generalize p.reverse = xs at new ⊢
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [List.reverse_cons] at new ⊢
    have earlier : ∀ x ∈ X, x ∉ touched es.reverse := by
      obtain ⟨U,eq,_⟩ := fresh_suffix es.reverse [e]
      rw [eq] at new
      exact fun x h m => new x h (List.mem_append_left _ m)
    have old := ih earlier
    unfold maxima at old ⊢
    rw [history_step,history_step]
    simp only [old,score_more start S k X _ new,score_more start S k X _ earlier]

/-- A single opportunity assessed with two tolerances. -/
theorem growth_discount (p t : List Event) :
    let b := tolerance (touched p) k
    let B := tolerance (touched (p++t)) k
    let h := (swing start (touched p) k p).height
    let old := (swing start (touched (p++t)) k p).height
    old ≤ h ∧ h ≤ old + 2*(B-b) ∧ old + min h (B-b) ≤ h := by
  obtain ⟨X,eq,new⟩ := fresh_suffix p t
  have stable := stable_maxima start (touched p) k X p new
  rw [← eq] at stable
  have le : tolerance (touched p) k ≤ tolerance (touched (p++t)) k := by
    have := grow p t k
    unfold tolerance; omega
  dsimp only
  rw [← (maxima_eq start (touched p) k p).2,
      ← (maxima_eq start (touched (p++t)) k p).2,stable]
  unfold Maxima.value
  omega

/-- Future expansion can retroactively erase at most two units per
new site in total. The line set must contain no duplicates. -/
theorem aggregate_growth (ks : List LineKey) (nd : ks.Nodup) (p t : List Event) :
    let v := U start (touched p) ks p
    let old := U start (touched (p++t)) ks p
    let width := U start (touched (p++t)) ks (p++t)
    let fresh := (touched (p++t)).length - (touched p).length
    old ≤ v ∧ v ≤ old + 2*fresh ∧ v ≤ width + 2*fresh := by
  obtain ⟨X,eq,_⟩ := fresh_suffix p t
  have sum (keys : List LineKey) :
      U start (touched (p++t)) keys p ≤ U start (touched p) keys p ∧
      U start (touched p) keys p ≤ U start (touched (p++t)) keys p +
        2*(keys.map (capacity X)).sum := by
    induction keys with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons i is ih =>
      have discount := growth_discount start i p t
      have add : capacity (touched (p++t)) i = capacity (touched p) i + capacity X i := by
        simp [eq,capacity]
      have limit : tolerance (touched (p++t)) i - tolerance (touched p) i ≤ capacity X i := by
        unfold tolerance
        omega
      simp only [U,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have pay := sum ks
  have support := capacity_total X ks nd
  have mono := total_mono start (touched (p++t)) ks p t
  have len := congrArg List.length eq
  rw [List.length_append] at len
  dsimp only
  omega

/-- A large prefix failure cannot be repaired by an arbitrarily
small extension. This gives a lower bound on additional sites,
conditional on the completed interval satisfying the square test. -/
theorem repair (ks : List LineKey) (nd : ks.Nodup) (p t : List Event) (r : Nat) :
    let s := (touched p).length
    let v := U start (touched p) ks p
    let h := U start (touched (p++t)) ks (p++t)
    30*(s+r) < (v-2*r)*(v-2*r) →
      h*h ≤ 30*(touched (p++t)).length → s+r < (touched (p++t)).length := by
  intro s v h deficit closing
  apply Nat.lt_of_not_ge
  intro small
  have growth := (aggregate_growth start ks nd p t).2.2
  have bound : v-2*r ≤ h := by dsimp only [v,h,s] at *; omega
  have := Nat.mul_le_mul bound bound
  omega

/-- Exact numerical edge of the tightest measured prefix. A further
unit would need at least 54 additional sites to pass at that clock. -/
theorem tight_prefix :
    2755*2755 ≤ 30*253131 ∧ 30*(253131+53) < 2756*2756 ∧
      2756*2756 ≤ 30*(253131+54) := by decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights
