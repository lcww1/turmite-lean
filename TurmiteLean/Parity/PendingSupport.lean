import TurmiteLean.Parity.PendingContact

/-! Same-parity contacts force spatial expansion relative to the
previous contact on the line. The new sites may have been visited
earlier in the gap. No global discovery is being asserted. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival

open Excursion

/-- Sites touched now and absent from the previous contact. -/
def added (S : List Cell) (k : LineKey) (r t : List Event) :=
  ((S.filter fun c => siteLine c == k).filter fun c =>
    decide (exits c r = [] ∧ exits c t ≠ [])).length

def commonSites (S : List Cell) (k : LineKey) (r t : List Event) :=
  ((S.filter fun c => siteLine c == k).filter fun c =>
    decide (exits c r ≠ [] ∧ exits c t ≠ [])).length

theorem support_bounds (start : SymbolField) (S : List Cell) (k : LineKey)
    (p r t : List Event) :
    carried start S k p r t ≤ added S k r t ∧
    opened start S k p r t ≤ commonSites S k r t := by
  unfold carried opened added commonSites
  induction S.filter (fun c => siteLine c == k) with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons c cs ih =>
    have cap (q : List Event) : matchAt start k q t c ≤ 1 := by
      unfold matchAt meets
      split <;> omega
    have a := cap p
    have b := cap (p++r)
    by_cases h : exits c r = [] <;> by_cases z : exits c t = []
    · simp [carriedAt,h,z,matchAt,meets] at ih ⊢
      omega
    · simp [carriedAt,h,z] at ih ⊢
      omega
    · simp [carriedAt,h,z,matchAt,meets] at ih ⊢
      omega
    · simp [carriedAt,h,z] at ih ⊢
      omega

/-- After an even separation, every opposing match costs two
additional sites outside the support of the previous contact. -/
theorem expansion (σ : SymbolField) (hb : BlockAligned σ) (S : List Cell)
    (k : LineKey) (a n r m l i j : Nat)
    (prior : Within σ hb (a+n) r i) (later : Within σ hb (a+n+r+m) l j)
    (miss : contact k (trace σ (a+n+r) m) = false) (same : i%2 = j%2) :
    let b := trace σ (a+n) r
    let t := trace σ (a+n+r+m) l
    let x := entry (W σ a).symbols S k (trace σ a (n+(r+m))) t 0
    x.out + x.back ≤ added S k b t ∧
      (0 < charge x → charge x + 2*x.back ≤ added S k b t) := by
  intro b t x
  let p := trace σ a (n+(r+m))
  let f := fun c v => meets v (pending ((W σ a).symbols c) (exits c p)) (exits c t)
  let v := outsideSign k
  have one (c : Cell) (key : siteLine c = k) :
      f c v + f c (-v) ≤ (if exits c b = [] ∧ exits c t ≠ [] then 1 else 0) := by
    by_cases prev : exits c b = []
    · by_cases now : exits c t = []
      · simp [f,meets,now]
      have diff : v ≠ -v := by unfold v outsideSign; split <;> decide
      simp only [f,meets,prev]
      grind
    · have hit : exits c (trace σ (a+n) (r+m)) ≠ [] := by
        rw [trace_append σ (a+n) r m]
        intro h
        have eq : exits c b ++ exits c (trace σ (a+n+r) m) = [] := by simpa [exits,b] using h
        exact prev (List.append_eq_nil_iff.mp eq).1
      have zero (w : Int) : f c w = 0 := blocked σ hb k a n r m l i j prior later miss same c key hit w
      rw [zero,zero]
      omega
  have sum (L : List Cell) (ok : ∀ c ∈ L, siteLine c = k) :
      (L.map (fun c => f c v)).sum + (L.map (fun c => f c (-v))).sum ≤
        (L.filter fun c => decide (exits c b = [] ∧ exits c t ≠ [])).length := by
    induction L with
    | nil => exact Nat.le_refl _
    | cons c cs ih =>
      have step := one c (ok c (by simp))
      have tail := ih (fun z h => ok z (List.mem_cons_of_mem c h))
      simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq]
      by_cases yes : exits c b = [] ∧ exits c t ≠ []
      · rw [ite_eq_left yes] at step ⊢
        rw [List.length_cons]
        omega
      · rw [ite_eq_right yes] at step ⊢
        omega
  have bound : x.out + x.back ≤ added S k b t :=
    sum (S.filter fun c => siteLine c == k) (by simp)
  have d : x.deficit = 0 := rfl
  simp only [charge,d,ite_true,rise]
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival
