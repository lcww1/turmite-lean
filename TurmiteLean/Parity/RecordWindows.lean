import TurmiteLean.Parity.RecordSquare

/-! A record must beat *every* earlier boundary. Forgetting old
scores overestimates the contribution. For a fixed window length,
retaining only genuine score changes sharpens this upper bound. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record

def hurdle (b : Int) : List Int → Int
  | [] => b
  | y::xs => max y (hurdle b xs)

def gainAt (b y : Int) (previous : List Int) := (y - hurdle b previous).toNat

/-- Every suffix ending here must be positive by at least the
proposed record gain. Together with the initial tolerance this
characterizes a record of that size. -/
theorem gain_iff (b y : Int) (previous : List Int) (g : Nat) (positive : 0 < g) :
    g ≤ gainAt b y previous ↔
      b+g ≤ y ∧ ∀ z ∈ previous, z+g ≤ y := by
  induction previous with
  | nil => simp [gainAt,hurdle]; omega
  | cons x xs ih =>
    have h : g ≤ gainAt b y (x::xs) ↔ g ≤ gainAt b y xs ∧ x+g ≤ y := by
      unfold gainAt; rw [hurdle]; omega
    rw [h,ih,List.forall_mem_cons]
    exact ⟨fun ⟨⟨e,t⟩,a⟩ => ⟨e,a,t⟩,fun ⟨e,a,t⟩ => ⟨⟨e,t⟩,a⟩⟩

private theorem hurdle_le (b : Int) (p q : List Int) (sub : p ⊆ q) :
    hurdle b p ≤ hurdle b q := by
  have low : b ≤ hurdle b q ∧ ∀ z ∈ q, z ≤ hurdle b q := by
    clear sub
    induction q with
    | nil => simp [hurdle]
    | cons x xs ih =>
      simp only [hurdle,List.forall_mem_cons]
      refine ⟨by omega,by omega,?_⟩
      intro z hz
      have := ih.2 z hz
      omega
  induction p with
  | nil => exact low.1
  | cons x xs ih =>
    have a := low.2 x (sub (by simp))
    have rest := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    rw [hurdle]; omega

/-- Past scores are stored with the most recent first. -/
def estimateWith (retain : List Int → List Int) (b : Int) (past : List Int) : List Int → Nat
  | [] => 0
  | y::ys => gainAt b y (retain past) + estimateWith retain b (y::past) ys

theorem more_history (a d : List Int → List Int) (sub : ∀ p, a p ⊆ d p)
    (b : Int) (past xs : List Int) :
    estimateWith d b past xs ≤ estimateWith a b past xs := by
  induction xs generalizing past with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [estimateWith,estimateWith]
    have h := hurdle_le b _ _ (sub past)
    exact Nat.add_le_add (by unfold gainAt; omega) (ih _)

theorem exact_history (b : Int) (past xs : List Int) :
    hurdle b past + (estimateWith id b past xs : Int) = hurdle (hurdle b past) xs := by
  have shift (x h : Int) (l : List Int) : hurdle (max x h) l = max x (hurdle h l) := by
    induction l with
    | nil => rfl
    | cons z zs ih => rw [hurdle,ih,hurdle]; omega
  induction xs generalizing past with
  | nil => simp [hurdle,estimateWith]
  | cons y ys ih =>
    have h := ih (y::past)
    rw [hurdle,shift] at h
    rw [estimateWith,hurdle]
    simp only [gainAt,id_eq]
    omega

/-- Consecutive equal scores carry no additional information. -/
def changes : List Int → List Int
  | [] => []
  | x::xs => if xs.head? = some x then changes xs else x::changes xs

private theorem compression (p : List Int) :
    changes p ⊆ p ∧ ∀ w, p.take w ⊆ (changes p).take w := by
  induction p with
  | nil => simp [changes]
  | cons x xs ih =>
    rw [changes]
    split
    · rename_i eq
      refine ⟨fun _ m => List.mem_cons_of_mem _ (ih.1 m),?_⟩
      intro w
      apply List.Subset.trans _ (ih.2 w)
      cases w with
      | zero => exact List.Subset.refl _
      | succ w =>
        intro z hz
        rw [List.take_succ_cons] at hz
        rcases List.mem_cons.mp hz with rfl|m
        · cases xs with
          | nil => simp at eq
          | cons y ys => simp at eq; simp [eq]
        · apply (List.take_sublist w (xs.take (w+1))).subset
          simpa [List.take_take,Nat.min_eq_left (Nat.le_succ w),Nat.min_eq_right (Nat.le_succ w)] using m
    · refine ⟨List.cons_subset_cons _ ih.1,?_⟩
      intro w
      cases w with
      | zero => exact List.Subset.refl _
      | succ w =>
        rw [List.take_succ_cons,List.take_succ_cons]
        exact List.cons_subset_cons _ (ih.2 w)


def window (w : Nat) (xs : List Int) := xs.take w
def changing (w : Nat) (xs : List Int) := (changes xs).take w

private theorem levels_max (b : Int) (f : List Event → Int) (p : List Event)
    (bs : List (List Event)) :
    hurdle b (levels f p bs) = max b (boundaries f p bs) := by
  induction bs generalizing p with
  | nil => simp only [levels,hurdle,boundaries]; omega
  | cons x xs ih => rw [levels,hurdle,ih,boundaries]; omega

def windowCost (retain : List Int → List Int) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event)) :=
  (ks.map fun k =>
    estimateWith retain (tolerance S k) [] (levels (score start S k) [] bs)).sum

theorem full_cost (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :
    windowCost id start S ks bs = lower start S ks bs := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have exact := exact_history (tolerance S k) [] (levels (score start S k) [] bs)
    rw [hurdle,levels_max] at exact
    simp only [windowCost,lower,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem window_bounds (w : Nat) (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :
    lower start S ks bs ≤ windowCost (changing w) start S ks bs ∧
    windowCost (changing w) start S ks bs ≤ windowCost (window w) start S ks bs := by
  rw [← full_cost]
  have cover (p : List Int) : changing w p ⊆ id p :=
    List.Subset.trans (List.take_sublist w (changes p)).subset (compression p).1
  have tight (p : List Int) : window w p ⊆ changing w p := (compression p).2 w
  induction ks with
  | nil => simp [windowCost]
  | cons k ks ih =>
    let z := levels (score start S k) [] bs
    have a := more_history _ _ cover (tolerance S k) [] z
    have b := more_history _ _ tight (tolerance S k) [] z
    simp only [windowCost,List.map_cons,List.sum_cons] at ih ⊢
    exact ⟨Nat.add_le_add a ih.1,Nat.add_le_add b ih.2⟩

/-- A sufficient estimate using the selected return comparisons in
place of the exact record count. Only the comparison history is
truncated. Full pairing phases, scores and tolerances are retained. -/
theorem square_of_changes (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) (w : Nat) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    let X := windowCost (changing w) start S ks bs + extra start S ks bs
    let O := outside start S ks t
    let s := (Excursion.pool 32 t).length
    X*X ≤ 40*s → O*O ≤ 40*s := by
  intro t S start bs X O s h
  have ⟨eq,le,_⟩ := components σ hb a n ks
  rw [eq] at le
  have cap : O ≤ X :=
    Nat.le_trans le (Nat.add_le_add_right (window_bounds w start S ks bs).1 _)
  exact Nat.le_trans (Nat.mul_le_mul cap cap) h

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record
