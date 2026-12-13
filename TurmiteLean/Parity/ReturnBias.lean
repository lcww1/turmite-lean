import TurmiteLean.Parity.ReturnValleys

/-! Apply the matching bound to actual boundary scores. The capacity
belongs to a line and is fixed for the entire interval. A capacity of
at least twice the tolerance sandwiches this cost between the sampled
peak excess and the full physical overflow. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias

def levels (f : List Event → Int) (p : List Event) : List (List Event) → List Int
  | [] => [f p]
  | b::bs => f p :: levels f (p++b) bs

theorem maximum (f : List Event → Int) (p : List Event) (bs : List (List Event)) :
    boundaries f p bs ∈ levels f p bs ∧
    ∀ z ∈ levels f p bs, z ≤ boundaries f p bs := by
  induction bs generalizing p with
  | nil => simp [boundaries,levels]
  | cons b bs ih =>
    have ⟨mem,bound⟩ := ih (p++b)
    rw [boundaries,levels]
    constructor
    · rcases Int.le_total (f p) (boundaries f (p++b) bs) with h|h
      · rw [Int.max_eq_right h]; exact List.mem_cons_of_mem _ mem
      · rw [Int.max_eq_left h]; simp
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · omega
      have := bound z hz
      omega

theorem exact_boundary (c : Nat) (f : List Event → Int) (bs : List (List Event))
    (initial : f [] = 0) :
    (unpaid c (levels f [] bs) : Int) = boundaries f [] bs ↔
    Shallow c (0 :: levels f [] bs) := by
  have zero : 0 ∈ levels f [] bs := by cases bs <;> simp [levels,initial]
  obtain ⟨mem,ub⟩ := maximum f [] bs
  have lo := ub 0 zero
  let h := (boundaries f [] bs).toNat
  have eq : boundaries f [] bs = (h : Int) := by unfold h; omega
  rw [eq] at mem ub ⊢
  obtain ⟨p,q,split⟩ := List.mem_iff_append.mp mem
  rw [split] at ub ⊢
  rw [Int.ofNat_inj]
  exact valleys c h p q (fun z hz => ub z (List.mem_append_left _ hz))
    (fun z hz => ub z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)))

def one (c : Nat) (start : SymbolField) (S : List Cell) (k : LineKey)
    (bs : List (List Event)) :=
  unpaid c (levels (score start S k) [] bs) - tolerance S k

def bill (caps : LineKey → Nat) (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :=
  (ks.map fun k => one (caps k) start S k bs).sum

theorem estimate (caps : LineKey → Nat) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event)) :
    lower start S ks bs ≤ bill caps start S ks bs := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    have high := (maximum (score start S k) [] bs).1
    have h := dominates (caps k) empty _ _ high
    simp only [lower,bill,List.map_cons,List.sum_cons,one,unpaid] at ih ⊢
    omega

theorem estimate_exact (caps : LineKey → Nat) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event))
    (small : ∀ k ∈ ks, Shallow (caps k) (0 :: levels (score start S k) [] bs)) :
    lower start S ks bs = bill caps start S ks bs := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have high := (exact_boundary (caps k) (score start S k) bs (score_nil start S k)).mpr
      (small k (by simp))
    have rest := ih (fun _ m => small _ (List.mem_cons_of_mem _ m))
    simp only [lower,bill,List.map_cons,List.sum_cons,one] at rest ⊢
    omega

/-- Compare to the physical ledger along the same prefixes. Its inward
counter can cover all losses of retained credit. Its outward counter
plus the initial tolerance can cover all unmatched gains. -/
private theorem compare_book (start : SymbolField) (S : List Cell) (k : LineKey)
    (c : Nat) (cap : 2*tolerance S k ≤ c) (p : List Event) (bs : List (List Event))
    (x : Account)
    (u : x.unpaid ≤ outward k (book start S k p) + tolerance S k)
    (l : x.lost ≤ inward k (book start S k p)) :
    (run c x (levels (score start S k) p bs)).unpaid ≤
      outward k (book start S k (p++bs.flatten)) + tolerance S k := by
  induction bs generalizing x p with
  | nil =>
    simp only [levels,run,List.flatten_nil,List.append_nil]
    have h := adjusted_le start S k p []
    rw [List.append_nil,adjusted] at h
    simp only [Account.read]
    omega
  | cons b bs ih =>
    rw [levels,run,List.flatten_cons,← List.append_assoc]
    have inc := line_mono start S k p b
    have fit := book_fits start S k p
    unfold Ledger.fits at fit
    have up : score start S k p + (inward k (book start S k p) : Int) ≤
        (outward k (book start S k p) : Int) + tolerance S k := by
      cases pol : toward k <;> simp [score,orient,inward,outward,pol] <;> omega
    have down : (outward k (book start S k p) : Int) - score start S k p ≤
        (inward k (book start S k p) : Int) + tolerance S k := by
      cases pol : toward k <;> simp [score,orient,inward,outward,pol] <;> omega
    apply ih <;> simp only [Account.read] <;> omega

theorem bill_le_overflow (caps : LineKey → Nat) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event)) (cap : ∀ k ∈ ks, 2*tolerance S k ≤ caps k) :
    bill caps start S ks bs ≤ outside start S ks bs.flatten := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    have rest := ih (fun _ m => cap _ (List.mem_cons_of_mem _ m))
    have line := compare_book start S k _ (cap k (by simp)) [] bs empty (Nat.zero_le _) (Nat.zero_le _)
    rw [List.nil_append] at line
    simp only [bill,one,unpaid,outside,List.map_cons,List.sum_cons] at rest ⊢
    omega


/-- Unconditional bounds at all physical returns, with the partial
opening and closing lap pieces included. -/
theorem physical (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) (ks : List LineKey)
    (caps : LineKey → Nat) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    (∀ k ∈ ks, 2*tolerance S k ≤ caps k) →
    lower start S ks bs ≤ bill caps start S ks bs ∧
    bill caps start S ks bs ≤ outside start S ks t := by
  intro t S start bs cap
  have h := bill_le_overflow caps start S ks bs cap
  rw [show bs.flatten = t from (partition_spec σ hb a n).1] at h
  exact ⟨estimate _ _ _ _ _,h⟩

/-- Use first exits to compute the boundary drift without inspecting
the order of completions inside a lap piece. -/
def firstMatches (v : Int) (start : SymbolField) (S : List Cell) (k : LineKey)
    (p b : List Event) :=
  ((S.filter fun c => siteLine c == k).map fun c =>
    meets v (pending (start c) (exits c p)) (exits c b)).sum

open Excursion in
theorem lap_drift (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (k : LineKey) (p b : List Event) (piece : LapPiece σ hb b) :
    let v := outsideSign k
    score start S k (p++b) - score start S k p =
      (firstMatches v start S k p b : Int) - firstMatches (-v) start S k p b := by
  have ok := lap_piece_nodup σ hb b piece
  obtain ⟨i,j,n,_,eq⟩ := piece
  have phys : ∀ e ∈ b, siteLine e.1 = axisKey e := by rw [eq]; exact physical_key σ _ _
  have add (v : Int) : tally v start S k (p++b) =
      tally v start S k p + firstMatches v start S k p b := by
    unfold tally firstMatches
    induction S.filter (fun c => siteLine c == k) with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [show exits c (p++b) = exits c p ++ exits c b by simp [exits],
        first_exit _ _ _ _ (distinct_signs c b ok phys),ih]
      omega
  have a := add 1
  have d := add (-1)
  cases pol : toward k <;> simp [score,tally_score,outsideSign,orient,pol] <;> omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias
