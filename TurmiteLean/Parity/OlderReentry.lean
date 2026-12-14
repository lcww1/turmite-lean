import TurmiteLean.Parity.OlderOffers

/-! Each older offer consumes two reads at the same site and
one return after a missed contact with its line. The time bound
uses the physical lap property. The support bound uses no signs. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older

open Excursion

/-- The prefix p ends just before the last line contact. A re-entry
visits c now, having visited it before that contact and missed it
throughout the remainder r of the past. -/
def reentries (k : LineKey) (c : Cell) (p r : List Event) : List (List Event) → Nat
  | [] => 0
  | b::bs =>
    let before := if contact k b then p++r else p
    let after := if contact k b then b else r++b
    (if exits c p ≠ [] ∧ exits c r = [] ∧ exits c b ≠ [] then 1 else 0) +
      reentries k c before after bs

private theorem necessary (start : SymbolField) (S : List Cell) (k : LineKey)
    (p r b : List Event) (c : Cell) (offer : c ∈ suppliers start S k p r b) :
    siteLine c = k ∧ exits c p ≠ [] ∧ exits c r = [] ∧ exits c b ≠ [] ∧
    meets (outsideSign k) (pending (start c) (exits c (p++r))) (exits c b) = 1 := by
  obtain ⟨mem,hit⟩ := List.mem_filter.mp offer
  have line : siteLine c = k := by simpa using (List.mem_filter.mp mem).2
  have one : carriedAt start k p r b c = 1 := by simpa using hit
  unfold carriedAt at one
  split at one
  · rename_i empty
    have same : exits c (p++r) = exits c p := by simp [exits] at empty ⊢; exact empty
    rw [same]
    unfold matchAt at one
    refine ⟨line,?_,empty,?_,one⟩
    · intro h
      simp [meets,pending,h,leftover] at one
    · intro h
      simp [meets,h] at one
  · omega

theorem support (start : SymbolField) (S : List Cell) (k : LineKey)
    (p r : List Event) (d : Nat) (bs : List (List Event)) (c : Cell) :
    times c (batches start S k p r d bs) ≤ reentries k c p r bs := by
  induction bs generalizing p r d with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    let before := if contact k b then p++r else p
    let after := if contact k b then b else r++b
    have tail := ih before after (entry start S k (p++r) b d).next
    unfold times before after at tail
    rw [batches,reentries]
    split
    · rw [times,List.countP_cons]
      by_cases hit : c ∈ suppliers start S k p r b
      · obtain ⟨_,prev,none,now,_⟩ := necessary start S k p r b c hit
        rw [ite_eq_left (show exits c p ≠ [] ∧ exits c r = [] ∧ exits c b ≠ [] from ⟨prev,none,now⟩)]
        simp only [hit,decide_true,ite_true]
        omega
      · simp only [hit,decide_false,Bool.false_eq_true,ite_false]
        omega
    · unfold times
      omega

theorem consumption (σ : SymbolField) (hb : BlockAligned σ)
    (start : SymbolField) (S : List Cell) (k : LineKey)
    (p r : List Event) (d : Nat) (bs : List (List Event)) (c : Cell)
    (pieces : ∀ b ∈ bs, LapPiece σ hb b) :
    times c (batches start S k p r d bs) +
        aligned (outsideSign k) (start c) (exits c (p++r)) ≤
      aligned (outsideSign k) (start c) (exits c (p++r++bs.flatten)) := by
  induction bs generalizing p r d with
  | nil => simp [times,batches]
  | cons b bs ih =>
    have piece := pieces b (by simp)
    have ok := lap_piece_nodup σ hb b piece
    obtain ⟨_,_,_,_,eq⟩ := piece
    have keys : ∀ e ∈ b, siteLine e.1 = axisKey e := by rw [eq]; exact physical_key σ _ _
    have inc := first_exit (outsideSign k) (start c) (exits c (p++r)) (exits c b)
      (distinct_signs c b ok keys)
    rw [← show exits c ((p++r)++b) = exits c (p++r) ++ exits c b by simp [exits]] at inc
    let before := if contact k b then p++r else p
    let after := if contact k b then b else r++b
    have tail := ih before after (entry start S k (p++r) b d).next
      (fun u hu => pieces u (List.mem_cons_of_mem b hu))
    have preEq : before++after = (p++r)++b := by
      unfold before after
      split <;> simp
    rw [preEq,inc,List.append_assoc (p++r) b bs.flatten] at tail
    unfold before after times at tail
    rw [List.flatten_cons]
    rw [batches]
    split
    · rw [times,List.countP_cons]
      by_cases hit : c ∈ suppliers start S k p r b
      · have paid := (necessary start S k p r b c hit).2.2.2.2
        simp only [hit,decide_true,ite_true]
        omega
      · simp only [hit,decide_false,Bool.false_eq_true,ite_false]
        omega
    · unfold times
      omega

private theorem other (start : SymbolField) (S : List Cell) (k : LineKey)
    (p r : List Event) (d : Nat) (bs : List (List Event)) (c : Cell)
    (away : siteLine c ≠ k) :
    times c (batches start S k p r d bs) = 0 := by
  induction bs generalizing p r d with
  | nil => rfl
  | cons b bs ih =>
    have miss : c ∉ suppliers start S k p r b :=
      fun h => away (necessary start S k p r b c h).1
    rw [batches]
    split
    · simp [times,miss] at ih ⊢
      apply ih
    · apply ih

private theorem bound (v : Int) (ds : List Side) :
    2*pairs v ds ≤ (ds.map directionSign).count v := by
  match ds with
  | [] => exact Nat.le_refl _
  | [_] => exact Nat.zero_le _
  | a::b::ds =>
    have := bound v ds
    rw [pairs,List.map_cons,List.map_cons,List.count_cons,List.count_cons]
    by_cases a1 : directionSign a = v <;> by_cases b1 : directionSign b = v <;>
      simp [a1,b1] <;> omega

private theorem two_reads (v : Int) (s : Symbol) (xs : List Side) :
    2*aligned v s xs ≤ (xs.map directionSign).count v := by
  unfold aligned
  split
  · exact bound v xs
  · cases xs with
    | nil => exact Nat.le_refl _
    | cons d ds =>
      have := bound v ds
      rw [List.drop_succ_cons,List.drop_zero,List.map_cons,List.count_cons]
      omega

def launches (c : Cell) (t : List Event) :=
  ((exits c t).map directionSign).count (outsideSign (siteLine c))

theorem outward_bound (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (ks : List LineKey) (keys : ks.Nodup) (bs : List (List Event))
    (pieces : ∀ b ∈ bs, LapPiece σ hb b) (c : Cell) :
    times c (offers start S ks bs) ≤
      min (reentries (siteLine c) c [] [] bs) (launches c bs.flatten / 2) := by
  have absent (ls : List LineKey) (miss : siteLine c ∉ ls) :
      times c (offers start S ls bs) = 0 := by
    induction ls with
    | nil => rfl
    | cons k ls ih =>
      simp only [List.mem_cons,not_or] at miss
      have h := other start S k [] [] (tolerance S k) bs c miss.1
      have t := ih miss.2
      simp only [times,offers,List.flatMap_cons,List.countP_append] at h t ⊢
      omega
  induction ks with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp keys
    have eq : times c (offers start S (k::ks) bs) =
        times c (batches start S k [] [] (tolerance S k) bs) +
        times c (offers start S ks bs) := by simp [times,offers]
    rw [eq]
    by_cases hit : siteLine c = k
    · subst k
      rw [absent ks ne,Nat.add_zero]
      have a := support start S (siteLine c) [] [] (tolerance S (siteLine c)) bs c
      have b := consumption σ hb start S (siteLine c) [] [] (tolerance S (siteLine c)) bs c pieces
      have d := two_reads (outsideSign (siteLine c)) (start c) (exits c bs.flatten)
      simp only [List.nil_append] at b
      unfold launches
      omega
    · rw [other _ _ _ _ _ _ _ _ hit,Nat.zero_add]
      exact ih nd

theorem load_bound (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (ks : List LineKey) (keys : ks.Nodup) (bs : List (List Event))
    (pieces : ∀ b ∈ bs, LapPiece σ hb b) (c : Cell) :
    times c (offers start S ks bs) ≤
      min (reentries (siteLine c) c [] [] bs) ((exits c bs.flatten).length / 2) := by
  have h := outward_bound σ hb start S ks keys bs pieces c
  have le : launches c bs.flatten ≤ (exits c bs.flatten).length := by
    unfold launches
    rw [List.count_eq_countP,List.countP_eq_length_filter]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (List.length_map _))
  omega

/-- Preserve the number of inward matches on just the positive
older records when summing over the actual departure sites. -/
theorem physical (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) (keys : ks.Nodup) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    let os := offers start S ks bs
    let V := sumAge false start S ks bs
    V + opposition os = (S.map fun c => times c os).sum ∧
    V + opposition os ≤ (S.map fun c =>
      min (reentries (siteLine c) c [] [] bs) ((exits c t).length / 2)).sum ∧
    ∀ c ∈ pool 32 t, times c os ≤ 16 := by
  intro t S start bs os V
  have nd : S.Nodup := distinct_keys _
  have ok := offers_good start S nd ks bs
  have eq : V + opposition os = (S.map fun c => times c os).sum := by
    rw [columns os S nd ok,← balance os S ok]
    exact congrArg (· + opposition os) (offer_value start S ks bs).symm
  have boundAt (c : Cell) : times c os ≤
      min (reentries (siteLine c) c [] [] bs) ((exits c t).length / 2) := by
    have flat : bs.flatten = t := (partition_spec σ hb a n).1
    rw [← flat]
    exact load_bound σ hb start S ks keys bs (partition_spec σ hb a n).2 c
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    suffices ∀ L : List Cell, (L.map fun c => times c os).sum ≤
        (L.map fun c => min (reentries (siteLine c) c [] [] bs)
          ((exits c t).length / 2)).sum from this S
    intro L
    induction L with
    | nil => exact Nat.le_refl _
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (boundAt c) ih
  · intro c h
    have small : (exits c t).length ≤ 32 := of_decide_eq_true (List.mem_filter.mp h).2
    have := boundAt c
    omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older
