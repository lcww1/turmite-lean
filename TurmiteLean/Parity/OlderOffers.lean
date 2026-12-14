import TurmiteLean.Parity.PendingSupport

/-! List every eligible supplier of an older gain. Keep a record
only when the older matches alone beat the entire inward count.
Different pieces may offer the same site. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older

open Excursion

structure Offer where
  sites : List Cell
  against : Nat
  deriving DecidableEq, Repr

def Offer.demand (o : Offer) := o.sites.length - o.against

def value (os : List Offer) := (os.map Offer.demand).sum

def suppliers (start : SymbolField) (S : List Cell) (k : LineKey)
    (p r t : List Event) :=
  (S.filter fun c => siteLine c == k).filter fun c => carriedAt start k p r t c == 1

theorem size (start : SymbolField) (S : List Cell) (k : LineKey)
    (p r t : List Event) :
    (suppliers start S k p r t).length = carried start S k p r t := by
  unfold suppliers carried
  induction S.filter (fun c => siteLine c == k) with
  | nil => rfl
  | cons c cs ih =>
    have bound : carriedAt start k p r t c ≤ 1 := by
      unfold carriedAt matchAt meets
      split <;> first | omega | split <;> omega
    by_cases h : carriedAt start k p r t c = 1 <;> simp [h,ih] <;> omega

def batches (start : SymbolField) (S : List Cell) (k : LineKey)
    (p r : List Event) (d : Nat) : List (List Event) → List Offer
  | [] => []
  | b::bs =>
    let x := entry start S k (p++r) b d
    let before := if contact k b then p++r else p
    let after := if contact k b then b else r++b
    let tail := batches start S k before after x.next bs
    let o : Offer := ⟨suppliers start S k p r b,x.back⟩
    if d = 0 ∧ 0 < o.demand then o::tail else tail

def offers (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :=
  ks.flatMap fun k => batches start S k [] [] (tolerance S k) bs

theorem batches_value (start : SymbolField) (S : List Cell) (k : LineKey)
    (p r : List Event) (d : Nat) (bs : List (List Event)) :
    value (batches start S k p r d bs) = byAge false start S k p r d bs := by
  induction bs generalizing p r d with
  | nil => rfl
  | cons b bs ih =>
    simp only [batches,byAge,Bool.false_eq_true,ite_false,Offer.demand,size]
    split
    · rw [show ∀ (o : Offer) os, value (o::os) = o.demand + value os by intros; rfl,ih]
      simp only [Offer.demand,size]
      rename_i pos
      rw [ite_eq_left pos.1]
    · rw [ih]
      by_cases h : d = 0
      · rw [ite_eq_left h]
        omega
      · rw [ite_eq_right h,Nat.zero_add]

theorem offer_value (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :
    value (offers start S ks bs) = sumAge false start S ks bs := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have h := batches_value start S k [] [] (tolerance S k) bs
    simp only [value,offers,sumAge,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih h ⊢
    omega

def Good (S : List Cell) (o : Offer) :=
  o.sites.Nodup ∧ o.sites ⊆ S ∧ o.against < o.sites.length

theorem offers_good (start : SymbolField) (S : List Cell) (nd : S.Nodup)
    (ks : List LineKey) (bs : List (List Event)) :
    ∀ o ∈ offers start S ks bs, Good S o := by
  intro o mem
  obtain ⟨k,_,h⟩ := List.mem_flatMap.mp mem
  suffices ∀ (p r : List Event) (d : Nat), o ∈ batches start S k p r d bs → Good S o from
    this [] [] _ h
  clear mem h
  induction bs with
  | nil => simp [batches]
  | cons b bs ih =>
    intro p r d seen
    rw [batches] at seen
    split at seen
    · rename_i pos
      rcases List.mem_cons.mp seen with eq | tail
      · subst o
        unfold Good
        simp only [Offer.demand] at pos
        exact ⟨(nd.filter _).filter _,fun _ hc =>
          (List.mem_filter.mp (List.mem_filter.mp hc).1).1,by dsimp; omega⟩
      · exact ih _ _ _ tail
    · exact ih _ _ _ seen

def times (c : Cell) (os : List Offer) := os.countP fun o => decide (c ∈ o.sites)
def weight (os : List Offer) := (os.map fun o => o.sites.length).sum
def opposition (os : List Offer) := (os.map Offer.against).sum

theorem balance (os : List Offer) (S : List Cell) (ok : ∀ o ∈ os, Good S o) :
    value os + opposition os = weight os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have tail := ih (fun y hy => ok _ (List.mem_cons_of_mem o hy))
    have : o.against < o.sites.length := (ok o (by simp)).2.2
    simp only [value,opposition,weight,Offer.demand,List.map_cons,List.sum_cons] at tail ⊢
    omega

theorem once {α : Type} [BEq α] [LawfulBEq α] {S : List α} {c : α} (nd : S.Nodup) (h : c ∈ S) :
    S.count c = 1 := by
  induction S with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with eq|t
    · subst c
      simp [List.count_eq_zero_of_not_mem no]
    · have ne : x ≠ c := fun eq => no (eq ▸ t)
      simp [ne,ih rest t]

private theorem column (c : Cell) (S : List Cell) (os : List Offer)
    (ok : ∀ o ∈ os, Good S o) :
    times c os = (os.flatMap Offer.sites).count c := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have tail := ih (fun y hy => ok _ (List.mem_cons_of_mem o hy))
    have nd := (ok o (by simp)).1
    by_cases h : c ∈ o.sites
    · have eq : o.sites.count c = 1 := once nd h
      simp [times,eq,h] at tail ⊢
      omega
    · simp [times,List.count_eq_zero_of_not_mem h,h] at tail ⊢
      exact tail

theorem sum_occurrences (S : List Cell) (nd : S.Nodup) (xs : List Cell) (sub : xs ⊆ S) :
    (S.map fun c => xs.count c).sum = xs.length := by
  induction xs with
  | nil =>
    suffices ∀ L : List Cell, (L.map (fun _ => (0 : Nat))).sum = 0 by simp [this]
    intro L
    induction L <;> simp_all
  | cons x xs ih =>
    have mem : x ∈ S := sub (by simp)
    have tail := ih (fun c hc => sub (List.mem_cons_of_mem x hc))
    have add (L : List Cell) : (L.map fun c => (x::xs).count c).sum =
        (L.map fun c => xs.count c).sum + L.count x := by
      induction L with
      | nil => simp
      | cons y ys hyp =>
        rw [List.map_cons,List.sum_cons,hyp,List.map_cons,List.sum_cons,List.count_cons,List.count_cons]
        by_cases eq : x = y
        · subst y; simp; omega
        · simp [eq,Ne.symm eq]; omega
    rw [add,tail,once nd mem,List.length_cons]

theorem columns (os : List Offer) (S : List Cell) (nd : S.Nodup)
    (ok : ∀ o ∈ os, Good S o) :
    (S.map fun c => times c os).sum = weight os := by
  have sub : os.flatMap Offer.sites ⊆ S := by
    intro c hc
    obtain ⟨o,h,mem⟩ := List.mem_flatMap.mp hc
    exact (ok o h).2.1 mem
  rw [show (fun c => times c os) = (fun c => (os.flatMap Offer.sites).count c) from
    funext fun c => column c S os ok]
  rw [sum_occurrences S nd _ sub]
  simp [weight,List.length_flatMap]

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older
