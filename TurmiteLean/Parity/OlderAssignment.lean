import TurmiteLean.Parity.OlderReentry

/-! Distinct suppliers and forced reuse. A full choice of suppliers
gives a lower bound on the number of distinct sites one can use.
A cover of the options of selected records gives an upper bound.
When the two agree, the minimum amount of reuse is certified. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older

open Excursion

/-- Restrict each record to chosen sites. Ask for as much of the
original demand as can be met on those sites locally. -/
def restrict (test : Cell → Bool) (o : Offer) : Offer :=
  let sites := o.sites.filter test
  ⟨sites,sites.length - o.demand⟩

def heavyCost (test : Cell → Bool) (os : List Offer) :=
  (os.map fun o => (o.sites.filter fun c => !test c).length - o.against).sum

theorem restrict_demand (test : Cell → Bool) (o : Offer) :
    (restrict test o).demand = min o.demand (o.sites.filter test).length := by
  change (o.sites.filter test).length - ((o.sites.filter test).length - o.demand) = _
  omega

theorem restricted_balance (test : Cell → Bool) (os : List Offer) :
    value os = value (os.map (restrict test)) + heavyCost test os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have both (xs : List Cell) : (xs.filter test).length +
        (xs.filter fun c => !test c).length = xs.length := by
      induction xs with
      | nil => rfl
      | cons c cs tail => cases h : test c <;> simp [h] <;> omega
    have eq := both o.sites
    simp only [value,heavyCost,List.map_cons,List.sum_cons,restrict_demand] at ih ⊢
    unfold Offer.demand at *
    omega

/-- At each record select exactly its demand, with no repetitions
inside that record. A site can be selected again at later records. -/
def Valid (o : Offer) (cs : List Cell) : Prop :=
  cs.Nodup ∧ cs ⊆ o.sites ∧ cs.length = o.demand

inductive Draw : List Offer → List Cell → Prop where
  | nil : Draw [] []
  | cons {o os cs ds} : Valid o cs → Draw os ds → Draw (o::os) (cs++ds)

theorem Draw.size {os : List Offer} {xs : List Cell} (h : Draw os xs) :
    xs.length = value os := by
  induction h with
  | nil => rfl
  | cons valid _ ih => simp [value,valid.2.2] at ih ⊢; exact ih

/-- When all options of a record lie in C, none of its units
can require a site outside C. Other records cost at most their demand. -/
def uncovered (C : List Cell) (o : Offer) :=
  if o.sites.all (fun c => C.contains c) then 0 else o.demand

def ceiling (C : List Cell) (os : List Offer) :=
  C.length + (os.map (uncovered C)).sum

theorem Draw.upper {os : List Offer} {xs : List Cell} (h : Draw os xs) (C : List Cell) :
    xs.eraseDups.length ≤ ceiling C os := by
  have aux : ∃ ys : List Cell, xs ⊆ C++ys ∧ ys.length ≤ (os.map (uncovered C)).sum := by
    induction h with
    | nil => exact ⟨[],by simp,by simp⟩
    | @cons o os cs ds chosen _ ih =>
      obtain ⟨ys,sub,le⟩ := ih
      simp only [List.map_cons,List.sum_cons,uncovered]
      split
      · rename_i all
        refine ⟨ys,?_,by omega⟩
        intro c mem
        rcases List.mem_append.mp mem with a|b
        · have := List.all_eq_true.mp all c (chosen.2.1 a)
          exact List.mem_append.mpr (.inl (by simpa using this))
        · exact sub b
      · refine ⟨cs++ys,?_,?_⟩
        · intro c mem
          rcases List.mem_append.mp mem with a|b
          · simp [a]
          · have := sub b
            simp only [List.mem_append] at this ⊢
            grind
        · rw [List.length_append,chosen.2.2]
          omega
  obtain ⟨ys,sub,le⟩ := aux
  have incl : xs.eraseDups ⊆ C++ys := fun _ mem => sub (List.mem_eraseDups.mp mem)
  have := List.Nodup.length_le_of_subset (distinct_keys xs) incl
  rw [List.length_append] at this
  unfold ceiling
  omega

def validB (o : Offer) (xs : List Cell) :=
  decide xs.Nodup && xs.all (fun c => o.sites.contains c) && xs.length == o.demand

def checked : List Offer → List (List Cell) → Bool
  | [],[] => true
  | o::os,x::xs => validB o x && checked os xs
  | _,_ => false

theorem draw_of_checked (os : List Offer) (xs : List (List Cell)) (h : checked os xs) :
    Draw os xs.flatten := by
  induction os generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons => contradiction
  | cons o os ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [checked,validB,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      have sub : x ⊆ o.sites := by
        intro c hc
        simpa using List.all_eq_true.mp h.1.1.2 c hc
      exact .cons ⟨h.1.1.1,sub,h.1.2⟩ (ih xs h.2)

def certificate (os : List Offer) (xs : List (List Cell)) (C : List Cell) (m : Nat) :=
  checked os xs && xs.flatten.eraseDups.length == m && ceiling C os == m

def Best (os : List Offer) (m : Nat) :=
  (∃ xs, Draw os xs ∧ xs.eraseDups.length = m) ∧
  ∀ ys, Draw os ys → ys.eraseDups.length ≤ m

theorem optimal (os : List Offer) (xs : List (List Cell)) (C : List Cell) (m : Nat)
    (ok : certificate os xs C m) : Best os m := by
  simp only [certificate,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨⟨_,draw_of_checked os xs ok.1.1,ok.1.2⟩,
    fun _ h => Nat.le_trans (h.upper C) (Nat.le_of_eq ok.2)⟩

theorem minimum_reuse {os : List Offer} {m : Nat} (best : Best os m) :
    (∃ xs, Draw os xs ∧ xs.length - xs.eraseDups.length = value os - m) ∧
    ∀ ys, Draw os ys → value os - m ≤ ys.length - ys.eraseDups.length := by
  obtain ⟨x,h,eq⟩ := best.1
  refine ⟨⟨x,h,by rw [h.size,eq]⟩,?_⟩
  intro y hy
  have := best.2 y hy
  rw [hy.size]
  omega

/-- The light part can be drawn independently at each record.
A site used many times in such a draw needs that many separate
older offers there. -/
theorem load_of_draw (test : Cell → Bool) (os : List Offer) (xs : List Cell)
    (h : Draw (os.map (restrict test)) xs) (c : Cell) :
    xs.count c ≤ times c os ∧ (c ∈ xs → test c = true) := by
  induction os generalizing xs with
  | nil => cases h; exact ⟨Nat.le_refl _,by simp⟩
  | cons o os ih =>
    cases h with
    | @cons _ _ cs ds pick tail =>
      obtain ⟨le,ok⟩ := ih _ tail
      have sub (hc : c ∈ cs) : c ∈ o.sites ∧ test c = true :=
        List.mem_filter.mp (pick.2.1 hc)
      constructor
      · rw [List.count_append,times,List.countP_cons]
        unfold times at le
        by_cases existsC : c ∈ cs
        · have first := once pick.1 existsC
          simp [(sub existsC).1,first]
          omega
        · rw [List.count_eq_zero_of_not_mem existsC]
          omega
      · intro mem
        rcases List.mem_append.mp mem with h|h
        · exact (sub h).2
        · exact ok h

def spatialCost (t : List Event) (bs : List (List Event)) (cs : List Cell) :=
  (cs.map fun c =>
    min (reentries (siteLine c) c [] [] bs) ((exits c t).length / 2)).sum

/-- Unlike the total touched-site bound, this only charges sites
actually used by the light witnesses. It works for every such draw. -/
theorem occupied (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) (ks : List LineKey)
    (keys : ks.Nodup) (xs : List Cell) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    let os := offers start S ks bs
    let test := fun c => decide ((exits c t).length ≤ 32)
    let V := sumAge false start S ks bs
    let H := heavyCost test os
    Draw (os.map (restrict test)) xs →
      V = xs.length + H ∧ xs.length ≤ spatialCost t bs xs.eraseDups ∧
      spatialCost t bs xs.eraseDups ≤ 16*xs.eraseDups.length := by
  intro t S start bs os test V H draw
  have eq : V = value os := (offer_value start S ks bs).symm
  rw [eq,restricted_balance test os,draw.size]
  refine ⟨rfl,?_⟩
  have bounds (c : Cell) (mem : c ∈ xs) :
      let m := min (reentries (siteLine c) c [] [] bs) ((exits c t).length / 2)
      xs.count c ≤ m ∧ m ≤ 16 := by
    have use := load_of_draw test os xs draw c
    have cap : (exits c t).length ≤ 32 := of_decide_eq_true (use.2 mem)
    have load := load_bound σ hb start S ks keys bs (partition_spec σ hb a n).2 c
    rw [show bs.flatten = t from (partition_spec σ hb a n).1] at load
    exact ⟨Nat.le_trans use.1 load,by omega⟩
  have tally (L : List Cell) (sub : L ⊆ xs) :
      (L.map fun c => xs.count c).sum ≤ spatialCost t bs L ∧
      spatialCost t bs L ≤ 16*L.length := by
    induction L with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons c cs ih =>
      have h := bounds c (sub (by simp))
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem c h))
      simp only [spatialCost,List.map_cons,List.sum_cons,List.length_cons] at tail h ⊢
      omega
  have res := tally xs.eraseDups (fun _ h => List.mem_eraseDups.mp h)
  rw [sum_occurrences _ (distinct_keys xs) xs (fun _ h => List.mem_eraseDups.mpr h)] at res
  rwa [← draw.size]

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older
