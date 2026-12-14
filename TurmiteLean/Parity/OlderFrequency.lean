import TurmiteLean.Parity.OlderSquare

/-! The heavy cost is forced in every draw. Every draw of the
restricted offers can be extended, so the minimum can be achieved
simultaneously with maximal distinct coverage of the light sites. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older

open Excursion

theorem light_upper (test : Cell → Bool) (os : List Offer) (xs : List Cell)
    (draw : Draw os xs) :
    (xs.filter test).length ≤ value (os.map (restrict test)) := by
  induction draw with
  | nil => exact Nat.le_refl _
  | @cons o os cs ds valid _ ih =>
    have sub : cs.filter test ⊆ (restrict test o).sites := by
      intro c h
      obtain ⟨mem,pass⟩ := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨valid.2.1 mem,pass⟩
    have a : (cs.filter test).length ≤ (o.sites.filter test).length :=
      List.Nodup.length_le_of_subset (valid.1.filter test) sub
    have b := List.length_filter_le test cs
    have c := valid.2.2
    simp only [List.filter_append,List.length_append,List.map_cons,value,List.sum_cons,
      restrict_demand] at ih ⊢
    omega

private theorem split_count (test : Cell → Bool) (cs : List Cell) :
    (cs.filter test).length + (cs.filter fun c => !test c).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases h : test c <;> simp [h] <;> omega

theorem forced (test : Cell → Bool) (os : List Offer) (xs : List Cell) (draw : Draw os xs) :
    heavyCost test os ≤ (xs.filter fun c => !test c).length := by
  have := light_upper test os xs draw
  have := restricted_balance test os
  have := split_count test xs
  have := draw.size
  omega

private theorem extend_one (test : Cell → Bool) (o : Offer) (nd : o.sites.Nodup)
    (cs : List Cell) (h : Valid (restrict test o) cs) :
    ∃ ds, Valid o ds ∧ ds.filter test = cs := by
  let free := o.sites.filter fun c => !test c
  let extra := free.take (o.demand - cs.length)
  have sub : extra ⊆ free := (List.take_sublist _ _).subset
  have yes (c : Cell) (hc : c ∈ cs) : c ∈ o.sites ∧ test c = true :=
    List.mem_filter.mp (h.2.1 hc)
  have no (c : Cell) (hc : c ∈ extra) : c ∈ o.sites ∧ test c = false := by
    simpa [free] using sub hc
  have clean : (cs++extra).Nodup := by
    refine List.nodup_append.mpr ⟨h.1,(nd.filter _).sublist (List.take_sublist _ _),?_⟩
    intro c hc d hd eq
    subst d
    exact Bool.noConfusion ((yes c hc).2.symm.trans (no c hd).2)
  have fill : (cs++extra).length = o.demand := by
    have left := h.2.2
    rw [restrict_demand] at left
    have len : o.demand ≤ o.sites.length := Nat.sub_le _ _
    have cnt := split_count test o.sites
    simp only [List.length_append,extra,free,List.length_take]
    omega
  refine ⟨cs++extra,⟨clean,?_,fill⟩,?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with u | v
    · exact (yes c u).1
    · exact (no c v).1
  · have a : cs.filter test = cs := List.filter_eq_self.mpr (fun c hc => (yes c hc).2)
    have b : extra.filter test = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      obtain ⟨he,p⟩ := List.mem_filter.mp hc
      exact Bool.noConfusion (p.symm.trans (no c he).2)
    rw [List.filter_append,a,b,List.append_nil]

theorem extend (test : Cell → Bool) (os : List Offer)
    (nd : ∀ o ∈ os, o.sites.Nodup) (xs : List Cell)
    (draw : Draw (os.map (restrict test)) xs) :
    ∃ ys, Draw os ys ∧ ys.filter test = xs := by
  induction os generalizing xs with
  | nil =>
    cases draw
    exact ⟨[],.nil,rfl⟩
  | cons o os ih =>
    cases draw with
    | @cons _ _ cs ds pick tail =>
      obtain ⟨a,valid,ha⟩ := extend_one test o (nd o (by simp)) cs pick
      obtain ⟨b,hb,eq⟩ := ih (fun u h => nd u (List.mem_cons_of_mem o h)) ds tail
      exact ⟨a++b,.cons valid hb,by rw [List.filter_append,ha,eq]⟩

theorem minimum_heavy (test : Cell → Bool) (os : List Offer)
    (nd : ∀ o ∈ os, o.sites.Nodup) (m : Nat)
    (best : Best (os.map (restrict test)) m) :
    ∃ xs, Draw os xs ∧ (xs.filter test).eraseDups.length = m ∧
      (xs.filter fun c => !test c).length = heavyCost test os := by
  obtain ⟨light,chosen,size⟩ := best.1
  obtain ⟨xs,draw,eq⟩ := extend test os nd _ chosen
  have count := split_count test xs
  rw [eq,chosen.size,draw.size,restricted_balance test os] at count
  exact ⟨xs,draw,by rw [eq,size],by omega⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older
