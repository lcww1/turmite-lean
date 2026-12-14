import TurmiteLean.Parity.HeavySuppliers

/-! Keep all heavy candidates exactly on the records that force heavy
selections. Pay inward opposition against wholly heavy excursions first.
This minimises the number of wholly heavy selections on each record. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access

open Excursion

variable {σ : SymbolField} {a n : Nat}

def isLight (σ : SymbolField) (a n : Nat) (c : Cell) :=
  decide ((exits c (trace σ a n)).length ≤ 32)

def heavySites (σ : SymbolField) (a n : Nat) (o : Offer) :=
  o.sites.filter fun c => !isLight σ a n c

/-- Match each candidate to its excursion, preserving order separately
within each class. A dark occurrence still retains its physical span. -/
inductive Label (σ : SymbolField) (a n : Nat) :
    List Cell → List (Lit σ a n) → Nat → Prop
  | nil : Label σ a n [] [] 0
  | dark {cs ps d} (c : Cell) (p : Span σ a n c) (all : Dark σ a n p.u p.v)
      (tail : Label σ a n cs ps d) : Label σ a n (c::cs) ps (d+1)
  | lit {cs ps d} (p : Lit σ a n) (tail : Label σ a n cs ps d) :
      Label σ a n (p.site::cs) (p::ps) d

private theorem label_size {cs ps d} (h : Label σ a n cs ps d) :
    cs.length = ps.length + d := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

private theorem label_exists (hb : BlockAligned σ) (cs : List Cell)
    (high : ∀ c ∈ cs, 32 < departureCount σ a n c)
    (physical : ∀ c ∈ cs, Witnessed σ hb a n c) :
    ∃ ps d, Label σ a n cs ps d := by
  induction cs with
  | nil => exact ⟨_,_,.nil⟩
  | cons c cs ih =>
    obtain ⟨ps,d,tail⟩ := ih (fun _ h => high _ (List.mem_cons_of_mem c h))
      (fun _ h => physical _ (List.mem_cons_of_mem c h))
    obtain ⟨p,_⟩ := physical c (by simp)
    by_cases dark : Dark σ a n p.u p.v
    · exact ⟨_,_,.dark c p dark tail⟩
    have hc := high c (by simp)
    have hit : ∃ t, p.u < t ∧ t < p.v ∧ departureCount σ a n (W σ t).cell ≤ 32 := by
      apply Classical.byContradiction
      intro none
      apply dark
      intro x hx
      obtain ⟨k,hk,rfl⟩ := (mem_walkFootprint σ _ _ _).mp hx
      cases k with
      | zero => rw [Nat.add_zero,p.first]; exact hc
      | succ k =>
        apply Nat.lt_of_not_ge
        intro low
        exact none ⟨_,by omega,by omega,low⟩
    exact ⟨_,_,.lit ⟨c,p,hc,hit⟩ tail⟩

/-- D is unavoidable dark demand. Q is the opposition still applied
to the lit list on active records after exhausting dark candidates. -/
inductive Ledger (σ : SymbolField) (a n : Nat) :
    List Offer → List (Lit σ a n) → Nat → Nat → Prop
  | nil : Ledger σ a n [] [] 0 0
  | skip {os ts D Q} (o : Offer) (inactive : (heavySites σ a n o).length ≤ o.against)
      (tail : Ledger σ a n os ts D Q) : Ledger σ a n (o::os) ts D Q
  | pay {os ts D Q ps d} (o : Offer) (active : o.against < (heavySites σ a n o).length)
      (split : Label σ a n (heavySites σ a n o) ps d) (tail : Ledger σ a n os ts D Q) :
      Ledger σ a n (o::os) (ps++ts) (d-o.against+D) (o.against-d+Q)

theorem physical_ledger (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) :
    let os := offers (W σ a).symbols (touched (trace σ a n)) ks (lapPartition σ hb a n)
    ∃ ps D Q, Ledger σ a n os ps D Q := by
  suffices ∀ os : List Offer, (∀ o ∈ os, ∀ c ∈ o.sites, Witnessed σ hb a n c) →
      ∃ ps D Q, Ledger σ a n os ps D Q from this _ (physical_spans σ hb a n _ ks)
  intro os
  induction os with
  | nil => intro; exact ⟨_,_,_,.nil⟩
  | cons o os ih =>
    intro h
    obtain ⟨ts,D,Q,tail⟩ := ih (fun _ mem => h _ (List.mem_cons_of_mem o mem))
    rcases Nat.lt_or_ge o.against (heavySites σ a n o).length with yes|no
    · have heavy (c : Cell) (hc : c ∈ heavySites σ a n o) : 32 < departureCount σ a n c := by
        simpa [isLight,trace_count] using (List.mem_filter.mp hc).2
      obtain ⟨ps,d,split⟩ := label_exists hb _ heavy
        (fun c hc => h o (by simp) c (List.mem_filter.mp hc).1)
      exact ⟨_,_,_,.pay o yes split tail⟩
    · exact ⟨_,_,_,.skip o no tail⟩

theorem account {os ps D Q} (h : Ledger σ a n os ps D Q) :
    heavyCost (isLight σ a n) os + Q = D + ps.length := by
  induction h with
  | nil => rfl
  | skip o inactive _ ih =>
    unfold heavySites at inactive
    simp only [heavyCost,List.map_cons,List.sum_cons] at ih ⊢
    omega
  | pay o active split _ ih =>
    have size := label_size split
    unfold heavySites at active size
    simp only [heavyCost,List.map_cons,List.sum_cons,List.length_append] at ih ⊢
    omega

/-- The cost of all forced heavy choices, retaining the unused
opposition, the exterior contribution and the true boundary overlap. -/
theorem heavy_budget {os ps D Q} (h : Ledger σ a n os ps D Q)
    (B : List Cell) (nd : B.Nodup)
    (front : ∀ c, c ∈ B ↔ Boundary (departureCount σ a n) c)
    (high : 32 < departureCount σ a n (0,0))
    (far : Lit σ a n → Bool)
    (mark : ∀ p ∈ ps, far p = true → ¬ Core (departureCount σ a n) p.site)
    (w : Nat) (width : ∀ k ∈ paid ps B, ps.countP (fun p => active p k) ≤ w) :
    let H := heavyCost (isLight σ a n) os
    H + Q + ps.countP far ≤ D + w * (paid ps B).length ∧
    H + Q + ps.countP far ≤ D + 32 * w * B.length ∧
    B.length ≤ (pool 32 (trace σ a n)).length := by
  have eq := account h
  obtain ⟨total,vol⟩ := boundary_budget ps B nd front high far mark w width
  have bound := Nat.mul_le_mul_left w vol
  rw [← Nat.mul_assoc,Nat.mul_comm w 32] at bound
  refine ⟨by omega,by omega,nd.length_le_of_subset ?_⟩
  intro c hc
  obtain ⟨pos,small,_⟩ := (front c).mp hc
  exact light σ a n c pos small

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access
