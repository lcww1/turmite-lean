import TurmiteLean.Parity.LevelSources
import TurmiteLean.Parity.RecordMirror

/-! On a stretch of complete reflected laps the common raw drift
cancels from the difference of the record totals. A zero-deficit
streak can be bounded using the partner's records, its initial
deficit and only the endpoint changes in unmatched signs. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level

def close (d : Nat) : List Contest → Nat
  | [] => d
  | x::xs => close x.next xs

def correction (start : SymbolField) (S : List Cell) (k : LineKey)
    (p : List Event) (bs : List (List Event)) :=
  residualSign start S k (p++bs.flatten) - residualSign start S k p

theorem balance (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (k : LineKey) (p : List Event) (d : Nat) (bs : List (List Event))
    (pieces : ∀ b ∈ bs, LapPiece σ hb b) :
    let xs := contests start S k p d bs
    2*((amount xs : Int) + d - close d xs) = raw k bs.flatten + correction start S k p bs := by
  have netChange (q : List Event) (u : Nat) (ts : List (List Event))
      (ok : ∀ b ∈ ts, LapPiece σ hb b) :
      let ys := contests start S k q u ts
      (amount ys : Int) + u - close u ys =
        score start S k (q++ts.flatten) - score start S k q := by
    induction ts generalizing q u with
    | nil => simp [contests,amount,close]
    | cons b ts ih =>
      have h := lap_drift σ hb start S k q b (ok b (by simp))
      have tail := ih (q++b) (entry start S k q b u).next
        (fun t ht => ok t (List.mem_cons_of_mem b ht))
      simp only [contests,amount,List.map_cons,List.sum_cons,close,List.flatten_cons,
        List.append_assoc,Contest.gain,Contest.next,entry] at tail h ⊢
      omega
  have h := netChange p d bs pieces
  have first := raw_tail start S k p
  have last := raw_tail start S k (p++bs.flatten)
  have add : raw k (p++bs.flatten) = raw k p + raw k bs.flatten := by
    simp only [raw,orient,net,List.map_append,List.sum_append]
    split <;> omega
  unfold correction
  dsimp only at h ⊢
  omega

def full (σ : SymbolField) (hb : BlockAligned σ) (b : List Event) : Prop :=
  ∃ i, b = trace σ (returnTime σ hb.finiteRotorSupport i)
    (stageLap σ hb.finiteRotorSupport i).length

theorem common (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (y : Int) (pos : 0 < y) (bs : List (List Event)) (whole : ∀ b ∈ bs, full σ hb b) :
    raw (.vertical,y) bs.flatten = raw (.vertical,-1-y) bs.flatten := by
  have add (k : LineKey) (u v : List Event) : raw k (u++v) = raw k u + raw k v := by
    simp only [raw,orient,net,List.map_append,List.sum_append]
    split <;> omega
  induction bs with
  | nil => simp [raw,orient,net]
  | cons b bs ih =>
    have eq := ih (fun t h => whole t (List.mem_cons_of_mem b h))
    obtain ⟨i,rfl⟩ := whole b (by simp)
    rw [List.flatten_cons,add,add,eq,mirror_raw σ hb hr i y pos]

def streak (xs : List Contest) := ∀ x ∈ xs, x.deficit = 0 ∧ x.next = 0

theorem paid_at_top (xs : List Contest) (h : streak xs) :
    onLevel (records xs) = amount xs ∧ close 0 xs = 0 := by
  rw [sum_charge]
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := h x (by simp)
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [charge,a,close,b,tail,amount,rise,Contest.gain] at tail ⊢

/-- Start the upper row at its threshold. The reflected partner may
start below its own threshold, fall further or gain during the interval.
It need not be in a streak. -/
theorem partner (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (y : Int) (pos : 0 < y) (start : SymbolField) (S : List Cell)
    (p : List Event) (bs : List (List Event)) (whole : ∀ b ∈ bs, full σ hb b) (d : Nat) :
    let k : LineKey := (.vertical,y)
    let j : LineKey := (.vertical,-1-y)
    let xs := contests start S k p 0 bs
    let ys := contests start S j p d bs
    let a := onLevel (records xs)
    let change := correction start S k p bs - correction start S j p bs
    streak xs →
      2*((a : Int) - amount ys - d + close d ys) = change ∧
      2*a ≤ 2*(amount ys + d) + change.toNat := by
  intro k j xs ys a change atTop
  have pieces : ∀ b ∈ bs, LapPiece σ hb b := by
    intro b mem
    obtain ⟨i,rfl⟩ := whole b mem
    exact ⟨i,0,_,by simp,rfl⟩
  have u : 2*((amount xs : Int) + 0 - close 0 xs) =
      raw k bs.flatten + correction start S k p bs := by
    simpa using balance σ hb start S k p 0 bs pieces
  have v : 2*((amount ys : Int) + d - close d ys) =
      raw j bs.flatten + correction start S j p bs := balance σ hb start S j p d bs pieces
  have eq : raw k bs.flatten = raw j bs.flatten := common σ hb hr y pos bs whole
  obtain ⟨amt,z⟩ := paid_at_top xs atTop
  unfold change a
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level
