import Lean
import TurmiteLean.Parity.SupplierPacking

/-! Kernel checks for the finite assignments. The replay supplies the
position and core facts of Input. No measured ring size is used in
the proof of the lower bound. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Witness

set_option maxHeartbeats 420000000
set_option maxRecDepth 80000

abbrev Gap := Nat × Nat × Nat × Nat × Nat × List Record

open Lean Elab Term in
private def table (input : Syntax) (header : String) : TermElabM (List (List Int)) := do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected a CSV string"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing rows"
  unless head == header do throwError "wrong header"
  let mut data := []
  for row in rows do
    let some nums := (row.splitOn ",").mapM String.toInt? | throwError "non-integral cell"
    data := nums::data
  return data.reverse

open Lean Elab Term in
elab "spreadData% " summary:term "," offers:term "," periods:term "," claims:term : term => do
  let gaps ← table summary "area,opening,closing,H,U,B,S,offers,suppliers,full,source_laps,all_B,all_S,active_B,active_S,source_sites,outside,twice,biggest,quiet,repeat,mode,ring1,ring2"
  let mut os ← table offers "area,record,h,q,x,y,opening,contact,closing,from,to"
  let mut ps ← table periods "area,record,x,y,piece,start,stop,t1,t2"
  let mut zs ← table claims "area,piece,bx,by,read1,read2,layer,x,y,reads"
  let mut prev := 0
  let mut rows : List Gap := []
  for line in gaps do
    let [m,a,e,h,u,_,_,count,_,_,_,_,_,_,_,_,_,_,_,_,_,mode,_,_] := line
      | throwError "bad scan"
    unless prev < m && 0 < a && a < e && 0 < h && 0 ≤ u && u < h*h && mode == 0 do
      throwError "gap order, residual test or selection mode"
    prev := m
    let mut rs : List Record := []
    let mut group : Int := 1
    let mut todo := count
    while todo > 0 do
      let some [_,_,size,q,_,_,_,_,_,_,_] := os.head? | throwError "missing candidates"
      unless 0 ≤ q && q < size && size ≤ todo do throwError "invalid record"
      let mut choices : List (Cell × Nat × Nat) := []
      for _ in [:size.toNat] do
        let [mm,g,num,opp,x,y,k,r,l,t,v] :: rest := os | throwError "malformed record"
        os := rest
        unless mm == m && g == group && num == size && opp == q &&
          0 ≤ k && k < r && r < l && a ≤ t && t < v && v < e do throwError "bad candidate"
        choices := ((x,y),k.toNat,l.toNat)::choices
      let mut selected : List Batch := []
      for _ in [:(size-q).toNat] do
        let [mm,g,x,y,j,b,f,t,v] :: more := ps | throwError "missing lap"
        ps := more
        unless mm == m && g == group && 0 < j && 0 < t && 0 < v && 0 < b && 0 < f do
          throwError "wrong group or clock"
        let mut sites : List Site := []
        for _ in [:h.toNat] do
          let [area,p,c,d,left,right,layer,s,w,reads] :: tail := zs | throwError "missing target"
          zs := tail
          unless area == m && p == j && 0 < left && 0 < right && 0 < reads && reads ≤ 32 do
            throwError "wrong lap or count"
          sites := ((c,d),left.toNat,right.toNat,layer.toNat,(s,w))::sites
        selected := ((x,y),j.toNat,b.toNat,f.toNat,t.toNat,v.toNat,sites.reverse)::selected
      rs := (q.toNat,choices.reverse,selected.reverse)::rs
      todo := todo-size
      group := group+1
    rows := (m.toNat,a.toNat,(e-a).toNat,h.toNat,u.toNat,rs.reverse)::rows
  unless os.isEmpty && ps.isEmpty && zs.isEmpty do throwError "unused evidence"
  return toExpr rows.reverse

noncomputable def data : List Gap :=
  spreadData% (include_str "../../docs/llrr_lap_range_evidence/spread_scan.csv"),
    (include_str "../../docs/llrr_lap_range_evidence/spread_records.csv"),
    (include_str "../../docs/llrr_lap_range_evidence/spread_laps.csv"),
    (include_str "../../docs/llrr_lap_range_evidence/spread_sites.csv")

private def clean : List Cell → Bool
  | [] => true
  | z::zs => !(zs.contains z) && clean zs

private theorem clean_sound (zs : List Cell) (ok : clean zs = true) : zs.Nodup := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp [clean] at ok
    exact List.nodup_cons.mpr ⟨ok.1,ih ok.2⟩

private def splitKey (k : Nat) (z : Cell) : Bool :=
  let v := if k%2 == 0 then z.1 else z.2
  ((v+8192).toNat / 2^(k/2)) % 2 == 1

-- Group by coordinate bits on the long lists only. The actual
-- equality check at every leaf still compares the original cells.
private def separate : Nat → List Cell → Bool
  | 0,zs => clean zs
  | k+1,zs =>
    separate k (zs.filter (splitKey k)) &&
    separate k (zs.filter (fun z => !splitKey k z))

private theorem join (p : Cell → Bool) (xs : List Cell)
    (l : (xs.filter p).Nodup) (r : (xs.filter fun z => !p z).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases e : p x with
    | true =>
      simp [e] at l r
      exact List.nodup_cons.mpr ⟨l.1,ih l.2 r⟩
    | false =>
      simp [e] at l r
      exact List.nodup_cons.mpr ⟨r.1,ih l r.2⟩

private def fresh (zs : List Cell) := separate (if zs.length ≤ 40 then 0 else 5) zs

private theorem fresh_sound (zs : List Cell) (ok : fresh zs = true) : zs.Nodup := by
  suffices ∀ k xs, separate k xs = true → xs.Nodup from this _ _ ok
  intro k
  induction k with
  | zero => exact clean_sound
  | succ k ih =>
    intro xs h
    simp only [separate,Bool.and_eq_true] at h
    obtain ⟨l,r⟩ := h
    exact join (splitKey k) xs (ih _ l) (ih _ r)

def valid : Gap → Bool
  | (_,a,n,h,u,rs) =>
    let ps := allBatches rs
    decide (u < h*h) && rs.all groupCheck && ps.length == h && ps.all (batchCheck a n h rs) &&
      decide (ps.map fun p => p.2.1).Nodup && decide (ps.map fun p => p.2.2.1).Nodup &&
      fresh (ps.flatMap targets)

-- Check the two parts in separate kernel reductions so earlier
-- comparisons can be released before the second proof.
private theorem first_half : (data.take 360).all valid = true := by decide +kernel
private theorem second_half : (data.drop 360).all valid = true := by decide +kernel

theorem census : data.all valid = true := by
  rw [← List.take_append_drop 360 data,List.all_append,first_half,second_half]
  rfl

theorem counts : data.length = 719 ∧ (data.map fun r => r.2.2.2.1).sum = 1553 ∧
    (data.map fun r => r.2.2.2.1*r.2.2.2.1).sum = 6847 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem checked {m a n h u : Nat} {rs : List Record} (row : (m,a,n,h,u,rs) ∈ data) :
    u < h*h ∧ Checked a n h rs := by
  have ok := List.all_eq_true.mp census _ row
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  exact ⟨ok.1.1.1.1.1.1,ok.1.1.1.1.1.2,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,fresh_sound _ ok.2⟩

theorem physical (σ : SymbolField) (hb : BlockAligned σ)
    {m a n h u : Nat} {rs : List Record} (row : (m,a,n,h,u,rs) ∈ data)
    (inputs : ∀ p ∈ allBatches rs, Input σ hb a n p) :
    Draw (rs.map asOffer) ((allBatches rs).map Prod.fst) ∧
    value (rs.map asOffer) = h ∧ h*h ≤ (ring σ a n false).length + (ring σ a n true).length := by
  have ok := (checked row).2
  exact ⟨ok.draw.1,ok.draw.2,packed_area ok inputs⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Witness
