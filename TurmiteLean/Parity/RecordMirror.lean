import TurmiteLean.Parity.RecordGain

/-! Reflected rows share the raw outward drift of each complete lap.
The changes in unmatched signs and the two incoming deficits decide
whether this shared drift sets a record on one side or on both. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record

private def signal (y : Int) (c : Cell) (d : Side) :=
  if axisKey (c,d) = (.vertical,y) then directionSign d else 0

private def side (y : Int) (c : Cell) : Int :=
  if c.2 < y then -1 else if y < c.2 then 1 else 0

private def potential (y : Int) (w : WalkerState) :=
  side y w.cell - signal y w.cell w.heading

/-- Each unit of side change occurs either on arriving at the row
or on departing it. -/
private theorem transport (y : Int) (c : Cell) (d : Side) :
    signal y c d + signal y (neighbour c d) d = side y (neighbour c d) - side y c := by
  cases d <;> simp [signal,side,axisKey,directionSign,neighbour] <;>
    (repeat' split) <;> omega

private theorem reflected (y : Int) (c : Cell) (d h : Side)
    (eq : h.opposite = reflectSide d) :
    signal (-1-y) (reflectCell c) h = signal y c d := by
  cases h <;> cases d <;> simp [Side.opposite,reflectSide] at eq <;>
    simp [signal,axisKey,reflectCell,directionSign] <;> (repeat' split) <;> omega

private theorem move (σ : SymbolField) (y : Int) (a : Nat) :
    signal y (W σ a).cell (exitSide (W σ a)) + signal y (W σ a).cell (W σ a).heading =
      potential y (W σ (a+1)) - potential y (W σ a) := by
  let c := (W σ a).cell
  let d := exitSide (W σ a)
  change signal y c d + signal y c (W σ a).heading =
    (side y (neighbour c d) - signal y (neighbour c d) d) -
      (side y c - signal y c (W σ a).heading)
  have := transport y c d
  omega

private theorem net_step (σ : SymbolField) (y : Int) (a n : Nat) :
    net (.vertical,y) (trace σ a (n+1)) =
      signal y (W σ a).cell (exitSide (W σ a)) + net (.vertical,y) (trace σ (a+1) n) := by
  simp [net,trace,signal]

private theorem net_last (σ : SymbolField) (y : Int) (a n : Nat) :
    net (.vertical,y) (trace σ a (n+1)) = net (.vertical,y) (trace σ a n) +
      signal y (W σ (a+n)).cell (exitSide (W σ (a+n))) := by
  rw [trace_append]
  simp [net,trace,signal]

/-- Pair an initial segment with the equally long terminal segment
read backwards. A potential at the two suffix endpoints survives. -/
private theorem reflected_segments (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (i n : Nat) (y : Int) (within : n ≤ (stageLap σ hb.finiteRotorSupport i).length) :
    let a := returnTime σ hb.finiteRotorSupport i
    let l := (stageLap σ hb.finiteRotorSupport i).length
    net (.vertical,y) (trace σ a n) + net (.vertical,-1-y) (trace σ (a+(l-n)) n) =
      potential (-1-y) (W σ (a+l)) - potential (-1-y) (W σ (a+(l-n))) := by
  intro a l
  change n ≤ l at within
  induction n with
  | zero => simp [trace,net]
  | succ n ih =>
    have prev := ih (by omega)
    let u := a+(l-(n+1))
    have shift : a+(l-n) = u+1 := by unfold u; omega
    rw [shift] at prev
    have m := mirror_clock σ hb hr i n within
    have head : (W σ u).cell = reflectCell (W σ (a+n)).cell := m.1
    have mate : signal (-1-y) (W σ u).cell (W σ u).heading =
        signal y (W σ (a+n)).cell (exitSide (W σ (a+n))) := by
      rw [head]; exact reflected _ _ _ _ m.2
    have flow := move σ (-1-y) u
    rw [mate] at flow
    change net (.vertical,y) (trace σ a (n+1)) + net (.vertical,-1-y) (trace σ u (n+1)) =
      potential (-1-y) (W σ (a+l)) - potential (-1-y) (W σ u)
    rw [net_last,net_step σ (-1-y)]
    omega

theorem mirror_net (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (i : Nat) (y : Int) :
    let a := returnTime σ hb.finiteRotorSupport i
    let l := (stageLap σ hb.finiteRotorSupport i).length
    net (.vertical,y) (trace σ a l) + net (.vertical,-1-y) (trace σ a l) = 0 := by
  intro a l
  have eq := reflected_segments σ hb hr i l y (Nat.le_refl _)
  have stop : a+l = returnTime σ hb.finiteRotorSupport (i+1) := (returnTime_succ _ _ _).symm
  have h : potential (-1-y) (W σ (a+l)) = potential (-1-y) (W σ a) := by
    have first : AtOrigin (W σ a) := atOrigin_W_returnTime σ hb i
    have last : AtOrigin (W σ (a+l)) := by rw [stop]; exact atOrigin_W_returnTime σ hb (i+1)
    unfold potential
    rw [last.1,last.2,first.1,first.2]
  change net (.vertical,y) (trace σ a l) + net (.vertical,-1-y) (trace σ (a+(l-l)) l) =
    potential (-1-y) (W σ (a+l)) - potential (-1-y) (W σ (a+(l-l))) at eq
  simpa [h] using eq


/-- Both rows lie outside the gate row. The two signed nets point
in opposite coordinate directions but have identical outward signs. -/
theorem mirror_raw (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (i : Nat) (y : Int) (above : 0 < y) :
    let a := returnTime σ hb.finiteRotorSupport i
    let l := (stageLap σ hb.finiteRotorSupport i).length
    raw (.vertical,y) (trace σ a l) = raw (.vertical,-1-y) (trace σ a l) := by
  have := mirror_net σ hb hr i y
  simp only [raw,orient,toward,decide_eq_true_eq]
  split <;> split <;> omega

/-- The effective threshold on the raw lead includes the change
of unmatched signs across the piece. -/
def barrier (start : SymbolField) (S : List Cell) (k : LineKey) (p b : List Event) (d : Nat) :=
  2*(d : Int) - (residualSign start S k (p++b) - residualSign start S k p)

theorem raw_gain (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (k : LineKey) (p b : List Event) (piece : LapPiece σ hb b) (d : Nat) :
    2*(entry start S k p b d).gain = (raw k b - barrier start S k p b d).toNat := by
  have prev := raw_tail start S k p
  have now := raw_tail start S k (p++b)
  have add : raw k (p++b) = raw k p + raw k b := by
    simp only [raw,orient,net,List.map_append,List.sum_append]
    split <;> omega
  have change := lap_drift σ hb start S k p b piece
  simp only [entry,Contest.gain,barrier] at *
  omega

/-- On any full reflected lap a shared record requires the common raw
lead to exceed the larger threshold. The smaller gain is then half
the shared excess. Each row keeps its own deficit and residual. -/
theorem joint_record (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (i : Nat) (y : Int) (above : 0 < y) (start : SymbolField) (S : List Cell)
    (p : List Event) (d e : Nat) :
    let a := returnTime σ hb.finiteRotorSupport i
    let l := (stageLap σ hb.finiteRotorSupport i).length
    let b := trace σ a l
    let k : LineKey := (.vertical,y)
    let k' : LineKey := (.vertical,-1-y)
    let u := (entry start S k p b d).gain
    let v := (entry start S k' p b e).gain
    let h := max (barrier start S k p b d) (barrier start S k' p b e)
    (0 < u ∧ 0 < v ↔ h < raw k b) ∧
    2*min u v = (raw k b - h).toNat := by
  intro a l b k k' u v h
  have piece : LapPiece σ hb b := ⟨i,0,l,by simp [l],rfl⟩
  have left : 2*u = (raw k b - barrier start S k p b d).toNat :=
    raw_gain σ hb start S k p b piece d
  have right : 2*v = (raw k' b - barrier start S k' p b e).toNat :=
    raw_gain σ hb start S k' p b piece e
  have eq : raw k b = raw k' b := mirror_raw σ hb hr i y above
  unfold h
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record
