import TurmiteLean.Parity.OutwardPairs

/-! Outward records from the opening clock. The high score pays the
tolerance once. Additional overflow comes from recovery after the
opposite counter moved, and has its own prefix formula. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak

def score (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :=
  -orient k (completedLine start S k t)

def high (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :=
  (extrema (score start S k) [] t).2

def cost (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :=
  (high start S k t - tolerance S k).toNat

def total (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  (ks.map fun k => cost start S k t).sum

theorem score_nil (start : SymbolField) (S : List Cell) (k : LineKey) :
    score start S k [] = 0 := by
  have z : completedLine start S k [] = 0 := by
    unfold completedLine
    induction S.filter (fun c => siteLine c == k) with
    | nil => rfl
    | cons c cs ih =>
      have e : completed (start c) (exits c []) = 0 := by unfold completed; split <;> rfl
      simp [e,ih]
  simp [score,z,orient]

theorem top (start : SymbolField) (S : List Cell) (k : LineKey) (u v : List Event) :
    score start S k u ≤ high start S k (u++v) := by
  simpa [high] using (prefix_extrema_bounds (score start S k) [] u v).2

theorem attained (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :
    ∃ u v, u++v = t ∧ score start S k u = high start S k t := by
  simpa [high] using (prefix_extrema_attained (score start S k) [] t).2

/-- Signed lead in outward departures before pairing. -/
def raw (k : LineKey) (t : List Event) := -orient k (net k t)

theorem raw_tail (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :
    2*score start S k t = raw k t + residualSign start S k t := by
  unfold score raw residualSign orient
  split <;> omega

/-- Measure both neighbouring cut traffic and the unmatched correction
at a single attaining clock on this line. Other lines can peak elsewhere. -/
theorem cut_at_peak (σ : SymbolField) (a n : Nat) (S : List Cell) (k : LineKey) :
    let start := (W σ a).symbols
    let t := trace σ a n
    ∃ j ≤ n, let p := trace σ a j
      score start S k p = high start S k t ∧
      2*cost start S k t =
        (-orient k (gradient k p + endpoint k (W σ a).cell (W σ (a+j)).cell) +
          residualSign start S k p - 2*(tolerance S k : Int)).toNat := by
  intro start t
  obtain ⟨u,v,eq,best⟩ := attained start S k t
  have len : u.length + v.length = n := by
    rw [← List.length_append,eq,trace_length]
  have take : u = trace σ a u.length := by
    have h : u++v = trace σ a u.length ++ trace σ (a+u.length) v.length := by
      rw [← trace_append,len]; exact eq
    have same := congrArg (List.take u.length) h
    simpa [trace_length] using same
  refine ⟨u.length,by omega,?_⟩
  intro p
  have old : u = p := take
  rw [old] at best
  have split := raw_tail start S k p
  unfold raw p at split
  rw [trace_net] at split
  refine ⟨best,?_⟩
  unfold cost p at *
  omega

/-- Outward clipping is the running maximum of the outward score
adjusted by the cumulative inward counter. -/
def adjusted (start : SymbolField) (S : List Cell) (k : LineKey) (p : List Event) :=
  score start S k p + (inward k (book start S k p) : Int)

theorem adjusted_le (start : SymbolField) (S : List Cell) (k : LineKey) (p t : List Event) :
    adjusted start S k p ≤ (outward k (book start S k (p++t)) : Int) + tolerance S k := by
  have fits := book_fits start S k p
  have inc := (line_mono start S k p t).2
  unfold Ledger.fits at fits
  cases pol : toward k <;> simp [adjusted,score,orient,inward,outward,pol] at * <;> omega

theorem cost_le_outward (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :
    cost start S k t ≤ outward k (book start S k t) := by
  obtain ⟨u,v,rfl,h⟩ := attained start S k t
  have h' := adjusted_le start S k u v
  unfold adjusted at h'
  unfold cost
  omega


theorem adjusted_attained (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event)
    (pos : 0 < outward k (book start S k t)) :
    ∃ u v, u++v = t ∧
      adjusted start S k u = (outward k (book start S k t) : Int) + tolerance S k := by
  rw [← List.reverse_reverse t] at pos ⊢
  generalize t.reverse = ys at pos ⊢
  induction ys with
  | nil => simp [outward,book,scan] at pos
  | cons e es ih =>
    rw [List.reverse_cons] at pos ⊢
    have inc := line_mono start S k es.reverse [e]
    by_cases eq : outward k (book start S k es.reverse) =
        outward k (book start S k (es.reverse++[e]))
    · obtain ⟨u,v,h,top⟩ := ih (by omega)
      exact ⟨u,v++[e],by rw [← List.append_assoc,h],by rw [top,eq]⟩
    refine ⟨_,[],List.append_nil _,?_⟩
    have le := adjusted_le start S k (es.reverse++[e]) []
    rw [List.append_nil] at le
    unfold adjusted score at le ⊢
    rw [book_snoc] at eq le inc ⊢
    cases pol : toward k <;>
      simp only [outward,inward,orient,pol,Ledger.shift,ite_true,Bool.false_eq_true,ite_false] at * <;>
      omega

/-- The earlier inward charges matter only to the extent that the
score has returned towards the larger of the tolerance and the peak. -/
def recovered (start : SymbolField) (S : List Cell) (k : LineKey) (t p : List Event) :=
  adjusted start S k p - max (tolerance S k : Int) (high start S k t)

def rebound (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :=
  (extrema (recovered start S k t) [] t).2.toNat

theorem split_line (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :
    outward k (book start S k t) = cost start S k t + rebound start S k t := by
  have haveCost := cost_le_outward start S k t
  obtain ⟨u,v,eq,h⟩ := (prefix_extrema_attained (recovered start S k t) [] t).2
  rw [List.nil_append] at h
  have ub := adjusted_le start S k u v
  rw [eq] at ub
  unfold recovered at h
  unfold cost at haveCost ⊢
  unfold rebound recovered
  by_cases zero : outward k (book start S k t) = 0
  · omega
  obtain ⟨p,r,whole,hit⟩ := adjusted_attained start S k t (by omega)
  have lb := (prefix_extrema_bounds (recovered start S k t) [] p r).2
  rw [whole,List.nil_append] at lb
  unfold recovered at lb
  omega

def reversals (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  (ks.map fun k => rebound start S k t).sum

theorem split_total (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :
    outside start S ks t = total start S ks t + reversals start S ks t := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have := split_line start S k t
    simp only [outside,total,reversals,List.map_cons,List.sum_cons] at ih ⊢
    omega


/-- A raw lead by itself is not sufficient. The loss in raw lead from
using a different clock must be deducted from its unmatched correction. -/
def rawHigh (k : LineKey) (t : List Event) := (extrema (raw k) [] t).2

def correction (start : SymbolField) (S : List Cell) (k : LineKey) (t p : List Event) :=
  residualSign start S k p - (rawHigh k t - raw k p)

theorem corrected_peak (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :
    2 * high start S k t = rawHigh k t + (extrema (correction start S k t) [] t).2 := by
  obtain ⟨p,r,pr,h⟩ := attained start S k t
  obtain ⟨x,y,xy,atBest⟩ := (prefix_extrema_attained (correction start S k t) [] t).2
  have lo := (prefix_extrema_bounds (correction start S k t) [] p r).2
  rw [pr,List.nil_append] at lo
  rw [List.nil_append] at atBest
  have hi := top start S k x y
  rw [xy] at hi
  have a := raw_tail start S k p
  have b := raw_tail start S k x
  rw [← atBest]
  unfold correction at lo atBest ⊢
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak
