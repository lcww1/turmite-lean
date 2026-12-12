import TurmiteLean.Parity.OriginRow

/-! At the reflected partner of each non-gate site, it is the *input*
that is fixed. Each pair reinforces there but successive signs alternate. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin

/-- The nonzero even columns cannot carry a northbound crossing of the
mirror line. At their upper ends every arrival must therefore be south. -/
theorem upper_arrival (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (x : Int) (even : x % 2 = 0) (ne : x ≠ 0) (t : Nat) (pos : (W σ t).cell = (x,0)) :
    (W σ t).heading = .south := by
  have h := arrival_W σ t
  unfold Arrival at h
  rw [pos] at h
  cases d : (W σ t).heading <;> simp [d,entryB,Side.opposite,oddColour,even] at h
  · cases t with
    | zero =>
      change ((0,0) : Cell) = (x,0) at pos
      exact False.elim (ne (congrArg Prod.fst pos.symm))
    | succ t =>
      have p := W_pred_cell σ t
      rw [pos,d] at p
      have out : exitSide (W σ t) = .north := d
      apply False.elim
      apply axis_never_crossed σ hb hr t x even ne
      right
      change axisHalfEdge x = cross ⟨(W σ t).cell,exitSide (W σ t)⟩
      rw [p,out]
      simp [cross,axisHalfEdge,neighbour,Side.opposite]
  · rfl

def fixedInput (d : Side) (s : Symbol) : Nat → List Side
  | 0 => []
  | n+1 => turn (rotorOf s) d :: fixedInput d (s+1) n

private theorem prefix_word (σ : SymbolField) (c : Cell) (d : Side) (a n : Nat)
    (fixed : ∀ j < n, (W σ (a+j)).cell = c → (W σ (a+j)).heading = d)
    (pre rest : List Event) (eq : pre++rest = trace σ a n) :
    ∃ k, exits c pre = fixedInput d ((W σ a).symbols c) k := by
  induction pre generalizing a n with
  | nil => exact ⟨0,rfl⟩
  | cons e es ih =>
    cases n with
    | zero => simp [trace] at eq
    | succ n =>
      rw [trace,List.cons_append] at eq
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      have more (j : Nat) (hj : j < n) : (W σ (a+1+j)).cell = c → (W σ (a+1+j)).heading = d := by
        rw [show a+1+j = a+(j+1) by omega]
        exact fixed _ (by omega)
      obtain ⟨k,hk⟩ := ih (a+1) n more tail
      have update : (W σ (a+1)).symbols c =
          if c = (W σ a).cell then (W σ a).symbols c + 1 else (W σ a).symbols c := rfl
      rw [update] at hk
      by_cases p : (W σ a).cell = c
      · have hd : (W σ a).heading = d := fixed 0 (by omega) p
        rw [ite_eq_left p.symm] at hk
        refine ⟨k+1,?_⟩
        simp [exits,exitSide,p,hd,fixedInput] at hk ⊢
        exact hk
      · rw [ite_eq_right (Ne.symm p)] at hk
        exact ⟨k,by simpa [exits,p] using hk⟩

private theorem aligned (d : Side) (s : Symbol) (even : parity s = 0) (k : Nat) :
    pairScore (fixedInput d s k) = 0 ∨
      pairScore (fixedInput d s k) = directionSign (turn (rotorOf s) d) := by
  match k with
  | 0 => exact .inl rfl
  | 1 => exact .inl rfl
  | k+2 =>
    have facts : rotorOf (s+1) = rotorOf s ∧ parity (s+1+1) = 0 ∧
        directionSign (turn (rotorOf (s+1+1)) d) = -directionSign (turn (rotorOf s) d) := by
      cases d <;> revert s <;> decide
    have tail := aligned d (s+1+1) facts.2.1 k
    rw [facts.2.2] at tail
    rw [fixedInput,fixedInput,pairScore,facts.1,ite_eq_left rfl]
    omega

/-- The only two possible prefix values are zero and the sign of the
first aligned pair. A leading orphan cannot create a third value. -/
theorem fixed_input_score (d : Side) (s : Symbol) (k : Nat) :
    let first := if parity s = 0 then s else s+1
    completed s (fixedInput d s k) = 0 ∨
      completed s (fixedInput d s k) = directionSign (turn (rotorOf first) d) := by
  dsimp only [completed]
  split
  next h => exact aligned _ _ h _
  next h =>
    have e : parity (s+1) = 0 := by revert s; decide
    cases k with
    | zero => exact .inl rfl
    | succ k => exact aligned _ _ e _

/-- Uniform in the duration. There is no extra charge for incomplete
laps or for prefixes that cut a rotor block in half. -/
theorem fixed_input_width (σ : SymbolField) (c : Cell) (d : Side) (a n : Nat)
    (fixed : ∀ j < n, (W σ (a+j)).cell = c → (W σ (a+j)).heading = d) :
    completionWidth (W σ a).symbols [c] (siteLine c) (trace σ a n) ≤ 1 := by
  let s := (W σ a).symbols c
  let first := if parity s = 0 then s else s+1
  let sign := directionSign (turn (rotorOf first) d)
  let f := completedLine (W σ a).symbols [c] (siteLine c)
  have two (u v : List Event) (eq : u++v = trace σ a n) : f u = 0 ∨ f u = sign := by
    obtain ⟨k,h⟩ := prefix_word σ c d a n fixed u v eq
    simpa [f,completedLine,h] using fixed_input_score d s k
  obtain ⟨⟨l,u,lu,low⟩,⟨h,v,hv,high⟩⟩ := prefix_extrema_attained f [] (trace σ a n)
  rw [List.nil_append] at low high
  have one (x : Side) : (directionSign x).natAbs = 1 := by cases x <;> decide
  have unit : sign.natAbs = 1 := one _
  have := two l u lu
  have := two h v hv
  change ((extrema f [] (trace σ a n)).2 - (extrema f [] (trace σ a n)).1).natAbs ≤ 1
  omega

theorem upper_width (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (x : Int) (even : x % 2 = 0) (ne : x ≠ 0) (a n : Nat) :
    completionWidth (W σ a).symbols [(x,0)] (.horizontal,x) (trace σ a n) ≤ 1 := by
  have h := fixed_input_width σ (x,0) .south a n
    (fun j _ => upper_arrival σ hb hr x even ne (a+j))
  simpa [siteLine,oddColour,even] using h

private theorem head (σ : SymbolField) (hb : BlockAligned σ) (i j : Nat)
    (hj : j ≤ (stageLap σ hb.finiteRotorSupport i).length) :
    incoming (W σ (returnTime σ hb.finiteRotorSupport i+j)) = itinerary (lapIter i σ) j := by
  rw [W_returnTime_add σ hb]
  exact (prefix_invariant _ _ _ _ (stageH1 σ hb i) j hj).head

/-- Departure j has its mirror mate at L-1-j. The shift by one is
essential because the reflected incoming edge represents a reversed step. -/
theorem mirror_clock (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (i j : Nat) (hj : j < (stageLap σ hb.finiteRotorSupport i).length) :
    let T := returnTime σ hb.finiteRotorSupport i
    let L := (stageLap σ hb.finiteRotorSupport i).length
    (W σ (T+(L-(j+1)))).cell = reflectCell (W σ (T+j)).cell ∧
      (W σ (T+(L-(j+1)))).heading.opposite = reflectSide (exitSide (W σ (T+j))) := by
  intro T L
  have h := reflectEntry_itinerary (stage_reflect σ hr i) (stageLap σ hb.finiteRotorSupport i)
    (j+1) hj
  rw [← head σ hb i _ hj,← head σ hb i _ (Nat.sub_le _ _)] at h
  change reflectEntry (incoming (W σ (T+j+1))) = incoming (W σ (T+(L-(j+1)))) at h
  unfold reflectEntry at h
  rw [cross_reflect] at h
  have back : cross (incoming (W σ (T+j+1))) =
      (⟨(W σ (T+j)).cell,exitSide (W σ (T+j))⟩ : LatticeHalfEdge) :=
    cross_involutive ⟨(W σ (T+j)).cell,exitSide (W σ (T+j))⟩
  rw [back] at h
  exact ⟨congrArg HalfEdge.cell h.symm,congrArg HalfEdge.side h.symm⟩

/-- The lower visit has a strictly earlier partner in the same lap. -/
theorem lower_has_earlier_mate (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (i j : Nat) (hj : j < (stageLap σ hb.finiteRotorSupport i).length) (x : Int) :
    let T := returnTime σ hb.finiteRotorSupport i
    let L := (stageLap σ hb.finiteRotorSupport i).length
    (W σ (T+j)).cell = (x,-1) →
      L-(j+1) < j ∧ (W σ (T+(L-(j+1)))).cell = (x,0) := by
  intro T L pos
  constructor
  · have late : ¬ 2*j < L := by
      intro early
      have up := aboveLine_first_half (stage_reflect σ hr i) (stageLap σ hb.finiteRotorSupport i)
        j early
      unfold AboveLine at up
      rw [← head σ hb i j (Nat.le_of_lt hj)] at up
      change 0 ≤ (W σ (T+j)).cell.2 at up
      rw [pos] at up
      exact absurd up (by change ¬ (0 : Int) ≤ -1; decide)
    change j < L at hj
    omega
  · have eq := (mirror_clock σ hb hr i j hj).1
    change (W σ (T+(L-(j+1)))).cell = reflectCell (W σ (T+j)).cell at eq
    rw [eq,pos]
    rfl

private theorem lap_reads (σ : SymbolField) (hb : BlockAligned σ) (i : Nat) (x : Cell) :
    let T := returnTime σ hb.finiteRotorSupport i
    let lap := stageLap σ hb.finiteRotorSupport i
    (exits x (trace σ T lap.length)).length = visitCount (lapIter i σ) x := by
  intro T lap
  have prefixes (m : Nat) (hm : m ≤ lap.length) :
      (exits x (trace σ T m)).length = visitsBefore (lapIter i σ) m x := by
    induction m with
    | zero => simp [trace,exits,visitsBefore]
    | succ m ih =>
      have pos : (W σ (T+m)).cell = (itinerary (lapIter i σ) m).cell :=
        congrArg HalfEdge.cell (head σ hb i m (by exact Nat.le_of_lt hm))
      have old := ih (by omega)
      have add (u v : List Event) : exits x (u++v) = exits x u ++ exits x v := by simp [exits]
      rw [trace_append,add,List.length_append,old]
      unfold visitsBefore
      rw [List.range_succ,List.countP_append]
      by_cases eq : (itinerary (lapIter i σ) m).cell = x <;>
        simp [trace,exits,pos,eq]
  exact (prefixes lap.length (Nat.le_refl _)).trans (lap.occurrences_eq_visitCount x)

/-- Exact counts at *all* reflected cells between arbitrary canonical
returns. No reduction modulo four is involved. -/
theorem mirrored_reads (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (i k : Nat) (c : Cell) :
    let T := returnTime σ hb.finiteRotorSupport
    let t := trace σ (T i) (T (i+k) - T i)
    (exits (reflectCell c) t).length = (exits c t).length := by
  intro T
  dsimp only
  induction k with
  | zero => simp [trace,exits]
  | succ k ih =>
    let lap := stageLap σ hb.finiteRotorSupport (i+k)
    have le : T i ≤ T (i+k) := by
      cases k with
      | zero => exact Nat.le_refl _
      | succ k => exact Nat.le_of_lt (returnTime_lt_of_lt σ hb.finiteRotorSupport (by omega))
    have endTime : T (i+(k+1)) = T (i+k) + lap.length := returnTime_succ _ _ _
    have cut : T (i+(k+1)) - T i = (T (i+k) - T i) + lap.length := by omega
    have add (x : Cell) (u v : List Event) : exits x (u++v) = exits x u ++ exits x v := by
      simp [exits]
    have one (x : Cell) : (exits x (trace σ (T (i+k)) lap.length)).length =
        visitCount (lapIter (i+k) σ) x := lap_reads σ hb (i+k) x
    rw [cut,trace_append,Nat.add_sub_of_le le,add,add,List.length_append,List.length_append,
      ih,one,one,visitCount_reflect (stage_reflect σ hr (i+k))]

/-- Count reinforcing pairs without their signs. -/
def unsignedScore : List Side → Nat
  | d :: e :: rest => (if d = e then 1 else 0) + unsignedScore rest
  | _ => 0

def reinforced (s : Symbol) (xs : List Side) :=
  unsignedScore (if parity s = 0 then xs else xs.drop 1)

private theorem aligned_total (d : Side) (s : Symbol) (even : parity s = 0) (k : Nat) :
    unsignedScore (fixedInput d s k) = k/2 := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | k+2 =>
    have f : rotorOf (s+1) = rotorOf s ∧ parity (s+1+1) = 0 := by revert s; decide
    rw [fixedInput,fixedInput,unsignedScore,f.1,ite_eq_left rfl,aligned_total d _ f.2 k]
    omega

private theorem fixed_total (d : Side) (s : Symbol) (k : Nat) :
    let skip := if parity s = 0 then 0 else 1
    reinforced s (fixedInput d s k) = ((fixedInput d s k).length-skip)/2 := by
  have len (u : Symbol) (n : Nat) : (fixedInput d u n).length = n := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih => rw [fixedInput,List.length_cons,ih]
  rw [len]
  dsimp only [reinforced]
  split
  next even => exact aligned_total d s even k
  next odd =>
    have e : parity (s+1) = 0 := by revert s; decide
    cases k with
    | zero => rfl
    | succ k => exact aligned_total d _ e _

/-- Over complete laps each negative pair away from the gate has an
unsigned counterpart at its upper mirror. The latter has signed width at
most one. No assumption on the distribution of the laps is needed. -/
theorem mirrored_pair_balance (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (i k : Nat) (x : Int) (even : x % 2 = 0) (ne : x ≠ 0) :
    let T := returnTime σ hb.finiteRotorSupport
    let t := trace σ (T i) (T (i+k) - T i)
    let start := (W σ (T i)).symbols
    completed (start (x,-1)) (exits (x,-1) t) =
      -(reinforced (start (x,0)) (exits (x,0) t) : Int) ∧
    completionWidth start [(x,0)] (.horizontal,x) t ≤ 1 := by
  intro T t start
  refine ⟨?_,upper_width σ hb hr x even ne _ _⟩
  have line : siteLine (x,-1) = row := by
    have e : (x + -1)%2 = 1 := by omega
    simp [siteLine,row,oddColour,e]
  have away : ((x,-1) : Cell) ≠ gate := by simp [gate,ne]
  have low := off_gate_score σ hb hr (T i) (T (i+k) - T i) (x,-1) line away t []
    (List.append_nil _)
  have lens : (exits (x,-1) t).length = (exits (x,0) t).length :=
    mirrored_reads σ hb hr i k (x,0)
  have phase : start (x,-1) = start (x,0) := return_symbols_reflect σ hb hr i (x,0)
  obtain ⟨j,word⟩ := prefix_word σ (x,0) .south (T i) (T (i+k)-T i)
    (fun j _ => upper_arrival σ hb hr x even ne (T i+j)) t [] (List.append_nil _)
  dsimp only [start] at phase ⊢
  rw [low,lens,phase,word,fixed_total]

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin
