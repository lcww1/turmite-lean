import TurmiteLean.Parity.SpatialPartition

/-! Signed completions on the row just below the mirror line. The gate
is the unique site from which a north departure ends a canonical lap. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin

def gate : Cell := (0,-1)
def row : LineKey := (.vertical,-1)

/-- At the gate a north departure and a north-facing return one step
later are equivalent. -/
theorem gate_iff_return (σ : SymbolField) (hb : BlockAligned σ) (t : Nat) :
    ((W σ t).cell = gate ∧ exitSide (W σ t) = .north) ↔
      ∃ i, t+1 = returnTime σ hb.finiteRotorSupport i := by
  rw [← atOrigin_iff_returnTime σ hb]
  constructor
  · rintro ⟨pos,d⟩
    change neighbour (W σ t).cell (exitSide (W σ t)) = (0,0) ∧ exitSide (W σ t) = .north
    rw [pos,d]
    decide
  · rintro ⟨pos,d⟩
    refine ⟨?_,d⟩
    rw [W_pred_cell σ t,pos,d]
    rfl

/-- No other site of this line can send the walker north. -/
theorem row_exit (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (t : Nat) (line : siteLine (W σ t).cell = row) :
    exitSide (W σ t) = .south ∨
      ((W σ t).cell = gate ∧ exitSide (W σ t) = .north) := by
  have key := physical_key σ t 1 ((W σ t).cell,exitSide (W σ t)) (by simp [trace])
  let x := (W σ t).cell.1
  have hy : (W σ t).cell.2 = -1 := by
    unfold siteLine row at line
    split at line <;> simp_all
  have hc : (W σ t).cell = (x,-1) := Prod.ext rfl hy
  change siteLine (W σ t).cell = _ at key
  have hx : x%2 = 0 := by
    rw [hc] at line
    simp [siteLine,oddColour,row] at line
    omega
  rw [line] at key
  cases d : exitSide (W σ t) with
  | south => exact .inl rfl
  | north =>
    right
    refine ⟨?_,rfl⟩
    by_cases h : x = 0
    · rw [hc,h]; rfl
    apply False.elim
    apply axis_never_crossed σ hb hr t x hx h
    right
    change axisHalfEdge x = cross ⟨(W σ t).cell,exitSide (W σ t)⟩
    rw [hc,d]
    simp [axisHalfEdge,cross,neighbour,Side.opposite]
  | east | west => simp [d,axisKey,row] at key

/-- Two south departures at the gate have a north departure strictly
between them. A second south in the same lap would repeat an exit. -/
theorem south_separated (σ : SymbolField) (hb : BlockAligned σ) (a b : Nat) (lt : a < b)
    (pa : (W σ a).cell = gate) (pb : (W σ b).cell = gate)
    (da : exitSide (W σ a) = .south) (db : exitSide (W σ b) = .south) :
    ∃ t, a < t ∧ t < b ∧ (W σ t).cell = gate ∧ exitSide (W σ t) = .north := by
  obtain ⟨i,lo,hi⟩ := clock_in_lap σ hb a
  let T := returnTime σ hb.finiteRotorSupport i
  let L := (stageLap σ hb.finiteRotorSupport i).length
  change T ≤ a at lo
  rw [returnTime_succ] at hi
  change a < T + L at hi
  have beyond : T+L ≤ b := by
    apply Nat.le_of_not_lt
    intro h
    have opp := VisitOrder.opposite_exits_in_lap σ hb i (a-T) (b-T)
      (show a-T < L by omega) (show b-T < L by omega) (by omega)
    dsimp only at opp
    simp only [T] at lo opp
    rw [Nat.add_sub_of_le lo,Nat.add_sub_of_le (Nat.le_trans lo (Nat.le_of_lt lt)),
      pa,pb,da,db] at opp
    exact Side.opposite_ne .south (opp rfl).symm
  have home := (gate_iff_return σ hb (T+L-1)).mpr
    ⟨i+1,by rw [returnTime_succ]; change T+L-1+1 = T+L; omega⟩
  have ne : a ≠ T+L-1 := by
    intro e
    rw [← e,da] at home
    cases home.2
  exact ⟨T+L-1,by omega,by omega,home⟩


/-- No suffix begins with two south departures. -/
private def Apart (xs : List Side) : Prop :=
  ∀ u v, xs ≠ u ++ Side.south :: Side.south :: v

private theorem Apart.tail {d : Side} {xs : List Side} (h : Apart (d::xs)) : Apart xs := by
  intro u v e
  exact h (d::u) v (by rw [e]; rfl)

private theorem first_south (σ : SymbolField) (a n : Nat) (xs : List Side)
    (h : exits gate (trace σ a n) = .south :: xs) :
    ∃ b, a ≤ b ∧ (W σ b).cell = gate ∧ exitSide (W σ b) = .south ∧
      ∀ t, a ≤ t → t < b → (W σ t).cell ≠ gate := by
  induction n generalizing a with
  | zero => simp [trace,exits] at h
  | succ n ih =>
    by_cases p : (W σ a).cell = gate
    · simp [trace,exits,p] at h
      exact ⟨a,Nat.le_refl _,p,h.1,by intros; omega⟩
    · simp [trace,exits,p] at h
      obtain ⟨b,lo,hb,d,none⟩ := ih (a+1) h
      refine ⟨b,by omega,hb,d,?_⟩
      intro t ha ht
      by_cases h : t = a
      · rwa [h]
      · exact none t (by omega) ht

private theorem gate_apart (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) :
    Apart (exits gate (trace σ a n)) := by
  induction n generalizing a with
  | zero => intro u v; simp [trace,exits]
  | succ n ih =>
    by_cases p : (W σ a).cell = gate
    · have eq : exits gate (trace σ a (n+1)) =
          exitSide (W σ a) :: exits gate (trace σ (a+1) n) := by simp [trace,exits,p]
      rw [eq]
      intro u v h
      cases u with
      | cons d u => exact ih (a+1) u v (List.cons.inj h).2
      | nil =>
        obtain ⟨da,tail⟩ := List.cons.inj h
        obtain ⟨b,lo,pb,db,none⟩ := first_south σ (a+1) n v tail
        obtain ⟨t,gt,lt,pos,_⟩ := south_separated σ hb a b lo p pb da db
        exact none t gt lt pos
    · simpa [trace,exits,p] using ih (a+1)

private theorem off_gate (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (c : Cell) (line : siteLine c = row) (away : c ≠ gate) :
    ∀ d ∈ exits c (trace σ a n), d = .south := by
  intro d hd
  obtain ⟨⟨x,e⟩,mem,val⟩ := List.mem_filterMap.mp hd
  simp at val
  obtain ⟨rfl,rfl⟩ := val
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
  have h := VisitOrder.trace_at σ a n j _ ((List.getElem?_eq_getElem hj).trans (congrArg some eq))
  have pos := congrArg Prod.fst h
  have dir := congrArg Prod.snd h
  dsimp only at pos dir
  rw [← pos] at line away
  rw [← dir]
  exact (row_exit σ hb hr _ line).resolve_right fun h => away h.1

private theorem gate_axis (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) : ∀ d ∈ exits gate (trace σ a n), d = .south ∨ d = .north := by
  induction n generalizing a with
  | zero => simp [trace,exits]
  | succ n ih =>
    by_cases p : (W σ a).cell = gate
    · have line : siteLine (W σ a).cell = row := by rw [p]; decide
      have h := (row_exit σ hb hr a line).imp_right And.right
      simpa [trace,exits,p] using And.intro h (ih (a+1))
    · simpa [trace,exits,p] using ih (a+1)


private def Vertical (xs : List Side) : Prop := ∀ d ∈ xs, d = .south ∨ d = .north

private theorem Vertical.tail {d : Side} {xs : List Side} (h : Vertical (d::xs)) :
    Vertical xs := fun e he => h e (List.mem_cons_of_mem _ he)

private theorem gate_count (xs : List Side) (h : Apart xs) (v : Vertical xs) :
    0 ≤ pairScore xs ∧ 2 * pairScore xs ≤ (xs.count .north : Int) := by
  match xs with
  | [] => decide
  | [d] => simp [pairScore]
  | d :: e :: rest =>
    have ne := h [] rest
    have tail := gate_count rest h.tail.tail v.tail.tail
    rcases v d (by simp) with rfl|rfl <;> rcases v.tail e (by simp) with rfl|rfl <;>
      simp [pairScore,directionSign] at ne ⊢ <;> omega

private theorem gate_mono (xs ys : List Side) (h : Apart (xs++ys)) (v : Vertical (xs++ys)) :
    pairScore xs ≤ pairScore (xs++ys) := by
  match xs with
  | [] => exact (gate_count _ h v).1
  | [d] => exact (gate_count _ h v).1
  | d :: e :: rest =>
    have := gate_mono rest ys h.tail.tail v.tail.tail
    simp only [List.cons_append,pairScore]
    omega

private theorem only_south (xs : List Side) (h : ∀ d ∈ xs, d = .south) :
    pairScore xs = -((xs.length / 2 : Nat) : Int) := by
  match xs with
  | [] => decide
  | [_] => simp [pairScore]
  | d :: e :: rest =>
    have := only_south rest (fun x hx => h x (by simp [hx]))
    rw [pairScore,h d (by simp),h e (by simp)]
    simp [directionSign]
    omega

/-- The sign of every completed pair away from the gate is negative.
In particular the total there depends only on the visit count and phase. -/
theorem off_gate_score (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (c : Cell) (line : siteLine c = row) (away : c ≠ gate)
    (pre tail : List Event) (split : pre++tail = trace σ a n) :
    let skip := if parity ((W σ a).symbols c) = 0 then 0 else 1
    completed ((W σ a).symbols c) (exits c pre) =
      -((((exits c pre).length - skip) / 2 : Nat) : Int) := by
  have sub (d : Side) (mem : d ∈ exits c pre) : d = .south := by
    apply off_gate σ hb hr a n c line away
    rw [← split]
    simp [exits] at mem ⊢
    exact Or.inl mem
  dsimp only [completed]
  split
  · simpa using only_south _ sub
  · simpa using only_south ((exits c pre).drop 1) (fun d hd => sub d (List.mem_of_mem_drop hd))

private theorem index_step (σ : SymbolField) (hb : BlockAligned σ) (a : Nat) :
    lapIndex σ hb (a+1) = lapIndex σ hb a +
      if (W σ a).cell = gate ∧ exitSide (W σ a) = .north then 1 else 0 := by
  let T := returnTime σ hb.finiteRotorSupport
  let i := lapIndex σ hb a
  let j := lapIndex σ hb (a+1)
  have one : T i ≤ a ∧ a < T (i+1) := (clock_in_lap σ hb a).choose_spec
  have two : T j ≤ a+1 ∧ a+1 < T (j+1) := (clock_in_lap σ hb (a+1)).choose_spec
  have weak {u v : Nat} (le : u ≤ v) : T u ≤ T v := by
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (returnTime_lt_of_lt σ hb.finiteRotorSupport lt)
  have le : i ≤ j := Nat.le_of_not_lt (fun h => by have := weak (show j+1 ≤ i from h); omega)
  have after : j ≤ i+1 := by
    apply Nat.le_of_not_lt
    intro h
    have lt : T (i+1) < T j := returnTime_lt_of_lt σ hb.finiteRotorSupport h
    omega
  change j = i + _
  split
  next h =>
    obtain ⟨k,hk⟩ := (gate_iff_return σ hb a).mp h
    have eq : j = k := by unfold j; rw [hk,lapIndex_at_return]
    change a+1 = T k at hk
    have : i ≠ k := by intro e; rw [← e] at hk; omega
    omega
  next h =>
    have ne : a+1 ≠ T (i+1) := fun e => h ((gate_iff_return σ hb a).mpr ⟨_,e⟩)
    have : j ≠ i+1 := by intro e; rw [e] at two; omega
    omega

theorem returns_count (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) :
    (exits gate (trace σ a n)).count .north + lapIndex σ hb a = lapIndex σ hb (a+n) := by
  induction n generalizing a with
  | zero => simp [trace,exits]
  | succ n ih =>
    have step := index_step σ hb a
    have tail := ih (a+1)
    rw [show a+(n+1) = a+1+n by omega,← tail,step]
    by_cases p : (W σ a).cell = gate <;> by_cases d : exitSide (W σ a) = .north <;>
      simp [trace,exits,p,d] <;> omega


private theorem Apart.prefix {u v : List Side} (h : Apart (u++v)) : Apart u := by
  intro x y eq
  exact h x (y++v) (by simp [eq])

private theorem Vertical.prefix {u v : List Side} (h : Vertical (u++v)) :
    Vertical u := fun d hd => h d (List.mem_append_left _ hd)

private theorem split_exits (c : Cell) (xs ys : List Event) :
    exits c (xs++ys) = exits c xs ++ exits c ys := by simp [exits]

def gain (start : SymbolField) (t : List Event) :=
  completed (start gate) (exits gate t)

/-- Gain is nondecreasing on *physical* prefixes, including orphan reads
at either end of the interval. -/
theorem gain_mono (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (pre mid post : List Event) (split : pre++mid++post = trace σ a n) :
    gain (W σ a).symbols pre ≤ gain (W σ a).symbols (pre++mid) := by
  have h := gate_apart σ hb a n
  have v : Vertical (exits gate (trace σ a n)) := gate_axis σ hb hr a n
  rw [← split,split_exits,split_exits] at h v
  unfold gain completed
  rw [split_exits]
  split
  · exact gate_mono _ _ h.prefix v.prefix
  · cases e : exits gate pre with
    | nil =>
      rw [e] at h v
      have hp := h.prefix
      have vp := v.prefix
      simp only [List.nil_append] at hp vp ⊢
      generalize exits gate mid = ms at hp vp ⊢
      cases ms with
      | nil => exact Int.le_refl _
      | cons b bs => exact (gate_count bs hp.tail vp.tail).1
    | cons d ds =>
      rw [e] at h v
      exact gate_mono _ _ h.prefix.tail v.prefix.tail

/-- Each positive unit costs two returns, regardless of how many other
visits were made at the gate. -/
theorem gain_le_returns (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) :
    let p := gain (W σ a).symbols (trace σ a n)
    0 ≤ p ∧ p.natAbs ≤ (lapIndex σ hb (a+n) - lapIndex σ hb a) / 2 := by
  have h := gate_apart σ hb a n
  have v : Vertical (exits gate (trace σ a n)) := gate_axis σ hb hr a n
  have r := returns_count σ hb a n
  let xs := exits gate (trace σ a n)
  have dropped : 0 ≤ pairScore (xs.drop 1) ∧
      2 * pairScore (xs.drop 1) ≤ (xs.count .north : Int) := by
    have sub := (List.drop_sublist 1 xs).count_le .north
    change Apart xs at h
    change Vertical xs at v
    generalize xs = ys at h v sub ⊢
    cases ys with
    | nil => decide
    | cons d ds =>
      have := gate_count ds h.tail v.tail
      simp only [List.drop_succ_cons,List.drop_zero] at sub ⊢
      omega
  have := gate_count _ h v
  dsimp only [gain,completed,xs] at *
  split <;> omega

/-- The row score of any group omitting the gate can only decrease. -/
theorem exterior_anti (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (S : List Cell) (away : gate ∉ S)
    (pre mid post : List Event) (split : pre++mid++post = trace σ a n) :
    completedLine (W σ a).symbols S row (pre++mid) ≤
      completedLine (W σ a).symbols S row pre := by
  induction S with
  | nil => exact Int.le_refl _
  | cons c cs ih =>
    have ne : c ≠ gate := fun e => away (by simp [e])
    have rest := ih (fun mem => away (by simp [mem]))
    by_cases line : siteLine c = row
    · have old := off_gate_score σ hb hr a n c line ne pre (mid++post) (by simpa using split)
      have new := off_gate_score σ hb hr a n c line ne (pre++mid) post split
      rw [split_exits,List.length_append] at new
      simp [completedLine,line,split_exits] at rest ⊢
      dsimp only at old new
      omega
    · simpa [completedLine,line] using rest


private theorem zero_line (start : SymbolField) (S : List Cell) (k : LineKey) :
    completedLine start S k [] = 0 := by
  have zero (c : Cell) : completed (start c) (exits c []) = 0 := by
    unfold completed
    split <;> rfl
  simp [completedLine,zero,List.map_const',List.sum_replicate_int]

/-- A piece of the return row entirely outside the gate has no internal
spatial saving. Its width is just its final unsigned debt. -/
theorem exterior_width (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (S : List Cell) (away : gate ∉ S) :
    let t := trace σ a n
    let start := (W σ a).symbols
    (completionWidth start S row t : Int) = -completedLine start S row t := by
  intro t start
  let f := completedLine start S row
  obtain ⟨⟨l,u,lu,low⟩,⟨h,v,hv,high⟩⟩ := prefix_extrema_attained f [] t
  have top := (prefix_extrema_bounds f [] [] t).2
  have bottom := (prefix_extrema_bounds f [] t []).1
  have hi : f h ≤ f [] := exterior_anti σ hb hr a n S away [] h v hv
  have lo : f t ≤ f l := by
    have := exterior_anti σ hb hr a n S away l u [] (by simpa using lu)
    rw [lu] at this
    exact this
  have zero : f [] = 0 := zero_line _ _ _
  simp only [List.nil_append,List.append_nil] at low high top bottom
  have upper : (extrema f [] t).2 = 0 := by omega
  have lower : (extrema f [] t).1 = f t := by omega
  have sub : f t ≤ f [] := exterior_anti σ hb hr a n S away [] t [] (by simp [t])
  have nonneg : 0 ≤ -f t := by omega
  change ((((extrema f [] t).2 - (extrema f [] t).1).natAbs : Nat) : Int) = -f t
  rw [upper,lower,Int.zero_sub,Int.natAbs_of_nonneg nonneg]

private theorem cons_gate (start : SymbolField) (B : List Cell) (t : List Event) :
    completedLine start (gate::B) row t = gain start t + completedLine start B row t := by
  have h : siteLine gate = row := by decide
  simp [completedLine,h,gain]

/-- A difference over an arbitrary ordered slice has positive part bounded
by all gate completions and negative part bounded by all off-gate pairs.
The two prefix orders therefore cost a maximum, even when the high comes first. -/
theorem gate_balance (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (B : List Cell) (away : gate ∉ B) :
    let t := trace σ a n
    let start := (W σ a).symbols
    completionWidth start (gate::B) row t ≤
      max (gain start t).natAbs (completionWidth start B row t) := by
  intro t start
  let f := completedLine start (gate::B) row
  have slice (x y z : List Event) (eq : x++y++z = t) :
      completedLine start B row t ≤ f (x++y) - f x ∧
      f (x++y) - f x ≤ gain start t := by
    have p := gain_mono σ hb hr a n
    have q := exterior_anti σ hb hr a n B away
    have p₀ := p [] x (y++z) (by simpa using eq)
    have p₁ := p x y z eq
    have p₂ := p (x++y) z [] (by simpa using eq)
    have q₀ := q [] x (y++z) (by simpa using eq)
    have q₁ := q x y z eq
    have q₂ := q (x++y) z [] (by simpa using eq)
    rw [eq] at p₂ q₂
    have zero : gain start [] = 0 := by unfold gain completed; split <;> rfl
    simp only [List.nil_append,zero_line] at p₀ q₀
    unfold f
    rw [cons_gate,cons_gate]
    dsimp only [start] at *
    omega
  obtain ⟨⟨l,u,lu,low⟩,⟨h,v,hv,high⟩⟩ := prefix_extrema_attained f [] t
  rw [List.nil_append] at low high
  have middle := prefix_extrema_bounds f [] [] t
  rw [List.nil_append] at middle
  have neg : (completionWidth start B row t : Int) = -completedLine start B row t :=
    exterior_width σ hb hr a n B away
  change ((extrema f [] t).2 - (extrema f [] t).1).natAbs ≤ _
  rcases List.append_eq_append_iff.mp (lu.trans hv.symm) with
    ⟨mid,e,_⟩|⟨mid,e,_⟩
  · have := (slice l mid v (by rw [← e,hv])).2
    rw [← e] at this
    omega
  · have := (slice h mid u (by rw [← e,lu])).1
    rw [← e] at this
    omega

/-- Bound the line by the larger of two final counts. Cells on other lines
can be included in S since their contributions here are zero. -/
theorem row_width_le_gain (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (S : List Cell) (nd : S.Nodup) :
    let t := trace σ a n
    let start := (W σ a).symbols
    completionWidth start S row t ≤
      max (gain start t).natAbs (completedLine start (S.erase gate) row t).natAbs := by
  intro t start
  have off : (completionWidth start (S.erase gate) row t : Int) =
      -completedLine start (S.erase gate) row t :=
    exterior_width σ hb hr a n _ nd.not_mem_erase
  by_cases hit : gate ∈ S
  · have same : completedLine start S row = completedLine start (gate::S.erase gate) row :=
      funext (fun u => completedLine_perm start row u (List.perm_cons_erase hit))
    have eq : completionWidth start S row t = completionWidth start (gate::S.erase gate) row t := by
      unfold completionWidth
      rw [same]
    have q : completionWidth start (gate::S.erase gate) row t ≤
        max (gain start t).natAbs (completionWidth start (S.erase gate) row t) :=
      gate_balance σ hb hr a n _ nd.not_mem_erase
    omega
  · rw [List.erase_of_not_mem hit] at off ⊢
    omega

private theorem north_counter (σ : SymbolField) (hb : BlockAligned σ) (a : Nat) :
    (W σ a).counters ⟨gate,.north⟩ = lapIndex σ hb a := by
  induction a with
  | zero => exact (lapIndex_at_return σ hb 0).symm
  | succ a ih => rw [exit_update σ a gate .north (by decide),ih,index_step]

/-- A gate departure to the south must open a pair. Both gate counters
then have the parity of the current lap. -/
theorem gate_south_even (σ : SymbolField) (hb : BlockAligned σ) (a : Nat)
    (pos : (W σ a).cell = gate) (d : exitSide (W σ a) = .south) :
    parity ((W σ a).symbols gate) = 0 := by
  have bounds := (clock_in_lap σ hb a).choose_spec
  have south := crossing_parity_at_step σ hb (lapIndex σ hb a) a bounds.1 bounds.2
  rw [d,pos] at south
  have phase := exit_parity σ hb a gate .north (by decide)
  rw [north_counter σ hb] at phase
  change (lapIndex σ hb a + (W σ a).counters ⟨gate,.south⟩)%2 = _ at phase
  apply Fin.ext
  change ((W σ a).symbols gate).val % 2 = 0
  omega

private theorem balance (xs : List Side) (v : Vertical xs) :
    2*pairScore xs + (xs.count .south : Int) ≤ (xs.count .north : Int) + 1 ∧
    (xs.count .north : Int) ≤ 2*pairScore xs + xs.count .south + 1 := by
  match xs with
  | [] => decide
  | [d] => cases d <;> decide
  | d :: e :: rest =>
    have := balance rest v.tail.tail
    rcases v d (by simp) with rfl|rfl <;> rcases v.tail e (by simp) with rfl|rfl <;>
      simp [pairScore,directionSign] <;> omega

/-- A south departure consumes a return even when it is the first
gate visit in the gap. Only the last such departure might still be
waiting for its return when the interval ends. -/
theorem return_charge (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) :
    let t := trace σ a n
    let laps := lapIndex σ hb (a+n) - lapIndex σ hb a
    2*(gain (W σ a).symbols t).natAbs + (exits gate t).count .south ≤ laps + 1 := by
  intro t laps
  have positive : 0 ≤ gain (W σ a).symbols t := (gain_le_returns σ hb hr a n).1
  have r : (exits gate t).count .north = laps := by
    have e := returns_count σ hb a n
    unfold t laps
    omega
  rw [← r]
  have v : Vertical (exits gate t) := gate_axis σ hb hr a n
  unfold gain completed at positive ⊢
  split at positive
  next even =>
    rw [ite_eq_left even]
    have := balance _ v
    omega
  next odd =>
    rw [ite_eq_right odd]
    cases h : exits gate t with
    | nil => decide
    | cons d ds =>
      rw [h] at v positive
      have bound := balance _ v.tail
      rcases v d (by simp) with south | north
      · subst d
        obtain ⟨b,lo,pos,dir,none⟩ := first_south σ a n ds h
        have unchanged := W_symbols_of_no_departure σ a (b-a) gate
          (fun j hj => none _ (by omega) (by omega))
        rw [Nat.add_sub_of_le lo] at unchanged
        exact False.elim (odd (by rw [← unchanged]; exact gate_south_even σ hb b pos dir))
      · subst d
        simp at positive ⊢
        omega

/-- Full pairs bought by the return count, discounting gate visits that
depart south. The minimum also covers a gap with no such visits. -/
def gateBudget (laps south : Nat) := min (laps/2) ((laps+1-south)/2)

theorem row_width_le_returns (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (S : List Cell) (nd : S.Nodup) :
    let t := trace σ a n
    let start := (W σ a).symbols
    let laps := lapIndex σ hb (a+n) - lapIndex σ hb a
    completionWidth start S row t ≤
      max (gateBudget laps ((exits gate t).count .south))
        (completedLine start (S.erase gate) row t).natAbs := by
  intro t start laps
  have simple : (gain start t).natAbs ≤ laps / 2 := (gain_le_returns σ hb hr a n).2
  have saving : 2*(gain start t).natAbs + (exits gate t).count .south ≤ laps+1 :=
    return_charge σ hb hr a n
  have bound : completionWidth start S row t ≤
      max (gain start t).natAbs (completedLine start (S.erase gate) row t).natAbs :=
    row_width_le_gain σ hb hr a n S nd
  unfold gateBudget
  omega

/-- Even with a clipped initial or final lap, the bound overstates the
gate gain by at most one. Each complete pair contributes exactly twice
its sign to north minus south. Only the two end reads can be unmatched. -/
theorem gate_budget_tight (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) :
    let t := trace σ a n
    let xs := exits gate t
    let b := gateBudget (xs.count .north) (xs.count .south)
    let g := gain (W σ a).symbols t
    g ≤ (b : Int) ∧ (b : Int) ≤ g + 1 := by
  intro t xs b g
  have simple := gain_le_returns σ hb hr a n
  have charge := return_charge σ hb hr a n
  have laps := returns_count σ hb a n
  have v : Vertical xs := gate_axis σ hb hr a n
  have low : (xs.count .north : Int) ≤ 2*g + xs.count .south + 2 := by
    change (xs.count .north : Int) ≤ 2*completed ((W σ a).symbols gate) xs + xs.count .south + 2
    unfold completed
    split
    · have := (balance xs v).2
      omega
    · generalize xs = ys at v ⊢
      cases ys with
      | nil => decide
      | cons d ds =>
        have := (balance ds v.tail).2
        rcases v d (by simp) with rfl|rfl <;> simp <;> omega
  dsimp only [b,g,xs,t,gateBudget] at *
  omega

private theorem physical_prefix (σ : SymbolField) (a n : Nat)
    (u v : List Event) (eq : u++v = trace σ a n) : u = trace σ a u.length := by
  induction u generalizing a n with
  | nil => simp [trace]
  | cons e u ih =>
    cases n with
    | zero => simp [trace] at eq
    | succ n =>
      simp only [List.cons_append,trace,List.cons.injEq] at eq
      rw [List.length_cons,trace,eq.1,← ih (a+1) n eq.2]

/-- Replace signed gate completions by the two exit counts, keeping the
off-gate negative score. For a gate-free S the latter is obtained directly
from the read counts and starting phases by `off_gate_score`. -/
def countScore (start : SymbolField) (S : List Cell) (t : List Event) : Int :=
  let xs := exits gate t
  (gateBudget (xs.count .north) (xs.count .south) : Int) + completedLine start S row t

def countWidth (start : SymbolField) (S : List Cell) (t : List Event) : Nat :=
  let p := extrema (countScore start S) [] t
  (p.2-p.1).natAbs

/-- The two extrema can occur at unrelated times. The approximation error
is one-sided at every prefix, so the entire width still costs at most one
extra unit, in either direction. Use S for the sites away from the gate. -/
theorem row_width_from_counts (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (S : List Cell) :
    let start := (W σ a).symbols
    let t := trace σ a n
    let w := completionWidth start (gate::S) row t
    let u := countWidth start S t
    w ≤ u + 1 ∧ u ≤ w + 1 := by
  intro start t w u
  let f := completedLine start (gate::S) row
  let g := countScore start S
  have joint (x y : List Event) (eq : x++y = t) :
      f x ≤ g x ∧ g x ≤ f x + 1 ∧
      (extrema f [] t).1 ≤ f x ∧ f x ≤ (extrema f [] t).2 ∧
      (extrema g [] t).1 ≤ g x ∧ g x ≤ (extrema g [] t).2 := by
    have p := prefix_extrema_bounds f [] x y
    have q := prefix_extrema_bounds g [] x y
    rw [List.nil_append,eq] at p q
    have tight := gate_budget_tight σ hb hr a x.length
    refine ⟨?_,?_,p.1,p.2,q.1,q.2⟩
    all_goals
      unfold f g countScore
      rw [cons_gate,physical_prefix σ a n x y eq]
      dsimp only [start] at *
      omega
  obtain ⟨⟨l,v,e₁,h₁⟩,⟨h,z,e₂,h₂⟩⟩ := prefix_extrema_attained f [] t
  obtain ⟨⟨i,j,e₃,h₃⟩,⟨k,m,e₄,h₄⟩⟩ := prefix_extrema_attained g [] t
  simp only [List.nil_append] at h₁ h₂ h₃ h₄
  have a₁ := joint _ _ e₁
  have a₂ := joint _ _ e₂
  have a₃ := joint _ _ e₃
  have a₄ := joint _ _ e₄
  change ((extrema f [] t).2 - (extrema f [] t).1).natAbs ≤
      ((extrema g [] t).2 - (extrema g [] t).1).natAbs + 1 ∧
    ((extrema g [] t).2 - (extrema g [] t).1).natAbs ≤
      ((extrema f [] t).2 - (extrema f [] t).1).natAbs + 1
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin
