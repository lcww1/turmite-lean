import TurmiteLean.Parity.OverflowGrowth

/-! A charged departure repeats a directed edge, including its target.
There are at most n-s noninitial departures in an interval of n steps
on s touched sites. This controls the full charge outright for n ≤ m. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance

private theorem finish_pair (xs : List Side) (d : Side) :
    (pairScore (xs++[d]) - pairScore xs).natAbs ≤ 1 ∧
    (pairScore (xs++[d]) ≠ pairScore xs → ∃ e ∈ xs, directionSign e = directionSign d) := by
  match xs with
  | [] => simp [pairScore]
  | [e] =>
    by_cases s : directionSign e = directionSign d
    · have unit : (directionSign e).natAbs = 1 := by cases e <;> decide
      simp [pairScore,s,show (directionSign d).natAbs = 1 by rw [← s]; exact unit]
    · simp [pairScore,s]
  | x::y::xs =>
    obtain ⟨cost,hit⟩ := finish_pair xs d
    simp only [List.cons_append,pairScore]
    rw [Int.add_sub_add_left]
    refine ⟨cost,fun h => ?_⟩
    obtain ⟨e,mem,sign⟩ := hit (fun e => h (by rw [e]))
    exact ⟨e,by simp [mem],sign⟩

private theorem finish_read (s : Symbol) (xs : List Side) (d : Side) :
    (completed s (xs++[d]) - completed s xs).natAbs ≤ 1 ∧
    (completed s (xs++[d]) ≠ completed s xs → ∃ e ∈ xs, directionSign e = directionSign d) := by
  unfold completed
  split
  · exact finish_pair xs d
  · cases xs with
    | nil => simp [pairScore]
    | cons a xs =>
      obtain ⟨cost,hit⟩ := finish_pair xs d
      simp only [List.cons_append,List.drop_succ_cons,List.drop_zero]
      refine ⟨cost,fun h => ?_⟩
      obtain ⟨e,mem,sign⟩ := hit h
      exact ⟨e,List.mem_cons_of_mem _ mem,sign⟩

private theorem changed_site (s : SymbolField) (S : List Cell) (p : List Event) (e : Event)
    (h : (S.map fun c => completed (s c) (exits c (p++[e]))).sum ≠
      (S.map fun c => completed (s c) (exits c p)).sum) :
    ∃ d, (e.1,d) ∈ p ∧ directionSign d = directionSign e.2 := by
  induction S with
  | nil => simp at h
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons] at h
    by_cases change : completed (s c) (exits c (p++[e])) ≠ completed (s c) (exits c p)
    · obtain ⟨x,d⟩ := e
      by_cases eq : x = c
      · subst x
        have app : exits c (p++[(c,d)]) = exits c p ++ [d] := by simp [exits]
        rw [app] at change
        obtain ⟨a,mem,sign⟩ := (finish_read _ _ _).2 change
        obtain ⟨⟨y,b⟩,inP,val⟩ := List.mem_filterMap.mp mem
        simp at val
        obtain ⟨rfl,rfl⟩ := val
        exact ⟨_,inP,sign⟩
      · simp [exits,eq] at change
    · exact ih (by omega)

private theorem prior_edge (σ : SymbolField) (a i : Nat) (start : SymbolField) (S : List Cell)
    (k : LineKey) (change : book start S k (trace σ a (i+1)) ≠ book start S k (trace σ a i)) :
    ((W σ (a+i)).cell,exitSide (W σ (a+i))) ∈ trace σ a i := by
  let x := (W σ (a+i)).cell
  let d := exitSide (W σ (a+i))
  let p := trace σ a i
  have app : trace σ a (i+1) = p++[(x,d)] := by rw [trace_append]; simp [trace,p,x,d]
  have changed : completedLine start S k (p++[(x,d)]) ≠ completedLine start S k p := by
    intro same
    rw [app,book_snoc,same] at change
    have h := book_fits start S k p
    unfold Ledger.fits at h
    apply change
    have fixed : ∀ (l : Ledger) (b : Nat) (z : Int), l.fits b z → l.shift b z = l := by
      rintro ⟨u,v⟩ b z ok
      dsimp only [Ledger.shift,Ledger.fits] at *
      congr 1 <;> omega
    exact fixed _ _ _ h
  obtain ⟨e,old,sign⟩ := changed_site start _ p (x,d) changed
  have oldAxis := physical_key σ a i (x,e) old
  have newAxis := physical_key σ a (i+1) (x,d) (by rw [app]; simp)
  have same : e = d := by
    have eq : axisKey (x,e) = axisKey (x,d) := oldAxis.symm.trans newAxis
    change directionSign e = directionSign d at sign
    have unique (u v : Side) (axis : axisKey (x,u) = axisKey (x,v))
        (dir : directionSign u = directionSign v) : u = v := by
      cases u <;> cases v <;> simp [axisKey,directionSign] at axis dir ⊢
    exact unique e d eq sign
  rw [same] at old
  exact old


/-- An overflow uses a directed edge already used since the gap opened.
Both endpoints have therefore been touched by the time of the overflow,
even when it is the last departure of the interval. -/
theorem overflow_repeats (σ : SymbolField) (a i : Nat) (S : List Cell) (k : LineKey)
    (change : book (W σ a).symbols S k (trace σ a (i+1)) ≠
      book (W σ a).symbols S k (trace σ a i)) :
    ∃ j < i, (W σ (a+j)).cell = (W σ (a+i)).cell ∧
      (W σ (a+j+1)).cell = (W σ (a+i+1)).cell ∧ j+1 < i := by
  have old := prior_edge σ a i _ S k change
  obtain ⟨j,bound,hit⟩ := List.mem_iff_getElem.mp old
  have step := VisitOrder.trace_at σ a i j _ ((List.getElem?_eq_getElem bound).trans (congrArg some hit))
  obtain ⟨pos,dir⟩ := Prod.mk.inj step
  have before : j < i := by rwa [trace_length] at bound
  refine ⟨j,before,pos,?_,?_⟩
  · change neighbour (W σ (a+j)).cell (exitSide (W σ (a+j))) =
      neighbour (W σ (a+i)).cell (exitSide (W σ (a+i)))
    rw [pos,dir]
  · have different (c : Cell) (d : Side) : c ≠ neighbour c d := by
      obtain ⟨x,y⟩ := c
      cases d <;> simp [neighbour] <;> omega
    have next : (W σ (a+j)).cell ≠ (W σ (a+j+1)).cell := different _ (exitSide (W σ (a+j)))
    have ne : i ≠ j+1 := by
      intro e
      rw [e,← Nat.add_assoc] at pos
      exact next pos
    omega

/-- Count visits other than the first at each site of a line. -/
def repeats (S : List Cell) (k : LineKey) (t : List Event) :=
  (((S.filter fun c => siteLine c == k).map fun c => (exits c t).length-1)).sum

private theorem change_le_repeat (s : SymbolField) (S : List Cell) (k : LineKey)
    (p : List Event) (e : Event) :
    (completedLine s S k (p++[e]) - completedLine s S k p).natAbs + repeats S k p ≤
      repeats S k (p++[e]) := by
  unfold completedLine repeats
  induction S.filter (fun c => siteLine c == k) with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    have localCost :
        (completed (s c) (exits c (p++[e])) - completed (s c) (exits c p)).natAbs +
        ((exits c p).length-1) ≤ (exits c (p++[e])).length-1 := by
      obtain ⟨x,d⟩ := e
      by_cases eq : x = c
      · subst x
        have app : exits c (p++[(c,d)]) = exits c p ++ [d] := by simp [exits]
        rw [app]
        have h := finish_read (s c) (exits c p) d
        generalize exits c p = xs at *
        cases xs with
        | nil => unfold completed; split <;> simp [pairScore]
        | cons x xs =>
          simp only [List.length_append,List.length_cons,List.length_nil]
          omega
      · simp [exits,eq]
    simp only [List.map_cons,List.sum_cons]
    omega

theorem overflow_le_repeats (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :
    overflow (tolerance S k) start S k t ≤ repeats S k t := by
  change max (book start S k t).pos (book start S k t).neg ≤ _
  rw [← List.reverse_reverse t]
  generalize t.reverse = ys
  induction ys with
  | nil => exact Nat.zero_le _
  | cons e xs ih =>
    rw [List.reverse_cons]
    generalize xs.reverse = p at *
    have good := book_fits start S k p
    have cost := change_le_repeat start S k p e
    rw [book_snoc]
    dsimp only [Ledger.shift,Ledger.fits] at *
    omega


private theorem repeat_sum (S : List Cell) (ks : List LineKey) (keys : ks.Nodup) (t : List Event) :
    (ks.map fun k => repeats S k t).sum ≤ (S.map fun c => (exits c t).length-1).sum := by
  have add (c : Cell) (cs : List Cell) (lines : List LineKey) :
      (lines.map fun k => repeats (c::cs) k t).sum =
      (lines.map fun k => repeats cs k t).sum + lines.count (siteLine c)*((exits c t).length-1) := by
    induction lines with
    | nil => simp
    | cons k ks ih =>
      by_cases hit : siteLine c = k <;>
        simp [repeats,hit,Ne.symm,Nat.add_mul] at ih ⊢ <;> omega
  induction S with
  | nil => simp [repeats,List.map_const',List.sum_replicate_nat]
  | cons c cs ih =>
    rw [add,keys.count]
    simp only [List.map_cons,List.sum_cons]
    split <;> simp <;> omega

private theorem repeats_total (t : List Event) :
    ((touched t).map fun c => (exits c t).length-1).sum + (touched t).length = t.length := by
  have eq := sum_by_site (fun _ _ => (1 : Int)) (touched t) t (distinct_keys _) (touched_mem t)
  simp [List.map_const',List.sum_replicate_int] at eq
  have aux (cs : List Cell) (sub : cs ⊆ touched t) :
      ((cs.map fun c => (exits c t).length-1).sum : Int) + cs.length =
        (cs.map fun c => ((exits c t).length : Int)).sum := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have here := sub (show c ∈ c::cs by simp)
      obtain ⟨⟨x,d⟩,he,hx⟩ := List.mem_map.mp (List.mem_eraseDups.mp here)
      change x = c at hx
      subst x
      have has : d ∈ exits c t := List.mem_filterMap.mpr ⟨(c,d),he,by simp⟩
      have positive := List.length_pos_of_mem has
      have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have := aux (touched t) (fun _ h => h)
  omega

private theorem gate_le_repeats (t : List Event) :
    gateBudget ((exits gate t).count .north) ((exits gate t).count .south) ≤
      repeats (touched t) row t := by
  have bound := List.count_le_length (l := exits gate t) (a := Side.north)
  by_cases h : gate ∈ touched t
  · have mem : (exits gate t).length-1 ∈
        (((touched t).filter fun c => siteLine c == row).map fun c => (exits c t).length-1) :=
      List.mem_map.mpr ⟨gate,List.mem_filter.mpr ⟨h,by decide⟩,rfl⟩
    have one {v : Nat} {xs : List Nat} (h : v ∈ xs) : v ≤ xs.sum := by
      induction xs with
      | nil => simp at h
      | cons a xs ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp h with rfl | tail
        · omega
        · have := ih tail
          omega
    have total := one mem
    unfold gateBudget repeats
    omega
  · have empty : exits gate t = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro d hd
      obtain ⟨⟨x,e⟩,mem,eq⟩ := List.mem_filterMap.mp hd
      simp at eq
      exact h (eq.1 ▸ touched_mem t (x,e) mem)
    simp [empty,gateBudget]

/-- Disjoint accounting. The gate uses repeats on its own row, and the
remaining lines use at most one unit for each noninitial departure. -/
theorem repeat_budget (t : List Event) (start : SymbolField) (ks : List LineKey)
    (keys : ks.Nodup) :
    let S := touched t
    gateBudget ((exits gate t).count .north) ((exits gate t).count .south) +
      spill start S (otherLines ks) t + S.length ≤ t.length := by
  intro S
  have rest (K : List LineKey) :
      spill start S K t ≤ (K.map fun k => repeats S k t).sum := by
    induction K with
    | nil => exact Nat.le_refl _
    | cons k ks ih => exact Nat.add_le_add (overflow_le_repeats start S k t) ih
  have nd : (row :: otherLines ks).Nodup :=
    List.nodup_cons.mpr ⟨by simp [otherLines],keys.filter _⟩
  have line := repeat_sum S _ nd t
  rw [List.map_cons,List.sum_cons] at line
  have both := Nat.add_le_add (gate_le_repeats t) (rest (otherLines ks))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans both line) _) (Nat.le_of_eq (repeats_total t))

/-- An unconditional footprint-area result. Every physical interval with
at most m departures satisfies the new target, for every starting phase. -/
theorem short_budget (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (L : List Cell) (short : n ≤ L.length) :
    let t := trace σ a n
    let S := touched t
    let r := lapIndex σ hb (a+n) - lapIndex σ hb a
    gateBudget r ((exits gate t).count .south) +
      spill (W σ a).symbols S (otherLines (footprintLines L)) t ≤ L.length-S.length := by
  intro t S r
  have exactCount : (exits gate t).count .north = r := by
    have := returns_count σ hb a n
    dsimp only [t,r]
    omega
  have bound := repeat_budget t (W σ a).symbols (footprintLines L) (distinct_keys _)
  have len : t.length = n := trace_length σ a n
  rw [exactCount,len] at bound
  dsimp only [S]
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance
