import TurmiteLean.Parity.OverflowDistance

/-! How much inward overflow can accrue between two physical clocks?
Use the original tolerances throughout, without restarting the pairs
or the running balances at the left end of the slice. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance

private theorem end_fits (b : Nat) (f : List Event → Int) (pre t : List Event) (x : Ledger)
    (good : x.fits b (f pre)) : (scan b f pre t x).fits b (f (pre++t)) := by
  induction t generalizing pre x with
  | nil => simpa [scan]
  | cons e t ih =>
    have h := ih (pre++[e]) (x.shift b (f (pre++[e]))) (x.shift_spec _ _).2.2
    simpa [scan] using h

theorem book_fits (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :
    (book start S k t).fits (tolerance S k) (completedLine start S k t) := by
  have z : completedLine start S k [] = 0 := by
    unfold completedLine
    induction S.filter (fun c => siteLine c == k) with
    | nil => rfl
    | cons c cs ih =>
      have e : completed (start c) (exits c []) = 0 := by unfold completed; split <;> rfl
      simp [e,ih]
  simpa [book] using end_fits (tolerance S k) (completedLine start S k) [] t ⟨0,0⟩
    (by simp [Ledger.fits,z])

theorem held_bound (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :
    -(space S ks : Int) ≤ held start S ks t ∧ held start S ks t ≤ (space S ks : Int) := by
  induction ks with
  | nil => simp [held,space]
  | cons k ks ih =>
    have h := book_fits start S k t
    unfold Ledger.fits at h
    simp only [held,space,List.map_cons,List.sum_cons] at ih ⊢
    have abs : (balance start S k t).natAbs ≤ tolerance S k := by
      dsimp only [balance,orient]
      split <;> omega
    omega

private theorem unchanged (c : Cell) (t : List Event) (away : ∀ e ∈ t, e.1 ≠ c) :
    exits c t = [] := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨x,d⟩ := e
    have h : x ≠ c := away (x,d) (by simp)
    have q := ih (fun e he => away _ (by simp [he]))
    simp [exits,h] at q ⊢
    exact q

private def tailAt (start : SymbolField) (t : List Event) (c : Cell) :=
  ((exits c t).map directionSign).sum - 2*completed (start c) (exits c t)

private theorem site_change (start : SymbolField) (pre mid : List Event) (c : Cell) :
    (tailAt start (pre++mid) c - tailAt start pre c).natAbs ≤ 2 := by
  have left := residual (start c) (exits c pre) (exits c mid)
  have right := residual (start c) (exits c (pre++mid)) []
  have app : exits c (pre++mid) = exits c pre ++ exits c mid := by simp [exits]
  rw [List.append_nil,app] at right
  unfold tailAt
  rw [app]
  omega

private theorem selected_change (start : SymbolField) (pre mid : List Event) (U : List Cell)
    (sub : ∀ e ∈ mid, e.1 ∈ U) (S : List Cell) :
    (((S.map (tailAt start (pre++mid))).sum - (S.map (tailAt start pre)).sum)).natAbs ≤
      2*(S.filter U.contains).length := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    by_cases hit : c ∈ U
    · have := site_change start pre mid c
      simp [hit] at ih ⊢
      omega
    · have e : exits c mid = [] := unchanged c mid (fun x hx h => hit (h ▸ sub x hx))
      have same : tailAt start (pre++mid) c = tailAt start pre c := by
        have add : exits c (pre++mid) = exits c pre ++ exits c mid := by simp [exits]
        simp [tailAt,add,e]
      simp [hit,same]
      omega


private theorem tail_formula (σ : SymbolField) (a n : Nat) (S : List Cell) (nd : S.Nodup)
    (sub : ∀ e ∈ trace σ a n, e.1 ∈ S) (k : LineKey) (pre post : List Event)
    (eq : pre++post = trace σ a n) :
    residualSign (W σ a).symbols S k pre = orient k
      (((S.filter fun c => siteLine c == k).map (tailAt (W σ a).symbols pre)).sum) := by
  rw [residualSign,by_line σ a n S k nd pre post eq sub]
  unfold completedLine
  congr 1
  induction S.filter (fun c => siteLine c == k) with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← ih,tailAt]
    omega

/-- Across a slice the two unmatched endpoint reads can change the
aggregate signed residual by at most two per site visited there. All
sites outside the slice keep their contribution exactly. -/
theorem tail_change (σ : SymbolField) (a n : Nat) (S : List Cell) (nd : S.Nodup)
    (sub : ∀ e ∈ trace σ a n, e.1 ∈ S) (ks : List LineKey) (keys : ks.Nodup)
    (pre mid : List Event) (eq : pre++mid = trace σ a n)
    (U : List Cell) (cover : ∀ e ∈ mid, e.1 ∈ U) :
    let start := (W σ a).symbols
    (tailSum start S ks (pre++mid) - tailSum start S ks pre).natAbs ≤ 2*U.length := by
  intro start
  let active := S.filter U.contains
  have size : active.length ≤ U.length := List.Nodup.length_le_of_subset (nd.filter U.contains)
    (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)
  have per (k : LineKey) : (residualSign start S k (pre++mid) -
      residualSign start S k pre).natAbs ≤ 2*capacity active k := by
    dsimp only [start]
    rw [tail_formula σ a n S nd sub k _ [] (by simpa using eq),tail_formula σ a n S nd sub k _ mid eq]
    have h := selected_change start pre mid U cover (S.filter fun c => siteLine c == k)
    have comm : ((S.filter fun c => siteLine c == k).filter U.contains).length =
        capacity active k := by
      simp only [capacity,active,List.filter_filter]
      simp [Bool.and_comm]
    rw [comm] at h
    dsimp only [start,orient] at *
    split <;> omega
  have agg (K : List LineKey) : (tailSum start S K (pre++mid) - tailSum start S K pre).natAbs ≤
      2*(K.map (capacity active)).sum := by
    induction K with
    | nil => exact Nat.le_refl 0
    | cons k K ih =>
      have := per k
      simp only [tailSum,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have := agg ks
  have := capacity_total active ks keys
  omega

private theorem signed_append (ks : List LineKey) (p t : List Event) :
    signedNet ks (p++t) = signedNet ks p + signedNet ks t := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have line : orient k (net k (p++t)) = orient k (net k p) + orient k (net k t) := by
      simp only [net,List.map_append,List.sum_append,orient]
      split <;> omega
    simp only [signedNet,List.map_cons,List.sum_cons] at ih ⊢
    omega


/-- Bound the growth of the inward count between *any two prefixes* of
the gap. U can be the set already touched at the first cut, provided
no further site is explored during this slice. S and the clipping bands
refer to the entire gap. -/
theorem slice_growth (σ : SymbolField) (a i j : Nat) (L S U : List Cell) (nd : S.Nodup)
    (sub : ∀ e ∈ trace σ a (i+j), e.1 ∈ S)
    (foot : ∀ e ∈ trace σ (a+i) j, e.1 ∈ L)
    (cover : ∀ e ∈ trace σ (a+i) j, e.1 ∈ U) :
    let start := (W σ a).symbols
    let ks := otherLines (footprintLines L)
    let p := trace σ a i
    let t := trace σ a (i+j)
    let m := trace σ (a+i) j
    2*((insideCount start S ks t : Int) - insideCount start S ks p) ≤
      2*((outside start S ks t : Int) - outside start S ks p) +
      centralCount m + radius (W σ (a+i)).cell - radius (W σ (a+i+j)).cell +
      2*(U.length : Int) + 4*(space S ks : Int) := by
  intro start ks p t m
  have keys : ks.Nodup :=
    (show (footprintLines L).Nodup from distinct_keys _).filter _
  have link : p ++ m = t := (trace_append σ a i j).symm
  have tail := tail_change σ a (i+j) S nd sub ks keys p m link U cover
  rw [link] at tail
  have old := signed_balance start S ks p
  have new := signed_balance start S ks t
  have h₁ := held_bound start S ks p
  have h₂ := held_bound start S ks t
  have sum := signed_append ks p m
  rw [link] at sum
  have motion : signedNet ks m = radius (W σ (a+i)).cell - radius (W σ (a+i+j)).cell +
      centralCount m := distance_net σ (a+i) j L foot
  dsimp only [start] at *
  omega

def touched (t : List Event) := (t.map Prod.fst).eraseDups

theorem touched_mem (t : List Event) (e : Event) (h : e ∈ t) : e.1 ∈ touched t :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)

/-- Count distinct additions before and after the cuts. The right hand
side includes the cost of revisiting the old support. Any excess needs
genuine first departures in this gap. -/
theorem force_growth (σ : SymbolField) (a i j : Nat) (L S : List Cell) (nd : S.Nodup)
    (sub : ∀ e ∈ trace σ a (i+j), e.1 ∈ S)
    (foot : ∀ e ∈ trace σ (a+i) j, e.1 ∈ L) :
    let start := (W σ a).symbols
    let ks := otherLines (footprintLines L)
    let p := trace σ a i
    let t := trace σ a (i+j)
    let m := trace σ (a+i) j
    2*((outside start S ks t : Int) - outside start S ks p) +
      centralCount m + radius (W σ (a+i)).cell - radius (W σ (a+i+j)).cell +
      2*((touched p).length : Int) + 4*(space S ks : Int) <
      2*((insideCount start S ks t : Int) - insideCount start S ks p) →
    ∃ e ∈ m, e.1 ∉ touched p := by
  intro start ks p t m high
  apply Classical.byContradiction
  intro none
  have old (e : Event) (inM : e ∈ m) : e.1 ∈ touched p :=
    Classical.byContradiction (fun no => none ⟨e,inM,no⟩)
  exact (Int.not_lt.mpr (slice_growth σ a i j L S (touched p) nd sub foot old)) high


theorem book_snoc (start : SymbolField) (S : List Cell) (k : LineKey)
    (pre : List Event) (e : Event) :
    book start S k (pre++[e]) = (book start S k pre).shift (tolerance S k)
      (completedLine start S k (pre++[e])) := by
  have run (b : Nat) (f : List Event → Int) (p v : List Event) (x : Ledger) :
      scan b f p (v++[e]) x = (scan b f p v x).shift b (f (p++(v++[e]))) := by
    induction v generalizing p x with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.cons_append,scan,ih,List.append_assoc,List.nil_append]
  simpa [book] using run (tolerance S k) (completedLine start S k) [] pre ⟨0,0⟩

theorem line_mono (start : SymbolField) (S : List Cell) (k : LineKey) (pre mid : List Event) :
    inward k (book start S k pre) ≤ inward k (book start S k (pre++mid)) ∧
    outward k (book start S k pre) ≤ outward k (book start S k (pre++mid)) := by
  induction mid generalizing pre with
  | nil => simp
  | cons e es ih =>
    have next := ih (pre++[e])
    have spec := (book start S k pre).shift_spec (tolerance S k)
      (completedLine start S k (pre++[e]))
    rw [List.append_assoc,List.singleton_append,book_snoc] at next
    cases pol : toward k <;> simp [inward,outward,pol] at next ⊢ <;> omega

/-- One specified line cannot account for more than the increase of
the total inward overflow. -/
theorem one_line_growth (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (k : LineKey) (mem : k ∈ ks) (pre mid : List Event) :
    (inward k (book start S k (pre++mid)) : Int) - inward k (book start S k pre) ≤
      (insideCount start S ks (pre++mid) : Int) - insideCount start S ks pre := by
  have all (K : List LineKey) : insideCount start S K pre ≤ insideCount start S K (pre++mid) := by
    induction K with
    | nil => exact Nat.le_refl _
    | cons w ws ih => exact Nat.add_le_add (line_mono start S w pre mid).1 ih
  induction ks with
  | nil => simp at mem
  | cons x xs ih =>
    have rest := all xs
    have one := (line_mono start S x pre mid).1
    simp only [insideCount,List.map_cons,List.sum_cons] at rest ih ⊢
    rcases List.mem_cons.mp mem with eq|more
    · subst x
      omega
    · have := ih more
      omega

private theorem radius_reached (σ : SymbolField) (a n : Nat) (v : Int)
    (high : v ≤ radius (W σ a).cell) (low : radius (W σ (a+n)).cell < v) :
    ∃ e ∈ trace σ a n, radius e.1 = v := by
  induction n generalizing a with
  | zero => simp at low; omega
  | succ n ih =>
    by_cases eq : radius (W σ a).cell = v
    · exact ⟨((W σ a).cell,exitSide (W σ a)),by simp [trace],eq⟩
    have next (c : Cell) (d : Side) : radius c ≤ radius (neighbour c d) + 1 := by
      cases d <;> simp [radius,neighbour] <;> omega
    have step : radius (W σ a).cell ≤ radius (W σ (a+1)).cell + 1 :=
      next _ (exitSide (W σ a))
    rw [show a+(n+1) = a+1+n by omega] at low
    obtain ⟨e,mem,he⟩ := ih (a+1) (by omega) low
    exact ⟨e,by rw [trace]; exact List.mem_cons_of_mem _ mem,he⟩

/-- Each unit of net decrease in distance needs a distinct radius among
the departure sites, including the starting point. -/
theorem radius_loss (σ : SymbolField) (a n : Nat) (U : List Cell)
    (cover : ∀ e ∈ trace σ a n, e.1 ∈ U) :
    radius (W σ a).cell - radius (W σ (a+n)).cell ≤ (U.length : Int) := by
  let top := radius (W σ a).cell
  let bot := radius (W σ (a+n)).cell
  let levels := U.map (fun c => (top - radius c).toNat)
  have sub : List.range (top-bot).toNat ⊆ levels := by
    intro j hj
    have hj' := List.mem_range.mp hj
    have lo : bot < top-j := by omega
    obtain ⟨e,mem,he⟩ := radius_reached σ a n (top-j) (by change _ ≤ top; omega) lo
    exact List.mem_map.mpr ⟨e.1,cover e mem,by rw [he]; omega⟩
  have size := List.Nodup.length_le_of_subset List.nodup_range sub
  simp only [List.length_range,levels,List.length_map] at size
  change top-bot ≤ _
  omega

def additions (pre mid : List Event) :=
  (touched mid).filter fun c => !(touched pre).contains c

/-- A quantitative version for any particular non-return line. Write
P for the number already touched and N for first touches in the slice.
After paying for central contacts, outward overflow and the bands, each
extra three units of twice the inward overflow require another site. -/
theorem line_exploration (σ : SymbolField) (a i j : Nat) (L S : List Cell) (nd : S.Nodup)
    (sub : ∀ e ∈ trace σ a (i+j), e.1 ∈ S)
    (foot : ∀ e ∈ trace σ (a+i) j, e.1 ∈ L)
    (k : LineKey) (mem : k ∈ otherLines (footprintLines L)) :
    let start := (W σ a).symbols
    let ks := otherLines (footprintLines L)
    let p := trace σ a i
    let t := trace σ a (i+j)
    let m := trace σ (a+i) j
    2*((inward k (book start S k t) : Int) - inward k (book start S k p)) ≤
      2*((outside start S ks t : Int) - outside start S ks p) +
      centralCount m + 4*(space S ks : Int) +
      3*((touched p).length : Int) + 3*((additions p m).length : Int) := by
  intro start ks p t m
  let U := touched p ++ additions p m
  have cover (e : Event) (h : e ∈ m) : e.1 ∈ U := by
    by_cases hit : e.1 ∈ touched p
    · exact List.mem_append.mpr (.inl hit)
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨touched_mem _ e h,by simp [hit]⟩))
  have slice := slice_growth σ a i j L S U nd sub foot cover
  have loss := radius_loss σ (a+i) j U cover
  have line := one_line_growth start S ks k mem p m
  have join : p++m = t := (trace_append σ a i j).symm
  rw [join] at line
  have len : U.length = (touched p).length + (additions p m).length := List.length_append
  change 2*((insideCount start S ks t : Int) - insideCount start S ks p) ≤
    2*((outside start S ks t : Int) - outside start S ks p) +
    centralCount m + radius (W σ (a+i)).cell - radius (W σ (a+i+j)).cell +
    2*(U.length : Int) + 4*(space S ks : Int) at slice
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance
