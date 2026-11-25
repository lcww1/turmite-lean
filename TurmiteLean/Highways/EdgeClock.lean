import TurmiteLean.Highways.Clock

/-! Edge history bounds the discrepancy between total even and odd tour
time at every north return. No assumption on gap lengths enters. -/
namespace TurmiteLean.Highways.EdgeClock
open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Footprint PrefixClock
open FourLeftFourRight (word)

noncomputable def oddTime : Nat → Nat
  | 0 => 0
  | i+1 => oddTime i + if i%2=1 then L i else 0

noncomputable abbrev edgeBit (i : Nat) (p : LatticeHalfEdge) :=
  (W Parity.blank (T i)).counters p % 2

noncomputable def cellBits (i : Nat) (x : Cell) :=
  edgeBit i ⟨x,(entryPair (oddColour x)).1⟩ + edgeBit i ⟨x,(entryPair (oddColour x)).2⟩

noncomputable def bits (D : List Cell) (i : Nat) := (D.map (cellBits i)).sum

/-- A crossed physical edge has prior crossing parity equal to the tour index
parity; after the crossing its parity is the other one. -/
theorem edge_step (i : Nat) (p : LatticeHalfEdge) :
    edgeBit (i+1) p + (if i%2=1 then 2*gammaIndicator (field i) p else 0) =
      edgeBit i p+gammaIndicator (field i) p := by
  have inc : (W Parity.blank (T (i+1))).counters p =
    (W Parity.blank (T i)).counters p+gammaIndicator (field i) p := by
    rw [W_returnTime_counters Parity.blank blank_blockAligned (i+1),
      W_returnTime_counters Parity.blank blank_blockAligned i,countersIter_succ']
    rfl
  unfold edgeBit
  rw [inc]
  by_cases on : OnGamma (field i) p
  · rw [gammaIndicator_of _ _ on]
    have eqn := history_constant_on_curve Parity.blank blank_blockAligned i on
    have origin := history_origin_label Parity.blank blank_blockAligned i
    change (W Parity.blank (T i)).counters axisEdge%2=(W Parity.blank (T i)).counters p%2 at eqn
    change (W Parity.blank (T i)).counters axisEdge%2=i%2 at origin
    split <;> omega
  · rw [gammaIndicator_of_not _ _ on]
    simp

private theorem cell_step (i : Nat) (x : Cell) :
    cellBits (i+1) x+(if i%2=1 then 2*visitCount (field i) x else 0) =
      cellBits i x+visitCount (field i) x := by
  have a := edge_step i ⟨x,(entryPair (oddColour x)).1⟩
  have b := edge_step i ⟨x,(entryPair (oddColour x)).2⟩
  unfold cellBits visitCount
  by_cases odd : i%2=1 <;> simp [odd] at * <;> omega

private theorem bits_step (i : Nat) (D : List Cell) :
    bits D (i+1)+(if i%2=1 then 2*(D.map (visitCount (field i))).sum else 0) =
      bits D i+(D.map (visitCount (field i))).sum := by
  induction D with
  | nil => simp [bits]
  | cons x D ih =>
    have inc := cell_step i x
    simp only [bits,List.map_cons,List.sum_cons] at *
    by_cases odd : i%2=1 <;> simp [odd] at * <;> omega

private theorem count_add (D : List Cell) (a : Cell) (xs : List Nat) (f : Nat → Cell) :
    (D.map (fun x => (a::xs.map f).countP (fun c => decide (c=x)))).sum =
      (D.map (fun x => (xs.map f).countP (fun c => decide (c=x)))).sum+
      D.countP (fun x => decide (x=a)) := by
  induction D with
  | nil => simp
  | cons b D ih =>
    by_cases h : a=b <;> simp [List.countP_cons,h,eq_comm] at * <;> omega

private theorem zero_sum (D : List Cell) : (D.map (fun _ => (0:Nat))).sum=0 := by
  induction D with
  | nil => rfl
  | cons x D ih => simp [ih]

private theorem counted (xs : List Nat) (f : Nat → Cell) (D : List Cell) (nd : D.Nodup)
    (all : ∀ k∈xs, f k∈D) :
    (D.map (fun x => xs.countP (fun k => decide (f k=x)))).sum = xs.length := by
  induction xs with
  | nil => simpa using zero_sum D
  | cons k xs ih =>
    have h := count_add D (f k) xs f
    simp only [List.countP_map,Function.comp_def] at h
    have tail := ih (fun j hj => all j (by simp [hj]))
    have one := (List.nodup_iff_count_of_mem.mp nd) (f k) (all k (by simp))
    have eqn : D.countP (fun x => decide (x=f k))=1 := by
      rw [List.count_eq_countP] at one
      rw [show (fun x => decide (x=f k))=(fun x => x == f k) by
        funext x; apply Bool.eq_iff_iff.mpr; simp]
      exact one
    rw [show (fun x => (k::xs).countP (fun j => decide (f j=x)))=
        (fun x => (f k::xs.map f).countP (fun c => decide (c=x))) by
          funext x
          simp only [List.countP_cons,List.countP_map,Function.comp_def]]
    simp only [List.length_cons] at *
    omega

private theorem lap_sum (i : Nat) (D : List Cell) (nd : D.Nodup)
    (all : ∀ t, T i≤t → t<T (i+1) → (fast t).cell∈D) :
    (D.map (visitCount (field i))).sum=L i := by
  let f := fun n => (itinerary (field i) n).cell
  have eqn (x : Cell) : visitCount (field i) x=(List.range (L i)).countP (fun n => decide (f n=x)) :=
    ((circuit i).occurrences_eq_visitCount x).symm
  rw [funext eqn]
  rw [counted _ f D nd]
  · simp
  · intro n mem
    have hn := List.mem_range.mp mem
    have inv := prefix_invariant (field i) emptyVisited zeroCounters (circuit i)
      (stageH1 _ blank_blockAligned i) n (Nat.le_of_lt hn)
    have actual : f n=(fast (T i+n)).cell := (congrArg HalfEdge.cell inv.head).symm.trans
      ((both_passes i n (Nat.le_of_lt hn)).1.cell.symm.trans (repeated_trace i n (Nat.le_of_lt hn)).1)
    rw [actual]
    exact all _ (by omega) (by change T i+n<T i+L i; omega)

/-- Every prefix of entire tours satisfies this exact identity. Every odd
crossing edge has one unique entry representative at a visited cell. -/
theorem return_balance (i : Nat) (D : List Cell) (nd : D.Nodup)
    (all : ∀ t, t<T i → (fast t).cell∈D) :
    T i = 2*oddTime i+bits D i := by
  induction i with
  | zero =>
    have h : ∀ x, cellBits 0 x=0 := fun x => rfl
    change 0=0+(D.map (cellBits 0)).sum
    rw [funext h,zero_sum]
  | succ i ih =>
    have step := returnTime_lt Parity.blank blank_blockAligned.finiteRotorSupport i
    change T i<T (i+1) at step
    have prior := ih (fun t ht => all t (by omega))
    have visits := lap_sum i D nd (fun t _ ht => all t ht)
    have charge := bits_step i D
    rw [visits] at charge
    change T i+L i=2*(oddTime i+(if i%2=1 then L i else 0))+bits D (i+1)
    by_cases odd : i%2=1 <;> simp [odd] at * <;> omega

theorem bits_bound (D : List Cell) (i : Nat) : bits D i≤2*D.length := by
  induction D with
  | nil => simp [bits]
  | cons x D ih =>
    have a : cellBits i x≤2 := by unfold cellBits edgeBit; omega
    simp only [bits,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    omega


/-- Odd-tour time is nondecreasing and can gain no more than the elapsed time. -/
private theorem odd_interval {a b : Nat} (order : a≤b) :
    oddTime a≤oddTime b ∧ oddTime b+T a≤oddTime a+T b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le order
  induction d with
  | zero => simp
  | succ d ih =>
    change oddTime a≤oddTime (a+d)+(if (a+d)%2=1 then L (a+d) else 0) ∧
      oddTime (a+d)+(if (a+d)%2=1 then L (a+d) else 0)+T a≤oddTime a+(T (a+d)+L (a+d))
    by_cases odd : (a+d)%2=1 <;> simp [odd] <;> omega

private theorem odd_increment (a : Nat) (pos : 0<a) :
    oddTime (tour (H4 (a+1)))≤oddTime (tour (H4 a))+zeroGap a := by
  let i := tour (H4 a)
  let j := tour (H4 (a+1))
  have even := discovery_tour_even a pos
  change i%2=0 at even
  have same : oddTime (i+1)=oddTime i := by
    change oddTime i+(if i%2=1 then L i else 0)=oddTime i
    simp [even]
  change oddTime j≤oddTime i+(T j-T (i+1))
  by_cases later : i<j
  · have clock := (odd_interval (show i+1≤j by omega)).2
    rw [same] at clock
    omega
  · have clock := (odd_interval (show j≤i by omega)).1
    omega

theorem odd_rank_interval (a k : Nat) (pos : 0<a) :
    oddTime (tour (H4 (a+k)))≤oddTime (tour (H4 a))+zeroWork a k := by
  induction k with
  | zero => simp [zeroWork]
  | succ k ih =>
    have rise := odd_increment (a+k) (by omega)
    rw [zeroWork]
    change oddTime (tour (H4 (a+k+1)))≤_
    omega

/-- Every odd tour completed before a discovery tour belongs to the prefix
zero ledger. The next discovery in the same tour causes no charge. -/
theorem odd_paid (n : Nat) : oddTime (tour (H4 (n+1)))≤Z n := by
  induction n with
  | zero =>
    have hit := (hit_spec llrr 1 (attainable 1).1).2 0
    change (0<H4 1 → 1<1) at hit
    have lo := (bracket (H4 1)).1
    have paid := (odd_interval (Nat.zero_le (tour (H4 1)))).2
    change oddTime (tour (H4 1))+0 ≤ 0+R 1 at paid
    change R 1≤H4 1 at lo
    change oddTime (tour (H4 1))≤0
    omega
  | succ n ih =>
    have inc := odd_increment (n+1) (by omega)
    change oddTime (tour (H4 (n+1+1)))≤zeroWork 1 (n+1)
    rw [zeroWork,Nat.add_comm 1 n]
    change oddTime (tour (H4 (n+1+1)))≤Z n+zeroGap (n+1)
    omega

private theorem bits_and_visits (i : Nat) (D : List Cell) (even : i%2=0) :
    bits D i+(D.map (visitCount (field i))).sum≤2*D.length := by
  have eqn := bits_step i D
  have cap := bits_bound D (i+1)
  simp [even] at eqn
  omega

private theorem sum_le (D : List Cell) (f g : Cell → Nat) (h : ∀ x, f x≤g x) :
    (D.map f).sum≤(D.map g).sum := by
  induction D with
  | nil => simp
  | cons x D ih =>
    have head := h x
    simp only [List.map_cons,List.sum_cons]
    omega

/-- In a partial even tour, each departure spends an entry edge whose initial
bit was zero. Count only departures, including the departure immediately before
the next newly visited cell is reached. -/
theorem even_partial (i d : Nat) (even : i%2=0) (length : d≤L i)
    (D : List Cell) (nd : D.Nodup) (all : ∀ t, t<T i+d → (fast t).cell∈D) :
    T i+d≤2*oddTime i+2*D.length := by
  let f := fun n => (itinerary (field i) n).cell
  have inD (k : Nat) (hk : k∈List.range d) : f k∈D := by
    have less := List.mem_range.mp hk
    have short : k≤L i := by omega
    have inv := prefix_invariant (field i) emptyVisited zeroCounters (circuit i)
      (stageH1 _ blank_blockAligned i) k short
    have actual : f k=(fast (T i+k)).cell := (congrArg HalfEdge.cell inv.head).symm.trans
      ((both_passes i k short).1.cell.symm.trans (repeated_trace i k short).1)
    rw [actual]
    exact all _ (by omega)
  have used := counted (List.range d) f D nd inD
  rw [List.length_range] at used
  have sub : (List.range d).Sublist (List.range (L i)) := by
    simp only [List.range_eq_range']
    exact List.range'_sublist_right.mpr length
  have price := sum_le D (fun x => (List.range d).countP (fun k => decide (f k=x)))
      (visitCount (field i)) (by
    intro x
    rw [←(circuit i).occurrences_eq_visitCount x]
    exact sub.countP_le (p:=fun k => decide (f k=x)))
  have cap := bits_and_visits i D even
  have origin := return_balance i D nd (fun t ht => all t (by omega))
  omega

private theorem hit_parity_upper (a : Nat) (pos : 0<a) :
    H4 a≤2*oddTime (tour (H4 a))+2*(a-1) := by
  cases a with
  | zero => omega
  | succ n =>
    by_cases early : n=0
    · subst n
      have h := (hit_spec llrr 1 (attainable 1).1).2 0
      change (0<H4 1 → 1<1) at h
      change H4 1≤_
      omega
    · let i := tour (H4 (n+1))
      let d := H4 (n+1)-T i
      let u := H4 (n+1)-1
      let D := sites llrr u
      obtain ⟨lo,hi⟩ := bracket (H4 (n+1))
      change T i≤H4 (n+1) at lo
      change H4 (n+1)<T i+L i at hi
      have endTime : T i+d=H4 (n+1) := by dsimp [d]; omega
      have rise := rank_rises n (by omega)
      have card : D.length=n := between_hits n u (by dsimp [u]; omega) (by dsimp [u]; omega)
      have bounded := even_partial i d (discovery_tour_even _ (by omega)) (by omega) D (distinct _ _)
        (fun t ht => (mem_sites _ _ _).2 ⟨t,by change t≤H4 (n+1)-1; omega,rfl⟩)
      rw [endTime,card] at bounded
      exact bounded

private theorem hit_parity_lower (a : Nat) :
    2*oddTime (tour (H4 a))≤R a := by
  let i := tour (H4 a)
  have h := return_balance i (sites llrr (T i)) (distinct _ _)
    (fun t ht => (mem_sites _ _ _).2 ⟨t,by omega,rfl⟩)
  change 2*oddTime i≤T i
  omega

private theorem clock_monotone {i j : Nat} (h : i≤j) : T i≤T j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    change T i≤T (i+d)+L (i+d)
    omega

private theorem start_step_lower (a : Nat) (pos : 0<a) :
    R a+zeroGap a≤R (a+1) := by
  let i := tour (H4 a)
  let j := tour (H4 (a+1))
  have first := (bracket (H4 a)).1
  have last := (bracket (H4 (a+1))).2
  have rise := rank_rises a pos
  change T i≤H4 a at first
  change H4 (a+1)<T (j+1) at last
  have order : i≤j := by
    apply Nat.le_of_not_gt
    intro bad
    have backwards := clock_monotone (show j+1≤i by omega)
    omega
  have sorted := clock_monotone order
  change T i+(T j-(T i+L i))≤T j
  omega

private theorem start_interval_lower (a k : Nat) (pos : 0<a) :
    R a+zeroWork a k≤R (a+k) := by
  induction k with
  | zero => simp [zeroWork]
  | succ k ih =>
    have step := start_step_lower (a+k) (by omega)
    rw [zeroWork]
    change _≤R (a+k+1)
    omega

/-- A local comparison valid on *any* positive-rank interval [a,b) with
b=a+k. Its overhead is linear in the ending rank. -/
theorem local_hit_clock (a k : Nat) (pos : 0<a) :
    let b := a+k
    zeroWork a k≤H4 b-H4 a ∧
    H4 b-H4 a≤2*zeroWork a k+2*(b-1) ∧
    2*zeroWork a k≤H8 b-H8 a ∧ H8 b-H8 a≤4*zeroWork a k+4*(b-1) := by
  have low := hit_parity_lower a
  have early := (bracket (H4 a)).1
  change R a≤H4 a at early
  have high := hit_parity_upper (a+k) (by omega)
  have ending := (bracket (H4 (a+k))).1
  change R (a+k)≤H4 (a+k) at ending
  have odd := odd_rank_interval a k pos
  have lower := zero_le_elapsed a k pos
  have returnLower := start_interval_lower a k pos
  have a8 := (physical_offset a pos).2
  have b8 := (physical_offset (a+k) (by omega)).2
  dsimp only
  omega

/-- The resulting bounds hold inside a discovery tour as well as at returns. -/
theorem sharp_zero_clock (n : Nat) :
    Z n+n≤H4 (n+1) ∧ H4 (n+1)≤2*Z n+2*n ∧
    2*Z n+n≤H8 (n+1) ∧ H8 (n+1)≤4*Z n+4*n := by
  have fast := hit_parity_upper (n+1) (by omega)
  have paid := odd_paid n
  have slow := (physical_offset (n+1) (by omega)).2
  have start := (bracket (H4 (n+1))).1
  change R (n+1)≤H4 (n+1) at start
  have lo := start_interval_lower 1 n (by decide)
  rw [Nat.add_comm 1 n] at lo
  change R 1+Z n≤R (n+1) at lo
  have count := discoveries_plus_zero n
  exact ⟨count,by omega,by omega,by omega⟩

theorem sharp_zero_area (t : Nat) :
    (let n := area llrr t; t<2*Z n+2*n) ∧
    (let n := area word t; t<4*Z n+4*n) := by
  have before (w : Word) (ex : ∀ n, ∃ u, n≤area w u) : t<hit w (area w t+1) := by
    apply Nat.lt_of_not_ge
    intro past
    have le := mono w past
    have atHit := (hit_spec w (area w t+1) (ex _)).1
    omega
  exact ⟨Nat.lt_of_lt_of_le (before llrr (fun n => (attainable n).1)) (sharp_zero_clock _).2.1,
    Nat.lt_of_lt_of_le (before word (fun n => (attainable n).2)) (sharp_zero_clock _).2.2.2⟩

theorem sharp_quarter_area (paid : ∀ n, 4*Z n≤n*n) (t : Nat) :
    (let n := area llrr t; 2*t<n*n+4*n) ∧ (let n := area word t; t<n*n+4*n) := by
  obtain ⟨f,s⟩ := sharp_zero_area t
  have fast := paid (area llrr t)
  have slow := paid (area word t)
  dsimp only at *
  omega

#print axioms edge_step
#print axioms return_balance
#print axioms odd_rank_interval
#print axioms sharp_quarter_area
#print axioms even_partial
#print axioms local_hit_clock
#print axioms sharp_zero_clock
#print axioms sharp_zero_area
end TurmiteLean.Highways.EdgeClock
