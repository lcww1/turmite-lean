import TurmiteLean.Parity.SignedCutSurplus

/-! Prefix ranges of signed line traffic, sampled at lap boundaries. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges

/-- Extrema of prefix sums of a word of signed increments, including zero. -/
def bounds : List Int → Int × Int
  | [] => (0,0)
  | d :: ds =>
    let b := bounds ds
    (min 0 (d+b.1), max 0 (d+b.2))

def width (xs : List Int) := ((bounds xs).2 - (bounds xs).1).natAbs
def rises (xs : List Int) := (xs.map Int.toNat).sum
def falls (xs : List Int) := (xs.map (fun d => (-d).toNat)).sum

private theorem bounds_zero (xs : List Int) : (bounds xs).1 ≤ 0 ∧ 0 ≤ (bounds xs).2 := by
  cases xs <;> simp [bounds] <;> omega

private theorem bounds_sum (xs : List Int) :
    (bounds xs).1 ≤ xs.sum ∧ xs.sum ≤ (bounds xs).2 := by
  induction xs with
  | nil => decide
  | cons d ds ih => simp only [bounds,List.sum_cons]; omega

private theorem totals (xs : List Int) : xs.sum = (rises xs : Int) - (falls xs : Int) := by
  induction xs with
  | nil => rfl
  | cons d ds ih => simp only [rises,falls,List.map_cons,List.sum_cons,Int.natCast_add] at *; omega

private theorem word_bounds (xs : List Int) :
    -(falls xs : Int) ≤ (bounds xs).1 ∧ (bounds xs).2 ≤ (rises xs : Int) ∧
      (bounds xs).2 - (bounds xs).1 ≤ (max (rises xs) (falls xs) : Nat) := by
  induction xs with
  | nil => decide
  | cons d ds ih =>
    simp only [bounds,falls,rises,List.map_cons,List.sum_cons,Int.natCast_add] at *
    omega

private theorem bounds_append (xs ys : List Int) :
    bounds (xs++ys) =
      (min (bounds xs).1 (xs.sum+(bounds ys).1), max (bounds xs).2 (xs.sum+(bounds ys).2)) := by
  induction xs with
  | nil =>
    have := bounds_zero ys
    simp [bounds,Int.min_eq_right (by omega : (bounds ys).1 ≤ 0),
      Int.max_eq_right (by omega : 0 ≤ (bounds ys).2)]
  | cons d xs ih => simp only [List.cons_append,List.sum_cons,bounds,ih]; apply Prod.ext <;> dsimp <;> omega

/-- The encoded increments are +1 or −1 for departures on the chosen line and zero elsewhere. -/
def charges (k : LineKey) (t : List Event) := t.map (fun e => net k [e])

private theorem charge_sum (k : LineKey) (t : List Event) : (charges k t).sum = net k t := by
  simp [charges,net]

private theorem physical_bounds (k : LineKey) (t : List Event) : bounds (charges k t) = prefixExtrema k t := by
  induction t with
  | nil => rfl
  | cons e t ih => simp only [charges,List.map_cons,bounds,prefixExtrema] at *; rw [ih]

private theorem physical_width (k : LineKey) (t : List Event) : width (charges k t) = prefixRange k t := by
  simp only [width,prefixRange,physical_bounds]

/-- Each block contributes its signed net once at the boundary. -/
def drifts (k : LineKey) (blocks : List (List Event)) := blocks.map (net k)

/-- Largest minority-direction count in any one block on this line. -/
def maxMinority (k : LineKey) : List (List Event) → Nat
  | [] => 0
  | b :: bs => max (min (rises (charges k b)) (falls (charges k b))) (maxMinority k bs)

private theorem bracket (k : LineKey) (bs : List (List Event)) :
    let b := bounds (drifts k bs)
    let f := bounds (charges k bs.flatten)
    b.1 - (maxMinority k bs : Int) ≤ f.1 ∧ f.2 ≤ b.2 + (maxMinority k bs : Int) := by
  induction bs with
  | nil => exact ⟨Int.le_refl 0,Int.le_refl 0⟩
  | cons t ts ih =>
    have size := word_bounds (charges k t)
    have balance := totals (charges k t)
    rw [charge_sum] at balance
    have zero := bounds_zero (drifts k ts)
    dsimp only at ih ⊢
    have append (a b : List Event) : charges k (a++b) = charges k a ++ charges k b := List.map_append
    simp only [List.flatten_cons,append]
    rw [bounds_append]
    simp only [drifts,List.map_cons,bounds,maxMinority] at ih zero ⊢
    rw [charge_sum]
    omega

/-- Every sampled value is also a physical prefix value. -/
theorem boundary_le_range (k : LineKey) (bs : List (List Event)) :
    width (drifts k bs) ≤ prefixRange k bs.flatten := by
  have contain (xs : List (List Event)) :
      (bounds (charges k xs.flatten)).1 ≤ (bounds (drifts k xs)).1 ∧
        (bounds (drifts k xs)).2 ≤ (bounds (charges k xs.flatten)).2 := by
    induction xs with
    | nil => exact ⟨Int.le_refl 0,Int.le_refl 0⟩
    | cons b bs ih =>
      have append (a t : List Event) : charges k (a++t) = charges k a ++ charges k t := List.map_append
      have := bounds_zero (charges k b)
      simp only [List.flatten_cons,append,bounds_append,charge_sum,drifts,List.map_cons,bounds] at ih ⊢
      omega
  have := contain bs
  have := bounds_zero (drifts k bs)
  have := bounds_zero (charges k bs.flatten)
  rw [← physical_width]
  dsimp only [width]
  omega

/-- On each line, sampling the segment boundaries loses at most twice
the largest minority-direction count in one segment. -/
theorem range_le_boundary (k : LineKey) (bs : List (List Event)) :
    prefixRange k bs.flatten ≤ width (drifts k bs) + 2*maxMinority k bs := by
  have h := bracket k bs
  have := bounds_zero (charges k bs.flatten)
  have := bounds_zero (drifts k bs)
  rw [← physical_width]
  dsimp only [width] at *
  omega

/-- Reordering whole laps cannot make their boundary range exceed the
larger of their total positive drift and total negative drift on each line. -/
def driftBudget (k : LineKey) (bs : List (List Event)) :=
  max (rises (drifts k bs)) (falls (drifts k bs))

theorem boundary_le_driftBudget (k : LineKey) (bs : List (List Event)) :
    width (drifts k bs) ≤ driftBudget k bs := by
  have := (word_bounds (drifts k bs)).2.2
  have := bounds_zero (drifts k bs)
  unfold width driftBudget
  omega

def totalRange (ks : List LineKey) (t : List Event) := (ks.map (fun k => prefixRange k t)).sum

theorem total_range_le (ks : List LineKey) (bs : List (List Event)) :
    totalRange ks bs.flatten ≤ (ks.map (fun k => driftBudget k bs)).sum +
      2*(ks.map (fun k => maxMinority k bs)).sum := by
  induction ks with
  | nil => simp [totalRange]
  | cons k ks ih =>
    have := range_le_boundary k bs
    have := boundary_le_driftBudget k bs
    simp only [totalRange,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Sufficient condition without a physical prefix range in its hypotheses.
Neither the order of the segments nor the order within them enters the counts. -/
theorem area_budget_of_lap_counts (ks : List LineKey) (bs : List (List Event)) (s m : Nat)
    (counts : s + (ks.map (fun k => driftBudget k bs)).sum / 2 +
      (ks.map (fun k => maxMinority k bs)).sum ≤ 2*m) :
    s + totalRange ks bs.flatten / 2 ≤ 2*m := by
  have := total_range_le ks bs
  omega

/-- A physical piece of one canonical lap, possibly only its opening or closing part. -/
def LapPiece (σ : SymbolField) (hb : BlockAligned σ) (b : List Event) : Prop :=
  ∃ i off n, off+n ≤ (stageLap σ hb.finiteRotorSupport i).length ∧
    b = trace σ (returnTime σ hb.finiteRotorSupport i + off) n

private theorem trace_length (σ : SymbolField) (a n : Nat) : (trace σ a n).length = n := by
  induction n generalizing a with
  | zero => simp [trace]
  | succ n ih => simp [trace,ih]

/-- The physical fact used in the range bound: a directed departure occurs at
most once in each lap piece, even when the ant visits its cell twice. -/
theorem lap_piece_nodup (σ : SymbolField) (hb : BlockAligned σ) (b : List Event)
    (piece : LapPiece σ hb b) : b.Nodup := by
  obtain ⟨i,off,n,within,rfl⟩ := piece
  let T := returnTime σ hb.finiteRotorSupport i
  apply List.pairwise_iff_getElem.mpr
  intro j k hj hk lt same
  have h₁ := VisitOrder.trace_at σ (T+off) n j _ (List.getElem?_eq_getElem hj)
  have h₂ := VisitOrder.trace_at σ (T+off) n k _ (List.getElem?_eq_getElem hk)
  have both := h₁.trans (same.trans h₂.symm)
  rw [trace_length] at hj hk
  simp only [Nat.add_assoc] at both
  obtain ⟨pos,dir⟩ := Prod.mk.inj both
  have opp := VisitOrder.opposite_exits_in_lap σ hb i (off+j) (off+k) (by omega) (by omega) (by omega) pos
  rw [dir] at opp
  have ne (d : Side) : d ≠ d.opposite := by cases d <;> decide
  exact ne _ opp

/-- Checkerboard parity assigns each site to just one departure line. -/
def siteLine (c : Cell) : LineKey :=
  if oddColour c then (.vertical,c.2) else (.horizontal,c.1)

private theorem physical_key (σ : SymbolField) (a n : Nat) (e : Event) (mem : e ∈ trace σ a n) :
    siteLine e.1 = axisKey e := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have h := VisitOrder.trace_at σ a n i _ ((List.getElem?_eq_getElem hi).trans (congrArg some eq))
  rw [← h]
  let w := W σ (a+i)
  have arrival := arrival_W σ (a+i)
  change entryB (oddColour w.cell) w.heading.opposite = true at arrival
  change siteLine w.cell = axisKey (w.cell,turn (rotorOf (w.symbols w.cell)) w.heading)
  cases hc : oddColour w.cell <;> cases hh : w.heading <;> cases hr : rotorOf (w.symbols w.cell) <;>
    simp [hc,hh,entryB,Side.opposite] at arrival <;> simp [siteLine,hc,turn,turnLeft,turnRight,axisKey]

private def bearing (k : LineKey) (pos : Bool) : Side :=
  match k.1, pos with
  | .horizontal,true => .east | .horizontal,false => .west
  | .vertical,true => .north | .vertical,false => .south

private def selected (k : LineKey) (pos : Bool) (e : Event) : Bool :=
  axisKey e == k && e.2 == bearing k pos

private theorem direction_count (k : LineKey) (pos : Bool) (b : List Event) :
    (if pos then rises (charges k b) else falls (charges k b)) = b.countP (selected k pos) := by
  induction b with
  | nil => cases pos <;> rfl
  | cons e b ih =>
    obtain ⟨c,d⟩ := e
    obtain ⟨axis,z⟩ := k
    cases pos <;> cases axis <;> cases d <;>
      simp [charges,rises,falls,net,selected,axisKey,bearing,directionSign,List.countP_cons] at ih ⊢ <;>
      (repeat' split) <;> simp_all <;> omega

private def capacity (S : List Cell) (k : LineKey) := (S.filter (fun c => siteLine c == k)).length

private theorem lap_count_le (σ : SymbolField) (hb : BlockAligned σ) (b : List Event)
    (piece : LapPiece σ hb b) (S : List Cell) (inside : ∀ e ∈ b, e.1 ∈ S) (k : LineKey) (pos : Bool) :
    b.countP (selected k pos) ≤ capacity S k := by
  have nd := lap_piece_nodup σ hb b piece
  let marked := S.filter (fun c => siteLine c == k)
  have sub : b.filter (selected k pos) ⊆ marked.map (fun c => (c,bearing k pos)) := by
    rintro ⟨c,d⟩ h
    obtain ⟨mem,sel⟩ := List.mem_filter.mp h
    obtain ⟨key,side⟩ := (show axisKey (c,d) = k ∧ d = bearing k pos by simpa [selected] using sel)
    have ⟨_,_,_,_,eq⟩ := piece
    have hk := physical_key σ _ _ (c,d) (eq ▸ mem)
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨inside _ mem,by simp [hk,key]⟩,by simp [side]⟩
  simpa [List.countP_eq_length_filter,capacity,marked] using List.Nodup.length_le_of_subset (nd.filter _) sub

private theorem distinct_counts_total {α : Type} (key : α → LineKey) (S : List α) (ks : List LineKey) (nd : ks.Nodup) :
    (ks.map (fun k => ((S.map key).count k))).sum ≤ S.length := by
  let tally := fun (xs : List α) (k : LineKey) => (xs.map key).count k
  have add (c : α) (cs : List α) (K : List LineKey) :
      (K.map (tally (c::cs))).sum = (K.map (tally cs)).sum + K.count (key c) := by
    induction K with
    | nil => simp
    | cons k ks ih =>
      by_cases eq : key c = k <;>
        simp [tally,eq,Ne.symm,List.count_cons] at ih ⊢ <;> omega
  induction S with
  | nil =>
    change (ks.map (fun _ => 0)).sum ≤ 0
    simp [List.map_const',List.sum_replicate_nat]
  | cons c cs ih =>
    change (ks.map (tally (c::cs))).sum ≤ _
    change (ks.map (tally cs)).sum ≤ _ at ih
    rw [add,nd.count]
    simp only [List.length_cons]
    split <;> omega

private theorem capacity_total (S : List Cell) (ks : List LineKey) (nd : ks.Nodup) :
    (ks.map (capacity S)).sum ≤ S.length := by
  have eq (k : LineKey) : capacity S k = (S.map siteLine).count k := by
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    rfl
  rw [show capacity S = _ from funext eq]
  exact distinct_counts_total siteLine S ks nd

/-- Short gaps meet the range criterion itself, without enumerating their prefixes. -/
theorem total_range_le_length (ks : List LineKey) (nd : ks.Nodup) (t : List Event) :
    totalRange ks t ≤ t.length := by
  have one (k : LineKey) : prefixRange k t ≤ (t.map axisKey).count k := by
    have bound := (word_bounds (charges k t)).2.2
    have zero := bounds_zero (charges k t)
    have count (pos : Bool) : t.countP (selected k pos) ≤ (t.map axisKey).count k := by
      rw [List.count_eq_countP,List.countP_map]
      apply List.countP_mono_left
      intro e _ h
      exact (Bool.and_eq_true_iff.mp h).1
    have p := count true
    have n := count false
    rw [← direction_count] at p n
    change rises (charges k t) ≤ _ at p
    change falls (charges k t) ≤ _ at n
    rw [← physical_width]; dsimp only [width]; omega
  have sum (K : List LineKey) : totalRange K t ≤ (K.map (fun k => (t.map axisKey).count k)).sum := by
    induction K with
    | nil => exact Nat.le_refl 0
    | cons k ks ih => exact Nat.add_le_add (one k) ih
  exact Nat.le_trans (sum ks) (distinct_counts_total axisKey t ks nd)

theorem area_budget_short (ks : List LineKey) (nd : ks.Nodup) (t : List Event) (s m : Nat)
    (sites : s ≤ m) (short : t.length ≤ 2*m+1) : s + totalRange ks t / 2 ≤ 2*m := by
  have := total_range_le_length ks nd t
  omega

/-- Lap geometry bounds the minority correction over every line by the number
of touched sites, independently of how many lap pieces occur. -/
theorem minority_total_le_sites (σ : SymbolField) (hb : BlockAligned σ) (ks : List LineKey)
    (nd : ks.Nodup) (S : List Cell) (bs : List (List Event))
    (pieces : ∀ b ∈ bs, LapPiece σ hb b) (inside : ∀ e ∈ bs.flatten, e.1 ∈ S) :
    (ks.map (fun k => maxMinority k bs)).sum ≤ S.length := by
  have one (k : LineKey) : maxMinority k bs ≤ capacity S k := by
    induction bs with
    | nil => simp [maxMinority]
    | cons b bs ih =>
      have hp := lap_count_le σ hb b (pieces b (by simp)) S
        (fun e he => inside e (by simp [he])) k true
      rw [← direction_count] at hp
      have tail := ih (fun t h => pieces t (by simp [h])) (fun e h => inside e (by simp [h]))
      simp only [maxMinority]; simp only [ite_true] at hp; omega
  have sum (K : List LineKey) : (K.map (fun k => maxMinority k bs)).sum ≤ (K.map (capacity S)).sum := by
    induction K with
    | nil => exact Nat.le_refl 0
    | cons k ks ih => exact Nat.add_le_add (one k) ih
  exact Nat.le_trans (sum ks) (capacity_total S ks nd)

private theorem width_append_le (a b : List Int) : width (a++b) ≤ width a + width b := by
  have := bounds_zero a
  have := bounds_zero b
  have := bounds_sum a
  simp only [width,bounds_append]
  omega

private theorem flatten_range_le_sum (k : LineKey) (bs : List (List Event)) :
    prefixRange k bs.flatten ≤ (bs.map (prefixRange k)).sum := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    have add := width_append_le (charges k b) (charges k bs.flatten)
    have eq : charges k (b++bs.flatten) = charges k b ++ charges k bs.flatten := List.map_append
    rw [← eq,physical_width,physical_width,physical_width] at add
    simp only [List.flatten_cons,List.map_cons,List.sum_cons]; omega

/-- A gap touching at most two canonical laps automatically meets the requested
range budget at any footprint area. S is a cover of its departure sites. -/
theorem area_budget_two_laps (σ : SymbolField) (hb : BlockAligned σ) (ks : List LineKey)
    (nd : ks.Nodup) (S : List Cell) (bs : List (List Event)) (m : Nat)
    (pieces : ∀ b ∈ bs, LapPiece σ hb b) (inside : ∀ e ∈ bs.flatten, e.1 ∈ S)
    (two : bs.length ≤ 2) (area : S.length ≤ m) :
    S.length + totalRange ks bs.flatten / 2 ≤ 2*m := by
  have one (k : LineKey) (b : List Event) (mem : b ∈ bs) : prefixRange k b ≤ capacity S k := by
    have cap (pos : Bool) := lap_count_le σ hb b (pieces b mem) S
      (fun e he => inside e (List.mem_flatten.mpr ⟨b,mem,he⟩)) k pos
    have p := cap true
    have n := cap false
    rw [← direction_count] at p n
    have := (word_bounds (charges k b)).2.2
    have := bounds_zero (charges k b)
    rw [← physical_width]; dsimp only [width]; change rises (charges k b) ≤ capacity S k at p
    change falls (charges k b) ≤ capacity S k at n
    omega
  have line (k : LineKey) : prefixRange k bs.flatten ≤ 2*capacity S k := by
    have bound := flatten_range_le_sum k bs
    have sum (xs : List (List Event)) (sub : xs ⊆ bs) : (xs.map (prefixRange k)).sum ≤ xs.length*capacity S k := by
      induction xs with
      | nil => simp
      | cons b xs ih =>
        have h := one k b (sub (by simp))
        have t := ih (fun e he => sub (by simp [he]))
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega
    exact Nat.le_trans bound (Nat.le_trans (sum bs (fun _ h => h)) (Nat.mul_le_mul_right _ two))
  have sum (K : List LineKey) : totalRange K bs.flatten ≤ 2*(K.map (capacity S)).sum := by
    induction K with
    | nil => simp [totalRange]
    | cons k ks ih => have := line k; simp only [totalRange,List.map_cons,List.sum_cons] at ih ⊢; omega
  have := sum ks
  have := capacity_total S ks nd
  omega

def oppositeEvent (e : Event) : Event := (e.1,e.2.opposite)

/-- Omit a departure if its opposite occurred at the same site in this piece.
On a physical lap piece precisely the singly visited sites survive. -/
def singleExits (b : List Event) := b.filter (fun e => !b.contains (oppositeEvent e))

private theorem opposite_twice (e : Event) : oppositeEvent (oppositeEvent e) = e := by
  obtain ⟨p,d⟩ := e
  cases d <;> rfl

private theorem opposite_net (k : LineKey) (t : List Event) :
    net k (t.map oppositeEvent) = -net k t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have step : net k [oppositeEvent e] = -net k [e] := by
      obtain ⟨p,d⟩ := e
      cases d <;> by_cases v : (Axis.vertical,p.2) = k <;> by_cases h : (Axis.horizontal,p.1) = k <;>
        simp [oppositeEvent,Side.opposite,net,directionSign,axisKey,v,h]
    have cons (a : Event) (b : List Event) : net k (a::b) = net k [a] + net k b := by simp [net]
    rw [List.map_cons,cons (oppositeEvent e) (t.map oppositeEvent),cons e t]
    rw [step,ih]; omega

/-- A lap's signed drift can be read entirely from sites which contributed
one exit. All double passes are neutral for the drift at the boundary. -/
theorem lap_drift_single (σ : SymbolField) (hb : BlockAligned σ) (k : LineKey) (b : List Event)
    (piece : LapPiece σ hb b) : net k b = net k (singleExits b) := by
  let paired := fun e => b.contains (oppositeEvent e)
  let ps := b.filter paired
  have nd : ps.Nodup := (lap_piece_nodup σ hb b piece).filter _
  have invol (e : Event) : e ∈ ps ↔ oppositeEvent e ∈ ps := by
    simp [ps,paired,opposite_twice,and_comm]
  have nd' : (ps.map oppositeEvent).Nodup := List.pairwise_map.mpr (nd.imp (fun {a b} h eq =>
    h (by simpa only [opposite_twice] using congrArg oppositeEvent eq)))
  have perm : (ps.map oppositeEvent).Perm ps := by
    apply (List.perm_ext_iff_of_nodup nd' nd).mpr
    intro e
    constructor
    · rintro h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact (invol p).mp hp
    · intro h
      exact List.mem_map.mpr ⟨oppositeEvent e,(invol e).mp h,opposite_twice e⟩
  have preserve {u v : List Event} (h : u.Perm v) : net k u = net k v := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [net] at ih ⊢; omega
    | swap _ _ _ => simp [net]; omega
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have equal := preserve perm
  rw [opposite_net] at equal
  have splitNet (t : List Event) :
      net k t = net k (t.filter paired) + net k (t.filter (fun e => !paired e)) := by
    induction t with
    | nil => rfl
    | cons e t ih => cases h : paired e <;> simp [h,net] at ih ⊢ <;> omega
  have split := splitNet b
  change net k b = net k ps + net k (singleExits b) at split
  omega

def boundaryRange (ks : List LineKey) (bs : List (List Event)) :=
  (ks.map (fun k => width (drifts k bs))).sum

/-- For arbitrarily many physical lap pieces the price of sampling at returns
is at most twice the size of a site cover, shared across all lines. -/
theorem range_le_returns_add_sites (σ : SymbolField) (hb : BlockAligned σ) (ks : List LineKey)
    (nd : ks.Nodup) (S : List Cell) (bs : List (List Event))
    (pieces : ∀ b ∈ bs, LapPiece σ hb b) (inside : ∀ e ∈ bs.flatten, e.1 ∈ S) :
    totalRange ks bs.flatten ≤ boundaryRange ks bs + 2*S.length := by
  have sum (K : List LineKey) : totalRange K bs.flatten ≤ boundaryRange K bs +
      2*(K.map (fun k => maxMinority k bs)).sum := by
    induction K with
    | nil => simp [totalRange,boundaryRange]
    | cons k ks ih =>
      have := range_le_boundary k bs
      simp only [totalRange,boundaryRange,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have := minority_total_le_sites σ hb ks nd S bs pieces inside
  have := sum ks
  omega

/-- Sites in the opening footprint that are untouched during the gap supply
a sufficient budget for the remaining drift at segment endpoints. -/
theorem area_budget_of_return_drift (σ : SymbolField) (hb : BlockAligned σ) (ks : List LineKey)
    (nd : ks.Nodup) (S : List Cell) (bs : List (List Event)) (m : Nat)
    (pieces : ∀ b ∈ bs, LapPiece σ hb b) (inside : ∀ e ∈ bs.flatten, e.1 ∈ S)
    (sites : S.length ≤ m) (drift : boundaryRange ks bs ≤ 4*(m-S.length)+1) :
    S.length + totalRange ks bs.flatten / 2 ≤ 2*m := by
  have := range_le_returns_add_sites σ hb ks nd S bs pieces inside
  omega


private theorem clock_in_lap (σ : SymbolField) (hb : BlockAligned σ) (a : Nat) :
    ∃ i, returnTime σ hb.finiteRotorSupport i ≤ a ∧ a < returnTime σ hb.finiteRotorSupport (i+1) := by
  obtain ⟨i,hi,least⟩ := exists_least_nat (fun i => a < returnTime σ hb.finiteRotorSupport i)
    ⟨a+1,by have := returnTime_ge σ hb.finiteRotorSupport (a+1); omega⟩
  cases i with
  | zero => rw [returnTime_zero] at hi; omega
  | succ i => exact ⟨i,Nat.le_of_not_lt (least i (Nat.lt_succ_self _)),hi⟩

private noncomputable def nextCut (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) :=
  min n (returnTime σ hb.finiteRotorSupport ((clock_in_lap σ hb a).choose+1)-a)

private theorem cut_decreases (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) (pos : n ≠ 0) :
    n - nextCut σ hb a n < n := by
  have := (clock_in_lap σ hb a).choose_spec.2
  unfold nextCut
  omega

/-- Canonical partition of any physical interval. Cut at its next return or its
right endpoint, whichever comes first. The closing departure is excluded. -/
noncomputable def lapPartition (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) : List (List Event) :=
  if _h : n = 0 then [] else
    let q := nextCut σ hb a n
    trace σ a q :: lapPartition σ hb (a+q) (n-q)
termination_by n
decreasing_by exact cut_decreases σ hb a n _h

theorem partition_spec (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) :
    (lapPartition σ hb a n).flatten = trace σ a n ∧ ∀ b ∈ lapPartition σ hb a n, LapPiece σ hb b := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    rw [lapPartition]
    by_cases zero : n = 0
    · subst n; simp [trace]
    · simp only [zero,dite_false,List.flatten_cons,List.mem_cons]
      let i := (clock_in_lap σ hb a).choose
      let q := nextCut σ hb a n
      obtain ⟨lo,hi⟩ := (clock_in_lap σ hb a).choose_spec
      have qle : q ≤ n := Nat.min_le_left _ _
      have tail := ih (n-q) (cut_decreases σ hb a n zero) (a+q)
      refine ⟨?_,?_⟩
      · rw [tail.1,← trace_append,show q+(n-q) = n by omega]
      · intro b h
        rcases h with rfl | member
        · refine ⟨i,a-returnTime σ hb.finiteRotorSupport i,q,?_,?_⟩
          · have le := Nat.min_le_right n (returnTime σ hb.finiteRotorSupport (i+1)-a)
            change q ≤ _ at le
            rw [returnTime_succ] at le
            change a < returnTime σ hb.finiteRotorSupport (i+1) at hi
            rw [returnTime_succ] at hi

            change returnTime σ hb.finiteRotorSupport i ≤ a at lo
            omega
          · congr 1
            change returnTime σ hb.finiteRotorSupport i ≤ a at lo
            omega
        · exact tail.2 b member

/-- On the genuine walk, only the drift sampled at returns remains to be
bounded after allocating two exit units to each distinct touched site. -/
theorem physical_range_budget_of_return_drift (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (L : List Cell) (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) :
    let t := trace σ a n
    let s := (t.map Prod.fst).eraseDups.length
    let ks := footprintLines L
    boundaryRange ks (lapPartition σ hb a n) ≤ 4*(L.length-s)+1 →
      s + totalRange ks t / 2 ≤ 2*L.length := by
  dsimp only

  intro budget
  let S := ((trace σ a n).map Prod.fst).eraseDups
  obtain ⟨flat,pieces⟩ := partition_spec σ hb a n
  have touched (e : Event) (he : e ∈ (lapPartition σ hb a n).flatten) : e.1 ∈ S := by
    rw [flat] at he
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
  have sub : S ⊆ L := by
    intro c h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp h)
    exact trace_stays σ a n L inside e he
  have h := area_budget_of_return_drift σ hb (footprintLines L) (distinct_keys _) S _
    L.length pieces touched ((distinct_keys _).length_le_of_subset sub) budget
  simpa only [flat] using h


end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges
