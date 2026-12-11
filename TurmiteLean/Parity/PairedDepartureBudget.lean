import TurmiteLean.Parity.NonRepetition

/-! A chronological estimate for LLRR confinement. Within each site's
ordered reads, pair slots 0 and 2, and slots 1 and 3, in blocks of four.
Opposite exits cancel the linear part of a convex spatial potential.
Only pairs with different arrival headings and at most two unpaired reads
per site can pay for a closed excursion. -/

namespace TurmiteLean.Parity.PairedDepartureBudget

abbrev Event := Cell × Side

/-- Physical departures in chronological order, closing arrival excluded. -/
def trace (σ : SymbolField) (a : Nat) : Nat → List Event
  | 0 => []
  | n+1 => ((W σ a).cell, exitSide (W σ a)) :: trace σ (a+1) n
termination_by n => n

def exits (c : Cell) (t : List Event) : List Side :=
  t.filterMap (fun (p,d) => if p = c then some d else none)

/-- A defect consumes two reads whose exits fail to cancel. -/
def defect (d e : Side) : Nat := if e = d.opposite then 0 else 1

def defects : List Side → Nat
  | a :: b :: c :: d :: rest => defect a c + defect b d + defects rest
  | [a, _, c] => defect a c
  | _ => 0

/-- The third read is paired even if the fourth read lies beyond the interval. -/
def unpaired : List Side → Nat
  | _ :: _ :: _ :: _ :: rest => unpaired rest
  | [_, _, _] => 1
  | xs => xs.length

private theorem unpaired_le (xs : List Side) : unpaired xs ≤ 2 := by
  match xs with
  | a :: b :: c :: d :: rest => exact unpaired_le rest
  | [_, _, _] | [_, _] | [_] | [] => simp [unpaired]

/-- Two local reads separated by one intervening read have opposite rotor
turns. On the fixed arrival axis, their exits coincide precisely when their
arrival headings differ. -/
theorem paired_exits (s : Symbol) (h h' : Side) (sameAxis : h' = h ∨ h' = h.opposite) :
    (turn (rotorOf (s+2)) h' = (turn (rotorOf s) h).opposite) ↔ h' = h := by
  cases h <;> cases h' <;> revert s sameAxis <;> decide

/-- The local pair test on two actual departures, including the first read
but excluding the second from the intervening count. -/
theorem physical_pair (σ : SymbolField) (a n : Nat) (c : Cell)
    (start : (W σ a).cell = c) (finish : (W σ (a+n)).cell = c)
    (two : departureCount σ a n c = 2) :
    defect (exitSide (W σ a)) (exitSide (W σ (a+n))) =
      (if (W σ (a+n)).heading = (W σ a).heading then 0 else 1) := by
  have phase := W_symbols_interval σ a n c
  change (W σ (a+n)).symbols c = (W σ a).symbols c + increment (departureCount σ a n c) at phase
  rw [two] at phase
  have axis_lemma (p : Bool) (h g : Side) (u : entryB p h.opposite = true)
      (v : entryB p g.opposite = true) : g = h ∨ g = h.opposite := by
    cases p <;> cases h <;> cases g <;> revert u v <;> decide
  have h := arrival_W σ a
  have g := arrival_W σ (a+n)
  change entryB (oddColour (W σ a).cell) _ = true at h
  change entryB (oddColour (W σ (a+n)).cell) _ = true at g
  rw [start] at h
  rw [finish] at g
  have pair := paired_exits ((W σ a).symbols c) _ _ (axis_lemma _ _ _ h g)
  simp only [defect,exitSide,start,finish,phase,show increment 2 = 2 by rfl,pair]

def columns (L : List Cell) := (L.map Prod.fst).eraseDups
def rows (L : List Cell) := (L.map Prod.snd).eraseDups
def span (L : List Cell) := max (columns L).length (rows L).length

private def dist (x z : Int) : Int := if x < z then z-x else x-z

private def line (marks : List Int) (x : Int) : Int := (marks.map (dist x)).sum
/-- Sum of distances to the occupied coordinate lines on both axes. -/
def potential (L : List Cell) (c : Cell) : Int :=
  line (columns L) c.1 + line (rows L) c.2

private def cost (L : List Cell) (c : Cell) (d : Side) : Int :=
  1 + potential L c - potential L (neighbour c d)

private def signAt (x z : Int) : Int := if z < x then 1 else if x < z then -1 else 0
private def slope (K : List Int) (x : Int) : Int := (K.map (signAt x)).sum

private theorem line_slope (K : List Int) (x : Int) :
    let bonus : Int := if x ∈ K then 1 else 0
    line K x + bonus + slope K x ≤ line K (x+1) ∧
    line K x + bonus - slope K x ≤ line K (x-1) ∧
    (slope K x).natAbs ≤ K.length := by
  induction K with
  | nil => simp [line,slope]
  | cons z zs ih =>
    dsimp only at ih ⊢
    simp only [line,slope,List.map_cons,List.sum_cons,List.length_cons,List.mem_cons] at *
    rcases Int.lt_trichotomy x z with lt | eq | gt
    · have delta : dist (x+1) z = dist x z - 1 ∧ dist (x-1) z = dist x z + 1 := by
        unfold dist; repeat' split <;> omega
      by_cases mem : x ∈ zs <;> simp [signAt, show ¬ z < x by omega, lt, show x ≠ z by omega,mem,delta] at * <;> omega
    · subst z
      simp [signAt,dist] at *; split at ih <;> omega
    · have delta : dist (x+1) z = dist x z + 1 ∧ dist (x-1) z = dist x z - 1 := by
        unfold dist; repeat' split <;> omega
      by_cases mem : x ∈ zs <;> simp [signAt,gt,show x ≠ z by omega,mem,delta] at * <;> omega

private theorem costs (L : List Cell) (c : Cell) (hc : c ∈ L) (d : Side) :
    cost L c d ≤ (span L : Int) ∧ cost L c d + cost L c d.opposite ≤ 0 := by
  have hx : c.1 ∈ columns L := List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)
  have hy : c.2 ∈ rows L := List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)
  have X := line_slope (columns L) c.1
  have Y := line_slope (rows L) c.2
  simp only [hx,hy,ite_true] at X Y
  have bx := Nat.le_max_left (columns L).length (rows L).length
  have by' := Nat.le_max_right (columns L).length (rows L).length
  cases d <;> simp only [cost,potential,Side.opposite,neighbour,span] <;> omega

private theorem pair_cost (L : List Cell) (c : Cell) (hc : c ∈ L) (a b : Side) :
    cost L c a + cost L c b ≤ (span L : Int) * (2 * (defect a b : Int)) := by
  by_cases h : b = a.opposite
  · simpa [defect,h] using (costs L c hc a).2
  · have := (costs L c hc a).1
    have := (costs L c hc b).1
    simp [defect,h]; omega

private theorem site_cost (L : List Cell) (c : Cell) (hc : c ∈ L) (xs : List Side) :
    (xs.map (cost L c)).sum ≤ (span L : Int) * ((unpaired xs : Int) + 2*(defects xs : Int)) := by
  match xs with
  | a :: b :: c' :: d :: rest =>
    have ih := site_cost L c hc rest
    have ac := pair_cost L c hc a c'
    have bd := pair_cost L c hc b d
    simp only [List.map_cons, List.sum_cons, unpaired, defects, Int.natCast_add,
      Int.mul_add] at *; omega
  | [a,b,c'] =>
    have ac := pair_cost L c hc a c'
    have hb := (costs L c hc b).1
    simp [defects,unpaired,Int.mul_add] at *; omega
  | [a,b] =>
    have := (costs L c hc a).1
    have := (costs L c hc b).1
    simp [defects,unpaired]; omega
  | [a] => simpa [defects,unpaired] using (costs L c hc a).1
  | [] => simp [defects,unpaired]

private def totalCost (L : List Cell) (t : List Event) : Int :=
  (t.map (fun (c,d) => cost L c d)).sum

private theorem telescope (σ : SymbolField) (a n : Nat) (L : List Cell) :
    totalCost L (trace σ a n) = (n : Int) + potential L (W σ a).cell -
      potential L (W σ (a+n)).cell := by
  induction n generalizing a with
  | zero => simp [trace,totalCost]
  | succ n ih =>
    have h := ih (a+1)
    simp only [trace,totalCost,List.map_cons,List.sum_cons] at h ⊢
    have move : (W σ (a+1)).cell = neighbour (W σ a).cell (exitSide (W σ a)) := rfl
    rw [h, show a+1+n = a+(n+1) by omega, move]
    unfold cost
    omega

private theorem split_charge {α : Type} [DecidableEq α] (K : List α) (f : α → Int) (c : α) (z : Int)
    (nd : K.Nodup) :
    (K.map (fun p => if c = p then z + f p else f p)).sum =
      (if c ∈ K then z else 0) + (K.map f).sum := by
  induction K with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨absent, nd'⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons, List.mem_cons, ih nd']
    by_cases eq : c = d
    · subst d; simp [absent]; omega
    · by_cases mem : c ∈ ds <;> simp [eq,mem] <;> omega

theorem sum_by_site (f : Cell → Side → Int) (L : List Cell) (t : List Event) (nd : L.Nodup)
    (stays : ∀ e ∈ t, e.1 ∈ L) :
    (t.map (fun e => f e.1 e.2)).sum = (L.map (fun c => ((exits c t).map (f c)).sum)).sum := by
  induction t with
  | nil => simp [exits,List.map_const', List.sum_replicate_int]
  | cons e t ih =>
    obtain ⟨p,d⟩ := e
    have hp := stays (p,d) (by simp)
    have tail := ih (fun e he => stays e (by simp [he]))
    have point (c : Cell) : ((exits c ((p,d)::t)).map (f c)).sum =
        if p = c then f p d + ((exits c t).map (f c)).sum else
          ((exits c t).map (f c)).sum := by
      by_cases eq : p = c <;> simp [exits,eq]
    simp only [point,split_charge _ _ p _ nd, show p ∈ L from hp, ite_true]
    simpa using congrArg (f p d + ·) tail

/-- Number of uncancelled reads, counted before any cancellation between
different pairs. Each defect contributes two and each unmatched read one. -/
def chargedReads (L : List Cell) (t : List Event) : Nat :=
  (L.map (fun c => unpaired (exits c t) + 2 * defects (exits c t))).sum

def pairDefects (L : List Cell) (t : List Event) : Nat :=
  (L.map (fun c => defects (exits c t))).sum

private theorem sum_cost_le (L K : List Cell) (t : List Event) (sub : ∀ c ∈ K, c ∈ L) :
    (K.map (fun c => ((exits c t).map (cost L c)).sum)).sum ≤
      (span L : Int) * (chargedReads K t : Int) := by
  induction K with
  | nil => simp [chargedReads]
  | cons c cs ih =>
    have hc := site_cost L c (sub c (by simp)) (exits c t)
    have rest := ih (fun p hp => sub p (by simp [hp]))
    simp only [chargedReads, List.map_cons, List.sum_cons, Int.natCast_add,
      Int.natCast_mul, Int.cast_ofNat_Int, Int.mul_add] at *
    omega

theorem trace_stays (σ : SymbolField) (a n : Nat) (L : List Cell)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) : ∀ e ∈ trace σ a n, e.1 ∈ L := by
  induction n generalizing a with
  | zero => simp [trace]
  | succ n ih =>
    intro e he
    rw [trace] at he
    rcases List.mem_cons.mp he with rfl | tail
    · simpa using inside 0 (by omega)
    · apply ih (a+1) _ e tail
      intro j hj
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using inside (j+1) (by omega)

/-- The inequality applies at arbitrary clocks. Only the endpoint potential
difference has to be added to the charge for a walk with different endpoints. -/
theorem interval_budget (σ : SymbolField) (a n : Nat) (L : List Cell) (nd : L.Nodup)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) :
    (n : Int) ≤ potential L (W σ (a+n)).cell - potential L (W σ a).cell +
      (span L : Int) * (chargedReads L (trace σ a n) : Int) := by
  have h := telescope σ a n L
  rw [show totalCost L _ = _ from sum_by_site (cost L) L _ nd (trace_stays σ a n L inside)] at h
  have := sum_cost_le L L (trace σ a n) (fun _ h => h)
  omega

/-- Closed position suffices. In particular the duration of a run of complete
blank laps is bounded by the number of occupied coordinate lines on the
larger axis times the charged read count. -/
theorem closed_budget (σ : SymbolField) (a n : Nat) (L : List Cell) (nd : L.Nodup)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (closed : (W σ (a+n)).cell = (W σ a).cell) :
    n ≤ span L * chargedReads L (trace σ a n) := by
  have := interval_budget σ a n L nd inside
  rw [closed] at this
  omega

private theorem charges_le (L : List Cell) (t : List Event) :
    chargedReads L t ≤ 2 * (L.length + pairDefects L t) := by
  induction L with
  | nil => simp [chargedReads,pairDefects]
  | cons c cs ih =>
    have := unpaired_le (exits c t)
    simp only [chargedReads,pairDefects,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

private theorem distinct_length (xs : List Int) : xs.eraseDups.length ≤ xs.length := by
  have aux (ys acc : List Int) :
      (List.eraseDupsBy.loop (· == ·) ys acc).length ≤ ys.length + acc.length := by
    induction ys generalizing acc with
    | nil => simp [List.eraseDupsBy.loop]
    | cons z zs ih =>
      simp only [List.eraseDupsBy.loop, List.length_cons]
      split
      · have := ih acc; omega
      · have h := ih (z::acc); simp only [List.length_cons] at h; omega
  simpa [List.eraseDups, List.eraseDupsBy] using aux xs []

theorem span_le_area (L : List Cell) : span L ≤ L.length := by
  have hx := distinct_length (L.map Prod.fst)
  have hy := distinct_length (L.map Prod.snd)
  simp only [List.length_map] at hx hy
  exact Nat.max_le.mpr ⟨hx,hy⟩

/-- An area-only estimate with one chronological error term. A bound of
K times area on the defects gives a quadratic duration bound. -/
theorem area_and_defects (σ : SymbolField) (a n : Nat) (L : List Cell) (nd : L.Nodup)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (closed : (W σ (a+n)).cell = (W σ a).cell) :
    n ≤ 2 * L.length * (L.length + pairDefects L (trace σ a n)) := by
  have lim := closed_budget σ a n L nd inside closed
  have size := span_le_area L
  have h := Nat.mul_le_mul size (charges_le L (trace σ a n))
  rw [← Nat.mul_assoc, Nat.mul_comm L.length 2] at h
  exact Nat.le_trans lim h

/-! ## Cancellation on coordinate lines -/

inductive Axis where
  | horizontal | vertical
  deriving DecidableEq, Repr

abbrev LineKey := Axis × Int

def axisKey : Event → LineKey
  | (c,.east) | (c,.west) => (.horizontal,c.1)
  | (c,.north) | (c,.south) => (.vertical,c.2)

def directionSign : Side → Int
  | .north | .east => 1
  | .south | .west => -1

def net (k : LineKey) (t : List Event) : Int :=
  (t.map (fun e => if axisKey e = k then directionSign e.2 else 0)).sum

/-- Sum of absolute east-minus-west departures by column and
north-minus-south departures by row. Opposing biases can cancel across sites. -/
def variation (t : List Event) : Nat :=
  ((t.map axisKey).eraseDups.map (fun k => (net k t).natAbs)).sum

private def weight (L : List Cell) : LineKey → Int
  | (.horizontal,x) => -slope (columns L) x
  | (.vertical,y) => -slope (rows L) y

private theorem step_weight (L : List Cell) (c : Cell) (hc : c ∈ L) (d : Side) :
    cost L c d ≤ weight L (axisKey (c,d)) * directionSign d := by
  have X := line_slope (columns L) c.1
  have Y := line_slope (rows L) c.2
  have hx : c.1 ∈ columns L := List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)
  have hy : c.2 ∈ rows L := List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)
  simp [hx,hy] at X Y
  cases d <;> simp [cost,potential,neighbour,weight,axisKey,directionSign] <;> omega

private theorem weight_bound (L : List Cell) (k : LineKey) : (weight L k).natAbs ≤ span L := by
  obtain ⟨axis,z⟩ := k
  cases axis with
  | horizontal => exact (by simpa [weight,span] using Nat.le_trans (line_slope (columns L) z).2.2
                              (Nat.le_max_left _ (rows L).length))
  | vertical => exact (by simpa [weight,span] using Nat.le_trans (line_slope (rows L) z).2.2
                            (Nat.le_max_right (columns L).length _))

theorem distinct_keys {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  match xs with
  | [] => exact List.nodup_nil
  | a::rest =>
    rw [List.eraseDups_cons]
    apply List.nodup_cons.mpr
    refine ⟨fun hit => ?_, distinct_keys _⟩
    simpa using (List.mem_filter.mp (List.mem_eraseDups.mp hit)).2
termination_by xs.length
decreasing_by have := List.length_filter_le (fun b => !(b == a)) rest; simp; omega

private theorem cost_grouped (L : List Cell) (t : List Event) (K : List LineKey) (nd : K.Nodup)
    (inside : ∀ e ∈ t, e.1 ∈ L) (keys : ∀ e ∈ t, axisKey e ∈ K) :
    totalCost L t ≤ (K.map (fun k => weight L k * net k t)).sum := by
  induction t with
  | nil => simp [totalCost, net, List.map_const', List.sum_replicate_int]
  | cons e t ih =>
    have tail := ih (fun d hd => inside d (by simp [hd])) (fun d hd => keys d (by simp [hd]))
    have point (k : LineKey) : weight L k * net k (e::t) =
        if axisKey e = k then weight L (axisKey e) * directionSign e.2 + weight L k * net k t
        else weight L k * net k t := by
      by_cases h : axisKey e = k <;> simp [net,h,Int.mul_add]
    simp only [point,split_charge _ _ (axisKey e) _ nd, keys e (by simp),ite_true]
    have first := step_weight L e.1 (inside e (by simp)) e.2
    change cost L e.1 e.2 ≤ weight L (axisKey e) * directionSign e.2 at first
    change cost L e.1 e.2 + totalCost L t ≤ _
    omega

private theorem grouped_bound (L : List Cell) (t : List Event) (K : List LineKey) :
    (K.map (fun k => weight L k * net k t)).sum ≤
      (span L : Int) * ((K.map (fun k => (net k t).natAbs)).sum : Nat) := by
  induction K with
  | nil => simp
  | cons k ks ih =>
    have w := Nat.mul_le_mul_right (net k t).natAbs (weight_bound L k)
    rw [← Int.natAbs_mul] at w
    have term := @Int.le_natAbs (weight L k * net k t)
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,Int.mul_add]
    exact Int.add_le_add (Int.le_trans term (by exact_mod_cast w)) ih

private theorem cost_variation (L : List Cell) (t : List Event)
    (inside : ∀ e ∈ t, e.1 ∈ L) : totalCost L t ≤ (span L : Int) * (variation t : Int) := by
  let keys := (t.map axisKey).eraseDups
  have h := cost_grouped L t keys (distinct_keys _) inside
    (fun e he => List.mem_eraseDups.mpr (List.mem_map.mpr ⟨e,he,rfl⟩))
  exact Int.le_trans h (grouped_bound L t keys)

/-- Bound via signed traffic, grouping each horizontal departure by its
column and each vertical departure by its row. -/
theorem line_budget (σ : SymbolField) (a n : Nat) (L : List Cell)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) :
    (n : Int) ≤ potential L (W σ (a+n)).cell - potential L (W σ a).cell +
      (span L : Int) * (variation (trace σ a n) : Int) := by
  have h := cost_variation L _ (trace_stays σ a n L inside)
  have tel := telescope σ a n L
  omega

theorem closed_line_budget (σ : SymbolField) (a n : Nat) (L : List Cell)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (closed : (W σ (a+n)).cell = (W σ a).cell) :
    n ≤ span L * variation (trace σ a n) := by
  have := line_budget σ a n L inside
  rw [closed] at this
  omega

/-- Retain both exits of a defective pair. Their signed contribution can
cancel that of another pair elsewhere on the same coordinate line. -/
def failedPair (a b : Side) : List Side := if b = a.opposite then [] else [a,b]

def failedExits : List Side → List Side
  | a :: b :: c :: d :: rest => failedPair a c ++ failedPair b d ++ failedExits rest
  | [a, _, c] => failedPair a c
  | _ => []

def failedEvents (L : List Cell) (t : List Event) : List Event :=
  L.flatMap (fun c => (failedExits (exits c t)).map (fun d => (c,d)))

def unmatched (L : List Cell) (t : List Event) : Nat :=
  (L.map (fun c => unpaired (exits c t))).sum

private theorem failed_pair_cost (L : List Cell) (c : Cell) (hc : c ∈ L) (a b : Side) :
    cost L c a + cost L c b ≤ ((failedPair a b).map (cost L c)).sum := by
  by_cases eq : b = a.opposite
  · simpa [failedPair,eq] using (costs L c hc a).2
  · simp [failedPair,eq]

private theorem failed_site_cost (L : List Cell) (c : Cell) (hc : c ∈ L) (xs : List Side) :
    (xs.map (cost L c)).sum ≤ (span L : Int)*(unpaired xs : Int) +
        ((failedExits xs).map (cost L c)).sum := by
  match xs with
  | a :: b :: p :: q :: rest =>
    have := failed_pair_cost L c hc a p
    have := failed_pair_cost L c hc b q
    have := failed_site_cost L c hc rest
    simp only [failedExits, unpaired, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  | [a,b,p] =>
    have := failed_pair_cost L c hc a p
    have := (costs L c hc b).1
    simp [failedExits,unpaired]; omega
  | [a,b] =>
    have := (costs L c hc a).1
    have := (costs L c hc b).1
    simp [failedExits,unpaired]; omega
  | [a] => simpa [failedExits,unpaired] using (costs L c hc a).1
  | [] => simp [failedExits,unpaired]

private theorem failed_total (L K : List Cell) (t : List Event) (sub : ∀ c ∈ K, c ∈ L) :
    (K.map (fun c => ((exits c t).map (cost L c)).sum)).sum ≤
      (span L : Int) * (unmatched K t : Int) + totalCost L (failedEvents K t) := by
  induction K with
  | nil => simp [failedEvents,totalCost,unmatched]
  | cons c cs ih =>
    have hc := failed_site_cost L c (sub c (by simp)) (exits c t)
    have rest := ih (fun p hp => sub p (by simp [hp]))
    simp only [failedEvents,totalCost,unmatched,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append,List.map_map,Function.comp_def,Int.natCast_add,Int.mul_add] at *
    have same : ((failedExits (exits c t)).map (fun x => cost L c x)).sum =
        ((failedExits (exits c t)).map (cost L c)).sum := rfl
    omega

theorem unmatched_le (L : List Cell) (t : List Event) : unmatched L t ≤ 2*L.length := by
  induction L with
  | nil => simp [unmatched]
  | cons c cs ih =>
    have := unpaired_le (exits c t)
    simp only [unmatched,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- Only unmatched reads and the uncancelled signed traffic of failed pairs
are charged. Twice the signed-pair statistic P is the variation on failedEvents. -/
theorem interval_signed_pair_budget (σ : SymbolField) (a n : Nat) (L : List Cell) (nd : L.Nodup)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) :
    let t := trace σ a n
    (n : Int) ≤ potential L (W σ (a+n)).cell - potential L (W σ a).cell +
      (span L : Int) * ((unmatched L t : Int) + (variation (failedEvents L t) : Int)) := by
  let t := trace σ a n
  have contained : ∀ e ∈ failedEvents L t, e.1 ∈ L := by
    intro e he
    obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp he
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
    exact hc
  have b := cost_variation L _ contained
  have s := failed_total L L t (fun _ h => h)
  rw [← sum_by_site (cost L) L t nd (trace_stays σ a n L inside)] at s
  change totalCost L (trace σ a n) ≤ _ at s
  rw [telescope] at s
  dsimp only
  change _ ≤ _ + (span L : Int) * ((unmatched L t : Int) + (variation (failedEvents L t) : Int))
  rw [Int.mul_add]
  omega

theorem signed_pair_budget (σ : SymbolField) (a n : Nat) (L : List Cell) (nd : L.Nodup)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (closed : (W σ (a+n)).cell = (W σ a).cell) :
    let t := trace σ a n
    n ≤ span L * (unmatched L t + variation (failedEvents L t)) := by
  have h := interval_signed_pair_budget σ a n L nd inside
  dsimp only at h ⊢
  rw [closed, Int.mul_add] at h
  rw [Nat.mul_add]
  omega

theorem area_and_signed_traffic (σ : SymbolField) (a n : Nat) (L : List Cell) (nd : L.Nodup)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (closed : (W σ (a+n)).cell = (W σ a).cell) :
    n ≤ L.length * (2*L.length + variation (failedEvents L (trace σ a n))) := by
  apply Nat.le_trans (signed_pair_budget σ a n L nd inside closed)
  exact Nat.mul_le_mul (span_le_area L) (Nat.add_le_add_right (unmatched_le L _) _)

/-- Concrete all-scale reduction: signed failure traffic at most 4m on
a closed interval implies duration at most 6m². -/
theorem quadratic_of_signed_pairs (σ : SymbolField) (a n : Nat) (L : List Cell) (nd : L.Nodup)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (closed : (W σ (a+n)).cell = (W σ a).cell)
    (linear : variation (failedEvents L (trace σ a n)) ≤ 4*L.length) :
    n ≤ 6 * L.length^2 := by
  have b := area_and_signed_traffic σ a n L nd inside closed
  have total : 2*L.length + variation (failedEvents L (trace σ a n)) ≤ 6*L.length := by omega
  have le := Nat.mul_le_mul_left L.length total
  rw [← Nat.mul_assoc, Nat.mul_comm L.length 6, Nat.mul_assoc, ← Nat.pow_two] at le
  exact Nat.le_trans b le

/-- A nearest-neighbour coordinate path must depart from each intervening
coordinate before reaching its endpoint. The endpoint itself can be new. -/
private theorem coordinate_travel (f : Nat → Int) (n : Nat) (K : List Int)
    (steps : ∀ i < n, (f (i+1) - f i).natAbs ≤ 1) (inK : ∀ i < n, f i ∈ K) :
    (f n - f 0).natAbs ≤ K.length := by
  have up (g : Nat → Int) (marks : List Int)
      (step : ∀ i < n, g (i+1) ≤ g i + 1) (mem : ∀ i < n, g i ∈ marks) :
      (g n - g 0).toNat ≤ marks.length := by
    let d := (g n - g 0).toNat
    let band := (List.range d).map (fun (j : Nat) => g 0 + (j : Int))
    have nd : band.Nodup := by
      apply List.pairwise_map.mpr
      exact List.nodup_range.imp (fun {_ _} h => by intro he; apply h; omega)
    have hit (z : Int) (lo : g 0 ≤ z) : ∀ k ≤ n, z < g k → ∃ i < k, g i = z := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk hz
        by_cases old : z < g k
        · obtain ⟨i,hi,eq⟩ := ih (by omega) old
          exact ⟨i,by omega,eq⟩
        · have := step k (by omega)
          exact ⟨k,by omega,by omega⟩
    have sub : band ⊆ marks := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      have hj' : j < (g n - g 0).toNat := List.mem_range.mp hj
      obtain ⟨i,hi,eq⟩ := hit (g 0 + (j : Int)) (by omega) n (by omega) (by omega)
      exact eq ▸ mem i hi
    simpa [band,d] using nd.length_le_of_subset sub
  have pos := up f K (fun i hi => by have := steps i hi; omega) inK
  have neg := up (fun i => -f i) (K.map Neg.neg) (fun i hi => by have := steps i hi; omega)
    (fun i hi => List.mem_map.mpr ⟨f i,inK i hi,rfl⟩)
  simp only [List.length_map] at neg
  omega

private theorem line_travel (K : List Int) (x y : Int) :
    line K x - line K y ≤ ((K.length * (x-y).natAbs : Nat) : Int) := by
  induction K with
  | nil => simp [line]
  | cons z zs ih =>
    have single : dist x z - dist y z ≤ (x-y).natAbs := by
      unfold dist; split <;> split <;> omega
    simp only [line,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,
      Int.natCast_add] at *
    omega

private theorem endpoint_cost (σ : SymbolField) (a n : Nat) (L : List Cell)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) :
    potential L (W σ (a+n)).cell - potential L (W σ a).cell ≤ (2*L.length^2 : Nat) := by
  let path := fun k => (W σ (a+k)).cell
  have step (k : Nat) : ( (path (k+1)).1 - (path k).1 ).natAbs ≤ 1 ∧
      ( (path (k+1)).2 - (path k).2 ).natAbs ≤ 1 := by
    have move : path (k+1) = neighbour (path k) (exitSide (W σ (a+k))) := by
      dsimp only [path]; rw [← Nat.add_assoc]; rfl
    rw [move]; cases exitSide (W σ (a+k)) <;> simp [neighbour] <;> omega
  have X := coordinate_travel (fun k => (path k).1) n (columns L) (fun i _ => (step i).1)
    (fun i hi => List.mem_eraseDups.mpr (List.mem_map.mpr ⟨path i,inside i hi,rfl⟩))
  have Y := coordinate_travel (fun k => (path k).2) n (rows L) (fun i _ => (step i).2)
    (fun i hi => List.mem_eraseDups.mpr (List.mem_map.mpr ⟨path i,inside i hi,rfl⟩))
  have sx : (columns L).length ≤ L.length := Nat.le_trans (Nat.le_max_left _ _) (span_le_area L)
  have sy : (rows L).length ≤ L.length := Nat.le_trans (Nat.le_max_right _ _) (span_le_area L)
  have dx := Nat.mul_le_mul sx (Nat.le_trans X sx)
  have dy := Nat.mul_le_mul sy (Nat.le_trans Y sy)
  have lx := line_travel (columns L) (path n).1 (path 0).1
  have ly := line_travel (rows L) (path n).2 (path 0).2
  simp only [path,Nat.add_zero] at dx dy lx ly
  simp only [potential,Nat.pow_two]
  omega

/-- A sufficient condition for a quadratic bound on a physical discovery
gap, allowing overlap with partial laps and a new cell at its endpoint. -/
theorem open_quadratic_of_signed_pairs (σ : SymbolField) (a n : Nat) (L : List Cell) (nd : L.Nodup)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (linear : variation (failedEvents L (trace σ a n)) ≤ 4*L.length) :
    n ≤ 8 * L.length^2 := by
  have h := interval_signed_pair_budget σ a n L nd inside
  dsimp only at h
  have u := unmatched_le L (trace σ a n)
  have e := endpoint_cost σ a n L inside
  have total : unmatched L (trace σ a n) + variation (failedEvents L (trace σ a n)) ≤ 6*L.length := by omega
  have size := Nat.mul_le_mul (span_le_area L) total
  rw [← Nat.mul_assoc, Nat.mul_comm L.length 6, Nat.mul_assoc, ← Nat.pow_two] at size
  exact_mod_cast (show (n : Int) ≤ ((8*L.length^2 : Nat) : Int) from by
    have b := (Int.ofNat_le.mpr size)
    simp only [Int.natCast_mul, Int.natCast_add] at b
    omega)

end TurmiteLean.Parity.PairedDepartureBudget
