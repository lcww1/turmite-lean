import TurmiteLean.Parity.PairedDepartureBudget

/-! Two disjoint ways to witness signed cancellation in an LLRR interval.
Each site's first departure in the interval is local slot one. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.VisitOrder

/-- Aligned local exits in the order forward, back, forward, back. -/
def alternating (a b c d : Side) : Bool :=
  b == a.opposite && c == a && d == b

/-- The two arrival patterns that produce an alternating block. The opening
phase decides whether the first two arrivals agree or oppose. -/
theorem alternating_iff_arrivals (s : Symbol) (a b c d : Side) :
    alternating (turn (rotorOf s) a) (turn (rotorOf (s+1)) b)
        (turn (rotorOf (s+2)) c) (turn (rotorOf (s+3)) d) = true ↔
      c = a.opposite ∧ d = b.opposite ∧
        b = (if rotorOf s = rotorOf (s+1) then a.opposite else a) := by
  cases a <;> cases b <;> cases c <;> cases d <;> revert s <;> decide

private theorem exit_axis (colour : Bool) (r s : Rotor) (h g : Side)
    (u : entryB colour h.opposite = true) (v : entryB colour g.opposite = true) :
    turn s g = turn r h ∨ turn s g = (turn r h).opposite := by
  cases colour <;> cases r <;> cases s <;> cases h <;> cases g <;> revert u v <;> decide

/-- Two different departures from a cell in one canonical lap must use
opposite exits. Equal exits would repeat the successor itinerary half-edge. -/
theorem opposite_exits_in_lap (σ : SymbolField) (hb : BlockAligned σ) (i j k : Nat)
    (hj : j < (stageLap σ hb.finiteRotorSupport i).length)
    (hk : k < (stageLap σ hb.finiteRotorSupport i).length) (distinct : j ≠ k) :
    let T := returnTime σ hb.finiteRotorSupport i
    (W σ (T+j)).cell = (W σ (T+k)).cell →
      exitSide (W σ (T+k)) = (exitSide (W σ (T+j))).opposite := by
  let T := returnTime σ hb.finiteRotorSupport i
  let lap := stageLap σ hb.finiteRotorSupport i
  change j < lap.length at hj
  change k < lap.length at hk
  change (W σ (T+j)).cell = (W σ (T+k)).cell → _
  intro same
  have u := arrival_W σ (T+j)
  have v := arrival_W σ (T+k)
  unfold Arrival at u v
  rw [← same] at v
  rcases exit_axis _ (rotorOf ((W σ (T+j)).symbols (W σ (T+j)).cell))
      (rotorOf ((W σ (T+k)).symbols (W σ (T+k)).cell)) _ _ u v with eq | opp
  · change exitSide (W σ (T+k)) = exitSide (W σ (T+j)) at eq
    have head (n : Nat) (hn : n ≤ lap.length) :
        incoming (W σ (T+n)) = itinerary (lapIter i σ) n := by
      rw [W_returnTime_add σ hb]
      exact (prefix_invariant _ _ _ lap (stageH1 σ hb i) n hn).head
    exfalso
    apply distinct
    apply lap.succ_injective j k hj hk
    rw [← head (j+1) (by omega), ← head (k+1) (by omega), ← Nat.add_assoc, ← Nat.add_assoc]
    change (⟨neighbour (W σ (T+j)).cell (exitSide (W σ (T+j))), (exitSide (W σ (T+j))).opposite⟩ :
      LatticeHalfEdge) = ⟨neighbour (W σ (T+k)).cell (exitSide (W σ (T+k))), (exitSide (W σ (T+k))).opposite⟩
    rw [eq,same]
  · exact opp

def alternatingCount : List Side → Nat
  | a :: b :: c :: d :: rest =>
      (if alternating a b c d then 1 else 0) + alternatingCount rest
  | _ => 0

def alternatingBlocks (L : List Cell) (t : List Event) : Nat :=
  (L.map (fun p => alternatingCount (exits p t))).sum

private def reduced : List Side → List Side
  | a :: b :: c :: d :: rest =>
      (if alternating a b c d then [] else failedPair a c ++ failedPair b d) ++ reduced rest
  | xs => failedExits xs

private theorem pair_length (a b : Side) : (failedPair a b).length = 2 * defect a b := by
  simp only [failedPair, defect]; split <;> rfl

private theorem alternating_shape {a b c d : Side} (h : alternating a b c d = true) :
    b = a.opposite ∧ c = a ∧ d = b := by simpa [alternating,and_assoc] using h

private theorem reduced_length (xs : List Side) :
    (reduced xs).length + 4 * alternatingCount xs = 2 * defects xs := by
  match xs with
  | a :: b :: c :: d :: rest =>
    have ih := reduced_length rest
    by_cases h : alternating a b c d = true
    · obtain ⟨hb,hc,hd⟩ := alternating_shape h
      subst d; subst c; subst b
      cases a <;> simp [reduced,alternatingCount,alternating,defects,defect,Side.opposite] <;> omega
    · simp [reduced,alternatingCount,defects,h,pair_length]; omega
  | [a,b,c] => simp [reduced,alternatingCount,defects,failedExits,pair_length]
  | [a,b] | [a] | [] => simp [reduced,alternatingCount,defects,failedExits]

private theorem net_append (k : LineKey) (s t : List Event) :
    net k (s ++ t) = net k s + net k t := by simp [net]

private theorem pair_net (k : LineKey) (p : Cell) (a b : Side) :
    net k ((failedPair a b).map (p,·)) = net k [(p,a),(p,b)] := by
  by_cases eq : b = a.opposite
  · subst b
    have H := Classical.em ((Axis.horizontal,p.1) = k)
    have V := Classical.em ((Axis.vertical,p.2) = k)
    cases a <;> rcases H with h | h <;> rcases V with v | v <;>
      simp [failedPair,net,axisKey,directionSign,Side.opposite,h,v]
  · simp [failedPair,eq]

/-- The exits paired by neither local pair. In a three-read tail the middle
read is unmatched, since slots one and three have already been paired. -/
def unmatchedExits : List Side → List Side
  | _ :: _ :: _ :: _ :: rest => unmatchedExits rest
  | [_,b,_] => [b]
  | xs => xs

/-- Pairing preserves the full signed traffic except for unmatched tail
exits. Rearranging four exits in a complete quartet can change which pairs
fail, but leaves the quartet's contribution to every line net invariant. -/
theorem failed_net_add_unmatched (k : LineKey) (p : Cell) (xs : List Side) :
    net k ((failedExits xs).map (p,·)) + net k ((unmatchedExits xs).map (p,·)) =
      net k (xs.map (p,·)) := by
  match xs with
  | a :: b :: c :: d :: rest =>
    have ih := failed_net_add_unmatched k p rest
    simp only [failedExits,unmatchedExits,List.map_append,net_append,pair_net]
    simp [net] at ih ⊢; omega
  | [a,b,c] =>
    simp only [failedExits,unmatchedExits,pair_net]
    simp [net]; omega
  | [a,b] | [a] | [] => simp [failedExits,unmatchedExits,net]

private theorem opposite_net (k : LineKey) (p : Cell) (a : Side) :
    net k [(p,a),(p,a),(p,a.opposite),(p,a.opposite)] = 0 := by
  have H := Classical.em ((Axis.horizontal,p.1) = k)
  have V := Classical.em ((Axis.vertical,p.2) = k)
  cases a <;> rcases H with h | h <;> rcases V with v | v <;>
    simp [net,axisKey,directionSign,Side.opposite,h,v]

/-- A quartet supplied by two opposite-exit double visits is neutral,
regardless of which direction the second double visit takes first. -/
theorem two_double_visits_net (k : LineKey) (p : Cell) (a b : Side) :
    net k ((failedExits [a,a.opposite,b,b.opposite]).map (p,·)) = 0 := by
  have H := Classical.em ((Axis.horizontal,p.1) = k)
  have V := Classical.em ((Axis.vertical,p.2) = k)
  cases a <;> cases b <;> rcases H with h | h <;> rcases V with v | v <;>
    simp [net,axisKey,directionSign,Side.opposite,failedExits,failedPair,h,v]

private theorem site_net (k : LineKey) (p : Cell) (xs : List Side) :
    net k ((failedExits xs).map (p,·)) = net k ((reduced xs).map (p,·)) := by
  match xs with
  | a :: b :: c :: d :: rest =>
    by_cases h : alternating a b c d = true
    · obtain ⟨hb,hc,hd⟩ := alternating_shape h
      subst d; subst c; subst b
      have ne (x : Side) : x ≠ x.opposite := by cases x <;> decide
      simp only [failedExits,failedPair,ne,ite_false,reduced,h,ite_true,List.nil_append]
      change net k ([(p,a),(p,a),(p,a.opposite),(p,a.opposite)] ++ _) = _
      rw [net_append,opposite_net,Int.zero_add]
      exact site_net k p rest
    · simp only [failedExits,reduced,h,Bool.false_eq_true,ite_false,List.map_append,net_append,site_net k p rest]
  | [a,b,c] | [a,b] | [a] | [] => rfl

private def reducedEvents (L : List Cell) (t : List Event) :=
  L.flatMap (fun p => (reduced (exits p t)).map (p,·))

private theorem reduced_net (L : List Cell) (t : List Event) (k : LineKey) :
    net k (failedEvents L t) = net k (reducedEvents L t) := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    simp only [failedEvents,reducedEvents,List.flatMap_cons,net_append] at ih ⊢
    rw [site_net,ih]

private theorem reduced_total (L : List Cell) (t : List Event) :
    (reducedEvents L t).length + 4 * alternatingBlocks L t = 2 * pairDefects L t := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    have := reduced_length (exits p t)
    simp only [reducedEvents,alternatingBlocks,pairDefects,List.flatMap_cons,List.length_append,
      List.length_map,List.map_cons,List.sum_cons] at ih ⊢
    omega

private def charge (e : Event) (k : LineKey) : Int :=
  if axisKey e = k then directionSign e.2 else 0

private theorem single_charge (e : Event) (ks : List LineKey) (nd : ks.Nodup) :
    (ks.map (fun k => (charge e k).natAbs)).sum = if axisKey e ∈ ks then 1 else 0 := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨absent,nd'⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,ih nd',List.mem_cons]
    have unit : (directionSign e.2).natAbs = 1 := by cases e.2 <;> rfl
    by_cases h : axisKey e = k
    · simp [charge,h,absent,unit]
    · simp [charge,h]

private theorem sum_triangle {α : Type} (ks : List α) (f g : α → Int) :
    (ks.map (fun k => (f k + g k).natAbs)).sum ≤
      (ks.map (fun k => (f k).natAbs)).sum + (ks.map (fun k => (g k).natAbs)).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have := Int.natAbs_add_le (f k) (g k)
    simp only [List.map_cons,List.sum_cons]; omega

private theorem total_net_le (ks : List LineKey) (nd : ks.Nodup) (t : List Event) :
    (ks.map (fun k => (net k t).natAbs)).sum ≤ t.length := by
  induction t with
  | nil => simp [net,List.map_const',List.sum_replicate_nat]
  | cons e t ih =>
    have h := sum_triangle ks (charge e) (fun k => net k t)
    rw [single_charge e ks nd] at h
    change (ks.map (fun k => (charge e k + net k t).natAbs)).sum ≤ t.length+1
    split at h <;> omega

/-- Each alternating local quartet retires two failed pairs. This bound is
in exit units, so a quartet saves four. It holds for arbitrary event lists. -/
theorem variation_add_four_blocks_le (L : List Cell) (t : List Event) :
    variation (failedEvents L t) + 4 * alternatingBlocks L t ≤ 2 * pairDefects L t := by
  have b := total_net_le ((failedEvents L t).map axisKey).eraseDups (distinct_keys _)
    (reducedEvents L t)
  simp only [variation,reduced_net L t]
  have := reduced_total L t
  omega

/-- A failed pair dated by the physical departure that completed it. -/
structure Failure where
  clock : Nat
  cell : Cell
  firstExit : Side
  secondExit : Side

def Failure.events (p : Failure) : List Event := [(p.cell,p.firstExit),(p.cell,p.secondExit)]

private def packet (p : Cell) (a b : Side × Nat) : List Failure :=
  if b.1 = a.1.opposite then [] else [⟨b.2,p,a.1,b.1⟩]

private def sitePackets (p : Cell) : List (Side × Nat) → List Failure
  | a :: b :: c :: d :: rest => packet p a c ++ packet p b d ++ sitePackets p rest
  | [a, _, c] => packet p a c
  | _ => []

private def readsAt (p : Cell) (t : List (Event × Nat)) : List (Side × Nat) :=
  t.filterMap (fun (e,i) => if e.1 = p then some (e.2,i) else none)

private theorem read_directions (p : Cell) (t : List (Event × Nat)) :
    (readsAt p t).map Prod.fst = exits p (t.map Prod.fst) := by
  induction t with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨⟨q,d⟩,i⟩ := e
    by_cases h : q = p <;> simp [readsAt,exits,h] at ih ⊢ <;> exact ih

private theorem packet_events (p : Cell) (a b : Side × Nat) :
    (packet p a b).flatMap Failure.events = (failedPair a.1 b.1).map (p,·) := by
  by_cases h : b.1 = a.1.opposite <;> simp [packet,failedPair,Failure.events,h]

private theorem site_events (p : Cell) (s : List (Side × Nat)) :
    (sitePackets p s).flatMap Failure.events = (failedExits (s.map Prod.fst)).map (p,·) := by
  match s with
  | a :: b :: c :: d :: rest =>
    simp [sitePackets,failedExits,packet_events,site_events p rest,List.append_assoc]
  | [a,b,c] => simp [sitePackets,failedExits,packet_events]
  | [a,b] | [a] | [] => rfl

private def packets (L : List Cell) (t : List Event) : List Failure :=
  L.flatMap (fun p => sitePackets p (readsAt p t.zipIdx))

private theorem packet_trace (L : List Cell) (t : List Event) :
    (packets L t).flatMap Failure.events = failedEvents L t := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    simp only [packets,failedEvents,List.flatMap_cons,List.flatMap_append,site_events,
      read_directions,List.zipIdx_map_fst] at ih ⊢
    rw [ih]

/-- Sort by completion clock before comparing consecutive failures on a line.
The original failedEvents is grouped by site. -/
def completionOrder (L : List Cell) (t : List Event) : List Failure :=
  (packets L t).mergeSort (fun p q => p.clock ≤ q.clock)

private theorem site_completion (p : Cell) (xs : List (Side × Nat)) (q : Failure) :
    q ∈ sitePackets p xs → q.cell = p ∧ (q.secondExit,q.clock) ∈ xs := by
  have one (a b : Side × Nat) (hb : b ∈ xs) (h : q ∈ packet p a b) :
      q.cell = p ∧ (q.secondExit,q.clock) ∈ xs := by
    unfold packet at h
    split at h
    · contradiction
    · simp only [List.mem_singleton] at h
      subst q
      exact ⟨rfl,hb⟩
  match xs with
  | a :: b :: c :: d :: rest =>
    intro h
    simp only [sitePackets,List.mem_append] at h
    rcases h with (ac | bd) | hr
    · exact one a c (by simp) ac
    · exact one b d (by simp) bd
    · obtain ⟨hc,ht⟩ := site_completion p rest q hr
      exact ⟨hc,by simp [ht]⟩
  | [a,b,c] => exact one a c (by simp)
  | [a,b] | [a] | [] => simp [sitePackets]

/-- The recorded completion time indexes the physical departure with its stated exit. -/
theorem completion_departure (L : List Cell) (t : List Event) (q : Failure)
    (hq : q ∈ completionOrder L t) : t[q.clock]? = some (q.cell,q.secondExit) := by
  obtain ⟨p,_,hs⟩ := List.mem_flatMap.mp ((List.mergeSort_perm (packets L t) _).subset hq)
  obtain ⟨hp,hm⟩ := site_completion p _ q hs
  obtain ⟨⟨⟨c,d⟩,i⟩,hi,hit⟩ := List.mem_filterMap.mp hm
  simp only at hit
  split at hit
  · next eq =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      simpa [hp,eq] using List.mem_zipIdx_iff_getElem?.mp hi
  · contradiction

theorem completion_site_mem (L : List Cell) (t : List Event) (q : Failure)
    (hq : q ∈ completionOrder L t) : q.cell ∈ L := by
  obtain ⟨p,hp,hs⟩ := List.mem_flatMap.mp ((List.mergeSort_perm (packets L t) _).subset hq)
  rwa [(site_completion p _ q hs).1]

private theorem perm_net (k : LineKey) {s t : List Failure} (h : s.Perm t) :
    net k (s.flatMap Failure.events) = net k (t.flatMap Failure.events) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatMap_cons,net_append,ih]
  | swap _ _ _ => simp only [List.flatMap_cons,net_append]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Nonzero signed pair contributions on one line, in the supplied order.
On the physical walk each entry is +2 or -2 in exit units. -/
def lineScores (k : LineKey) (ps : List Failure) : List Int :=
  ps.filterMap (fun p => let z := net k p.events; if z = 0 then none else some z)

private theorem trace_exit_axis (σ : SymbolField) (a n : Nat) (e : Event) (he : e ∈ trace σ a n) :
    entryB (oddColour e.1) e.2 = false := by
  induction n generalizing a with
  | zero => simp [trace] at he
  | succ n ih =>
    rw [trace] at he
    rcases List.mem_cons.mp he with rfl | ht
    · have turn_exit (o : Bool) (r : Rotor) (h : Side) :
          entryB o h.opposite = true → entryB o (turn r h) = false := by
        cases o <;> cases r <;> cases h <;> decide
      exact turn_exit _ _ _ (arrival_W σ a)
    · exact ih (a+1) ht

private theorem uniform_packets (p : Cell) (xs : List (Side × Nat))
    (axis : ∀ x ∈ xs, entryB (oddColour p) x.1 = false) :
    ∀ q ∈ sitePackets p xs, q.firstExit = q.secondExit := by
  have pair (a b : Side × Nat) (ha : a ∈ xs) (hb : b ∈ xs) :
      ∀ q ∈ packet p a b, q.firstExit = q.secondExit := by
    have alternatives (o : Bool) (x y : Side) :
        entryB o x = false → entryB o y = false → y = x ∨ y = x.opposite := by
      cases o <;> cases x <;> cases y <;> decide
    rcases alternatives _ _ _ (axis _ ha) (axis _ hb) with eq | opp
    · intro q hq
      unfold packet at hq
      split at hq
      · contradiction
      · simp only [List.mem_singleton] at hq
        subst q; exact eq.symm
    · simp [packet,opp]
  match xs with
  | a :: b :: c :: d :: rest =>
    intro q h
    simp only [sitePackets,List.mem_append] at h
    rcases h with (ac | bd) | hr
    · exact pair a c (by simp) (by simp) q ac
    · exact pair b d (by simp) (by simp) q bd
    · exact uniform_packets p rest (fun x hx => axis x (by simp [hx])) q hr
  | [a,b,c] => exact pair a c (by simp) (by simp)
  | [a,b] | [a] | [] => simp [sitePackets]

/-- The scores along an actual LLRR trace are in doubled pair units. -/
theorem lineScores_units (σ : SymbolField) (a n : Nat) (L : List Cell) (k : LineKey) :
    ∀ z ∈ lineScores k (completionOrder L (trace σ a n)), z = 2 ∨ z = -2 := by
  intro z hz
  obtain ⟨q,hq,score⟩ := List.mem_filterMap.mp hz
  have hp := (List.mergeSort_perm (packets L (trace σ a n)) _).subset hq
  obtain ⟨p,_,atSite⟩ := List.mem_flatMap.mp hp
  have eq := uniform_packets p _ (fun x hx => by
    have hd : x.1 ∈ (readsAt p (trace σ a n).zipIdx).map Prod.fst :=
      List.mem_map.mpr ⟨x,hx,rfl⟩
    rw [read_directions,List.zipIdx_map_fst] at hd
    obtain ⟨⟨c,d⟩,he,hit⟩ := List.mem_filterMap.mp hd
    simp only at hit
    split at hit
    · next same =>
        subst p
        have ed := Option.some.inj hit
        exact ed ▸ trace_exit_axis σ a n (c,d) he
    · contradiction) q atSite
  dsimp only at score
  split at score
  · contradiction
  · have ne := Option.some.inj score
    subst z
    simp only [Failure.events,net,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.add_zero,eq]
    by_cases line : axisKey (q.cell,q.secondExit) = k
    · simp [line]; cases q.secondExit <;> decide
    · rename_i nonzero
      simp [Failure.events,net,eq,line] at nonzero

private theorem score_sum (k : LineKey) (ps : List Failure) :
    (lineScores k ps).sum = net k (ps.flatMap Failure.events) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : net k p.events = 0 <;>
      simp [lineScores,net_append,h] at ih ⊢ <;> exact ih

private theorem completion_score_sum (k : LineKey) (L : List Cell) (t : List Event) :
    (lineScores k (completionOrder L t)).sum = net k (failedEvents L t) := by
  rw [score_sum]
  have same := perm_net k (List.mergeSort_perm (packets L t) (fun p q => p.clock ≤ q.clock))
  rwa [packet_trace] at same

/-- Sum the absolute net in disjoint consecutive pairs, with one possible tail. -/
def adjacentBound : List Int → Nat
  | a :: b :: rest => (a+b).natAbs + adjacentBound rest
  | [a] => a.natAbs
  | [] => 0

theorem abs_sum_le_adjacent (xs : List Int) : xs.sum.natAbs ≤ adjacentBound xs := by
  match xs with
  | a :: b :: rest =>
    have tri := Int.natAbs_add_le (a+b) rest.sum
    have ih := abs_sum_le_adjacent rest
    simp only [List.sum_cons,adjacentBound,← Int.add_assoc]; omega
  | [a] | [] => simp [adjacentBound]

/-- Count disjoint consecutive pairs of equal scores. -/
def sameSignPairs : List Int → Nat
  | a :: b :: rest => (if a = b then 1 else 0) + sameSignPairs rest
  | _ => 0

/-- For real scores the only charges are four exits per same-sign
neighbor pair and two exits for a single tail on an odd-length line. -/
theorem adjacent_eq_same_and_tail (xs : List Int) (units : ∀ z ∈ xs, z = 2 ∨ z = -2) :
    adjacentBound xs = 4 * sameSignPairs xs + 2 * (xs.length % 2) := by
  match xs with
  | a :: b :: rest =>
    have ih := adjacent_eq_same_and_tail rest (fun z hz => units z (by simp [hz]))
    have ha := units a (by simp)
    have hb := units b (by simp)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [adjacentBound,sameSignPairs,ih] <;> omega
  | [a] =>
    rcases units a (by simp) with rfl | rfl <;> decide
  | [] => rfl

private theorem sum_le {α : Type} (ks : List α) (f g : α → Nat) (h : ∀ k, f k ≤ g k) :
    (ks.map f).sum ≤ (ks.map g).sum := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih => exact Nat.add_le_add (h k) ih

/-- Keep only cancellations between disjoint consecutive pair completions
on each column (east/west) or row (north/south). Measured in exit units. -/
def adjacentTraffic (L : List Cell) (t : List Event) : Nat :=
  let ps := completionOrder L t
  (((failedEvents L t).map axisKey).eraseDups.map (fun k => adjacentBound (lineScores k ps))).sum

theorem variation_le_adjacentTraffic (L : List Cell) (t : List Event) :
    variation (failedEvents L t) ≤ adjacentTraffic L t := by
  apply sum_le
  intro k
  have h := abs_sum_le_adjacent (lineScores k (completionOrder L t))
  rwa [completion_score_sum] at h

/-- Leave the first completion single before pairing the rest, or start
pairing immediately. Each coordinate line may choose its own alignment. -/
def bestAdjacent (xs : List Int) : Nat :=
  match xs with
  | [] => 0
  | a :: rest => min (adjacentBound xs) (a.natAbs + adjacentBound rest)

theorem abs_sum_le_bestAdjacent (xs : List Int) : xs.sum.natAbs ≤ bestAdjacent xs := by
  cases xs with
  | nil => decide
  | cons a rest =>
    apply Nat.le_min.mpr
    refine ⟨abs_sum_le_adjacent _, ?_⟩
    exact Nat.le_trans (Int.natAbs_add_le a rest.sum)
      (Nat.add_le_add_left (abs_sum_le_adjacent rest) a.natAbs)

def bestAdjacentTraffic (L : List Cell) (t : List Event) : Nat :=
  let ps := completionOrder L t
  (((failedEvents L t).map axisKey).eraseDups.map (fun k => bestAdjacent (lineScores k ps))).sum

theorem variation_le_bestAdjacentTraffic (L : List Cell) (t : List Event) :
    variation (failedEvents L t) ≤ bestAdjacentTraffic L t := by
  apply sum_le
  intro k
  have h := abs_sum_le_bestAdjacent (lineScores k (completionOrder L t))
  rwa [completion_score_sum] at h

theorem bestAdjacentTraffic_le_adjacentTraffic (L : List Cell) (t : List Event) :
    bestAdjacentTraffic L t ≤ adjacentTraffic L t := by
  apply sum_le
  intro k
  cases lineScores k (completionOrder L t) with
  | nil => decide
  | cons _ _ => exact Nat.min_le_left _ _

/-- A per-line choice of alignment suffices on intervals with arbitrary endpoints. -/
theorem open_quadratic_of_best_adjacent (σ : SymbolField) (a n : Nat) (L : List Cell) (nd : L.Nodup)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (budget : bestAdjacentTraffic L (trace σ a n) ≤ 4 * L.length) :
    n ≤ 8 * L.length^2 :=
  open_quadratic_of_signed_pairs σ a n L nd inside
    (Nat.le_trans (variation_le_bestAdjacentTraffic _ _) budget)

/-- Same-direction neighbors contribute two pairs; an odd line contributes one. -/
def neighborCharge (L : List Cell) (t : List Event) : Nat :=
  let ps := completionOrder L t
  (((failedEvents L t).map axisKey).eraseDups.map (fun k =>
    let xs := lineScores k ps
    2 * sameSignPairs xs + xs.length % 2)).sum

theorem adjacentTraffic_eq_twice_charge (σ : SymbolField) (a n : Nat) (L : List Cell) :
    adjacentTraffic L (trace σ a n) = 2 * neighborCharge L (trace σ a n) := by
  unfold adjacentTraffic neighborCharge
  dsimp only
  generalize ((failedEvents L (trace σ a n)).map axisKey).eraseDups = ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      adjacent_eq_same_and_tail _ (lineScores_units σ a n L k)]
    omega

/-- A sufficient order-sensitive criterion for a closed plateau of area m. -/
theorem quadratic_of_adjacent (σ : SymbolField) (a n : Nat) (L : List Cell) (nd : L.Nodup)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (closed : (W σ (a+n)).cell = (W σ a).cell)
    (budget : neighborCharge L (trace σ a n) ≤ 2 * L.length) :
    n ≤ 6 * L.length^2 := by
  apply quadratic_of_signed_pairs σ a n L nd inside closed
  have h := variation_le_adjacentTraffic L (trace σ a n)
  rw [adjacentTraffic_eq_twice_charge] at h
  omega

end TurmiteLean.Parity.PairedDepartureBudget.VisitOrder
