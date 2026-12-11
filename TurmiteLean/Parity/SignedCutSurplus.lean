import TurmiteLean.Parity.FlexibleAlignment

/-! Signed failures as differences of traffic on neighbouring lattice cuts.
Local pair slots start afresh at the opening clock. All traffic is in
individual exits, so the absolute failed traffic on physical traces is 2P. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus
open VisitOrder

/-- Geometric left-right reflection of a recorded departure. This compares
observed paths and makes no symmetry assumption on the evolving symbol field. -/
def reflectAcrossColumnZero : Event → Event
  | ((x,y),d) => ((-x,y), match d with
    | .east => .west | .west => .east | .north => .north | .south => .south)

/-- A reflected pair of lap words cancels its raw column-zero traffic exactly. -/
theorem reflected_column_zero (t : List Event) :
    net (.horizontal,0) (t.map reflectAcrossColumnZero) = -net (.horizontal,0) t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨⟨x,y⟩,d⟩ := e
    have eq : -x = 0 ↔ x = 0 := by omega
    cases d <;> by_cases h : x = 0 <;>
      simp [net,axisKey,directionSign,reflectAcrossColumnZero,eq,h,Function.comp_def] at ih ⊢ <;> omega

private def coord : Axis → Cell → Int
  | .horizontal, c => c.1
  | .vertical, c => c.2

private def forward : Axis → Side
  | .horizontal => .east
  | .vertical => .north

/-- Number of east/north crossings from coordinate z to z+1. -/
def crossings (axis : Axis) (z : Int) (t : List Event) : Nat :=
  t.countP (fun (c,d) => coord axis c == z && d == forward axis)

private def mark (k : LineKey) (c : Cell) : Int := if coord k.1 c ≥ k.2 then 1 else 0

/-- The change in one-way crossing counts between the cuts bordering a line. -/
def gradient (k : LineKey) (t : List Event) : Int :=
  (crossings k.1 k.2 t : Int) - (crossings k.1 (k.2-1) t : Int)

/-- Net endpoint transport across the cut immediately before a line. -/
def endpoint (k : LineKey) (start finish : Cell) : Int := mark k finish - mark k start

private theorem one_step (k : LineKey) (c : Cell) (d : Side) :
    (if axisKey (c,d) = k then directionSign d else 0) =
      gradient k [(c,d)] + endpoint k c (neighbour c d) := by
  obtain ⟨axis,z⟩ := k
  cases axis <;> cases d <;>
    simp [gradient,crossings,endpoint,mark,axisKey,directionSign,coord,forward,neighbour,
      List.countP_cons,ge_iff_le] <;> (repeat' split) <;> omega

/-- On a closed walk the two directions across a cut have equal counts.
For open intervals the only correction records the sides of the two endpoints. -/
theorem trace_net (σ : SymbolField) (a n : Nat) (k : LineKey) :
    net k (trace σ a n) = gradient k (trace σ a n) +
      endpoint k (W σ a).cell (W σ (a+n)).cell := by
  induction n generalizing a with
  | zero => simp [trace,net,gradient,crossings,endpoint]
  | succ n ih =>
    let c := (W σ a).cell
    let d := exitSide (W σ a)
    let t := trace σ (a+1) n
    have step := one_step k c d
    have tail := ih (a+1)
    have move : (W σ (a+1)).cell = neighbour c d := rfl
    rw [show a+1+n = a+(n+1) by omega, move] at tail
    have add (axis : Axis) (z : Int) :
        crossings axis z ((c,d)::t) = crossings axis z [(c,d)] + crossings axis z t := by
      simp [crossings,List.countP_cons,Nat.add_comm]
    rw [trace]
    change (if axisKey (c,d) = k then directionSign d else 0) + net k t =
      gradient k ((c,d)::t) + endpoint k c (W σ (a+(n+1))).cell
    change net k t = gradient k t + endpoint k (neighbour c d) _ at tail
    simp only [gradient,endpoint,add,Int.natCast_add] at step tail ⊢
    omega

/-- At most two unmatched exits at each site, with their original signs. -/
def tailEvents (L : List Cell) (t : List Event) : List Event :=
  L.flatMap (fun c => (unmatchedExits (exits c t)).map (c,·))

private theorem tail_length (xs : List Side) : (unmatchedExits xs).length = unpaired xs := by
  match xs with
  | _ :: _ :: _ :: _ :: rest => exact tail_length rest
  | [_,_,_] | [_,_] | [_] | [] => rfl

private theorem tail_size (L : List Cell) (t : List Event) :
    (tailEvents L t).length = unmatched L t := by
  induction L with
  | nil => rfl
  | cons p ps ih => simp [tailEvents,unmatched,tail_length] at ih ⊢

private theorem partition (L : List Cell) (t : List Event) (k : LineKey)
    (nd : L.Nodup) (stays : ∀ e ∈ t, e.1 ∈ L) :
    net k (failedEvents L t) + net k (tailEvents L t) = net k t := by
  let f := fun (c : Cell) (d : Side) => if axisKey (c,d) = k then directionSign d else 0
  have group (K : List Cell) :
      net k (failedEvents K t) + net k (tailEvents K t) =
        (K.map (fun c => ((exits c t).map (f c)).sum)).sum := by
    induction K with
    | nil => rfl
    | cons p ps ih =>
      have h := failed_net_add_unmatched k p (exits p t)
      simp [net,failedEvents,tailEvents,f,Function.comp_def] at h ih ⊢
      omega
  exact (group L).trans (sum_by_site f L t nd stays).symm

/-- Twice the signed pair surplus on one physical line. -/
theorem failed_net_eq (σ : SymbolField) (a n : Nat) (L : List Cell) (k : LineKey)
    (nd : L.Nodup) (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) :
    let t := trace σ a n
    net k (failedEvents L t) = gradient k t + endpoint k (W σ a).cell (W σ (a+n)).cell -
      net k (tailEvents L t) := by
  have part := partition L _ k nd (trace_stays σ a n L inside)
  rw [trace_net] at part
  dsimp only
  omega

/-- Positive completed pairs minus negative completed pairs, in pairs. -/
def linePairNet (k : LineKey) (L : List Cell) (t : List Event) : Int :=
  let scores := lineScores k (completionOrder L t)
  (scores.count 2 : Int) - (scores.count (-2) : Int)

/-- P in pair units, summing absolute surpluses after cancellation on each line. -/
def signedPairs (L : List Cell) (t : List Event) : Nat :=
  (((failedEvents L t).map axisKey).eraseDups.map (fun k => (linePairNet k L t).natAbs)).sum

theorem twice_line_pairs (σ : SymbolField) (a n : Nat) (L : List Cell) (k : LineKey) :
    let t := trace σ a n
    2 * linePairNet k L t = net k (failedEvents L t) := by
  dsimp only
  rw [← completion_score_sum]
  have h := (signed_score_counts _ (lineScores_units σ a n L k)).2
  dsimp only [linePairNet]
  omega

theorem twice_signed_pairs (σ : SymbolField) (a n : Nat) (L : List Cell) :
    let t := trace σ a n
    2 * signedPairs L t = variation (failedEvents L t) := by
  dsimp only [signedPairs,variation]
  induction ((failedEvents L (trace σ a n)).map axisKey).eraseDups with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← twice_line_pairs σ a n L k,Int.natAbs_mul,show (2 : Int).natAbs = 2 by rfl]
    omega

/-- All occupied column and row coordinates, including lines with zero failures. -/
def footprintLines (L : List Cell) : List LineKey :=
  ((L.map (fun c => (Axis.horizontal,c.1))) ++ L.map (fun c => (Axis.vertical,c.2))).eraseDups

private theorem covers (L : List Cell) (t : List Event) (e : Event) (he : e ∈ failedEvents L t) :
    axisKey e ∈ footprintLines L := by
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp he
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
  apply List.mem_eraseDups.mpr
  cases d <;> simp only [axisKey,List.mem_append] <;>
    first | exact Or.inl (List.mem_map.mpr ⟨c,hc,rfl⟩) | exact Or.inr (List.mem_map.mpr ⟨c,hc,rfl⟩)

private theorem abs_on_cover (K : List LineKey) (t : List Event) (nd : K.Nodup)
    (cover : ∀ e ∈ t, axisKey e ∈ K) :
    variation t = (K.map (fun k => (net k t).natAbs)).sum := by
  let keys := (t.map axisKey).eraseDups
  let used := fun (k : LineKey) => keys.contains k
  have perm : keys.Perm (K.filter used) := by
    apply (List.perm_ext_iff_of_nodup (distinct_keys _) (nd.filter _)).mpr
    intro k
    simp only [List.mem_filter,used,List.contains_iff_mem]
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp h)
      exact ⟨cover e he,h⟩
    · exact And.right
  have zero (k : LineKey) (h : used k = false) : net k t = 0 := by
    have absent : k ∉ (t.map axisKey) := by simpa [used,keys] using h
    have allZero : t.map (fun e => if axisKey e = k then directionSign e.2 else 0) =
        t.map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro e he
      have ne : axisKey e ≠ k := fun eq => absent (List.mem_map.mpr ⟨e,he,eq⟩)
      simp [ne]
    simp [net,allZero,List.map_const',List.sum_replicate_int]
  have pad (xs : List LineKey) :
      ((xs.filter used).map (fun k => (net k t).natAbs)).sum = (xs.map (fun k => (net k t).natAbs)).sum := by
    induction xs with
    | nil => rfl
    | cons k ks ih => cases h : used k <;> simp [h,ih,zero]
  exact ((perm.map (fun k => (net k t).natAbs)).sum_nat).trans (pad K)

/-- Sum of absolute values over both families of footprint lines. -/
def lineVariation (L : List Cell) (f : LineKey → Int) : Nat :=
  ((footprintLines L).map (fun k => (f k).natAbs)).sum

/-- Exact total surplus on any physical interval, using cuts and unmatched
tails alone. Endpoints on the same cell give zero endpoint transport. -/
theorem total_surplus_eq (σ : SymbolField) (a n : Nat) (L : List Cell)
    (nd : L.Nodup) (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) :
    let t := trace σ a n
    variation (failedEvents L t) = lineVariation L (fun k =>
      gradient k t + endpoint k (W σ a).cell (W σ (a+n)).cell - net k (tailEvents L t)) := by
  dsimp only
  rw [abs_on_cover (footprintLines L) _ (distinct_keys _) (covers L _)]
  simp only [lineVariation,failed_net_eq σ a n L _ nd inside]

/-- Shared units of raw and tail traffic that disappear on subtraction. -/
def overlap (g u : Int) : Nat :=
  if (0 ≤ g ∧ 0 ≤ u) ∨ (g ≤ 0 ∧ u ≤ 0) then min g.natAbs u.natAbs else 0

private theorem abs_sub (g u : Int) :
    (g-u).natAbs + 2 * overlap g u = g.natAbs + u.natAbs := by
  unfold overlap
  split <;> omega

/-- Exact closed-walk budget including credit for same-sign tail traffic.
The three quantities on the right or credited on the left can be computed
without constructing failed pairs. -/
theorem closed_surplus_balance (σ : SymbolField) (a n : Nat) (L : List Cell)
    (nd : L.Nodup) (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (closed : (W σ (a+n)).cell = (W σ a).cell) :
    let t := trace σ a n
    let g := fun k => gradient k t
    let u := fun k => net k (tailEvents L t)
    variation (failedEvents L t) + 2 * ((footprintLines L).map (fun k => overlap (g k) (u k))).sum =
      lineVariation L g + lineVariation L u := by
  have h := total_surplus_eq σ a n L nd inside
  simp only [closed,endpoint,Int.sub_self,Int.add_zero] at h
  dsimp only
  rw [h]
  unfold lineVariation
  induction footprintLines L with
  | nil => simp
  | cons k ks ih =>
    have := abs_sub (gradient k (trace σ a n)) (net k (tailEvents L (trace σ a n)))
    simp only [List.map_cons,List.sum_cons] at *
    omega

/-- A cut profile of total variation at most 2m suffices for the 2m
pair bound on a closed interval. Each site supplies at most two tail exits. -/
theorem signed_bound_of_cut_variation (σ : SymbolField) (a n : Nat) (L : List Cell)
    (nd : L.Nodup) (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (closed : (W σ (a+n)).cell = (W σ a).cell)
    (cuts : lineVariation L (fun k => gradient k (trace σ a n)) ≤ 2*L.length) :
    variation (failedEvents L (trace σ a n)) ≤ 4*L.length := by
  have h := closed_surplus_balance σ a n L nd inside closed
  have tail := total_net_le (footprintLines L) (distinct_keys _) (tailEvents L (trace σ a n))
  rw [tail_size] at tail
  change lineVariation L _ ≤ _ at tail
  have := unmatched_le L (trace σ a n)
  dsimp only at h
  omega

/-- Smallest and largest raw line net among all prefixes, including the empty prefix. -/
def prefixExtrema (k : LineKey) : List Event → Int × Int
  | [] => (0,0)
  | e :: rest =>
    let (low,high) := prefixExtrema k rest
    let step := net k [e]
    (min 0 (step+low), max 0 (step+high))

private theorem prefix_between (k : LineKey) (pre rest : List Event) :
    (prefixExtrema k (pre ++ rest)).1 ≤ net k pre ∧
      net k pre ≤ (prefixExtrema k (pre ++ rest)).2 := by
  induction pre with
  | nil =>
    cases rest <;> simp [prefixExtrema,net] <;> omega
  | cons e pre ih =>
    simp only [List.cons_append,prefixExtrema]
    change min 0 (net k [e] + _) ≤ net k (e::pre) ∧ net k (e::pre) ≤ max 0 (net k [e] + _)
    have add : net k (e::pre) = net k [e] + net k pre := by simp [net]
    rw [add]
    omega

def prefixRange (k : LineKey) (t : List Event) : Nat :=
  let bounds := prefixExtrema k t
  (bounds.2-bounds.1).natAbs

/-- Any subinterval raw net is a difference of two prefix values. -/
theorem slice_net_le_range (k : LineKey) (pre mid post : List Event) :
    (net k mid).natAbs ≤ prefixRange k (pre ++ mid ++ post) := by
  have start := prefix_between k pre (mid ++ post)
  have finish := prefix_between k (pre ++ mid) post
  rw [← List.append_assoc] at start
  have add : net k (pre ++ mid) = net k pre + net k mid := by simp [net]
  rw [add] at finish
  dsimp only [prefixRange]
  omega

private theorem unmatched_on_cover (L S : List Cell) (t : List Event) (nd : L.Nodup)
    (cover : ∀ e ∈ t, e.1 ∈ S) : unmatched L t ≤ 2*S.length := by
  have empty (c : Cell) (outside : c ∉ S) : exits c t = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨p,d⟩ he
    have ne : p ≠ c := fun h => outside (h ▸ cover (p,d) he)
    simp [ne]
  have filter (K : List Cell) : unmatched K t = unmatched (K.filter S.contains) t := by
    induction K with
    | nil => rfl
    | cons c cs ih =>
      by_cases h : c ∈ S <;> simp [unmatched,h,empty,unpaired] at ih ⊢ <;> exact ih
  rw [filter L]
  have size := List.Nodup.length_le_of_subset (l₂ := S) (nd.filter S.contains)
    (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)
  have := unmatched_le (L.filter S.contains) t
  omega

/-- A single set of prefix ranges bounds the paired surplus on every slice,
with fresh local pairing at each slice opening. L is the footprint on which
failures are counted. S can be any cover of the slice departures, including
the generally smaller set of cells touched in the entire enclosing gap. -/
theorem subinterval_surplus_bound (L S : List Cell) (pre mid post : List Event)
    (nd : L.Nodup) (stays : ∀ e ∈ mid, e.1 ∈ L) (touched : ∀ e ∈ mid, e.1 ∈ S) :
    variation (failedEvents L mid) ≤
      ((footprintLines L).map (fun k => prefixRange k (pre ++ mid ++ post))).sum + 2*S.length := by
  let whole := pre ++ mid ++ post
  let tails := tailEvents L mid
  have one (k : LineKey) : (net k (failedEvents L mid)).natAbs ≤
      prefixRange k whole + (net k tails).natAbs := by
    have h := partition L mid k nd stays
    have eq : net k (failedEvents L mid) = net k mid - net k tails := by dsimp [tails]; omega
    rw [eq]
    exact Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add_right (slice_net_le_range k pre mid post) _)
  have sum (K : List LineKey) : (K.map (fun k => (net k (failedEvents L mid)).natAbs)).sum ≤
      (K.map (fun k => prefixRange k whole)).sum + (K.map (fun k => (net k tails).natAbs)).sum := by
    induction K with
    | nil => simp
    | cons k ks ih => have := one k; simp only [List.map_cons,List.sum_cons]; omega
  rw [abs_on_cover (footprintLines L) _ (distinct_keys _) (covers L mid)]
  have small := total_net_le (footprintLines L) (distinct_keys _) tails
  change _ ≤ (tailEvents L mid).length at small
  rw [tail_size] at small
  exact Nat.le_trans (sum _) (Nat.add_le_add_left (Nat.le_trans small (unmatched_on_cover L S mid nd touched)) _)


/-- Short gaps and all their subintervals can be settled from length alone.
Each failed pair consumes two distinct departures. -/
theorem surplus_le_length (L : List Cell) (t : List Event) (nd : L.Nodup)
    (stays : ∀ e ∈ t, e.1 ∈ L) : variation (failedEvents L t) ≤ t.length := by
  have pair (a b : Side) : (failedPair a b).length ≤ 2 := by
    unfold failedPair
    split <;> simp
  let rec localSize (xs : List Side) : (failedExits xs).length ≤ xs.length := by
    match xs with
    | a :: b :: c :: d :: rest =>
      have := localSize rest
      have := pair a c
      have := pair b d
      simp only [failedExits,List.length_append,List.length_cons]; omega
    | [a,b,c] => simpa [failedExits] using Nat.le_trans (pair a c) (by decide : 2 ≤ 3)
    | [_,_] | [_] | [] => simp [failedExits]
  have grouped (K : List Cell) : (failedEvents K t).length ≤ (K.map (fun c => (exits c t).length)).sum := by
    induction K with
    | nil => exact Nat.le_refl 0
    | cons c cs ih =>
      have := localSize (exits c t)
      simp only [failedEvents,List.flatMap_cons,List.length_append,List.length_map,
        List.map_cons,List.sum_cons] at ih ⊢
      omega
  have count := sum_by_site (fun _ _ => (1 : Int)) L t nd stays
  simp [List.map_const',List.sum_replicate_int] at count
  have castSum (K : List Cell) : ((K.map (fun c => (exits c t).length)).sum : Int) =
      (K.map (fun c => ((exits c t).length : Int))).sum := by
    induction K with
    | nil => rfl
    | cons c cs ih => simp [ih]
  rw [← castSum] at count
  have h := total_net_le ((failedEvents L t).map axisKey).eraseDups (distinct_keys _) (failedEvents L t)
  apply Nat.le_trans h
  have := grouped L
  omega

theorem trace_append (σ : SymbolField) (a i j : Nat) :
    trace σ a (i+j) = trace σ a i ++ trace σ (a+i) j := by
  induction i generalizing a with
  | zero => simp [trace]
  | succ i ih =>
    rw [Nat.succ_add,trace,trace,ih]
    simp [Nat.add_assoc,Nat.add_comm 1 i]

/-- Raw prefix excursions plus the touched-site count give one certificate
for every physical subinterval, allowing arbitrary head positions at its ends. -/
theorem physical_subinterval_bound (σ : SymbolField) (a pre mid post : Nat) (L S : List Cell)
    (nd : L.Nodup) (inside : ∀ j < mid, (W σ (a+pre+j)).cell ∈ L)
    (touched : ∀ j < mid, (W σ (a+pre+j)).cell ∈ S) :
    variation (failedEvents L (trace σ (a+pre) mid)) ≤
      ((footprintLines L).map (fun k => prefixRange k (trace σ a (pre+mid+post)))).sum + 2*S.length := by
  rw [trace_append σ a (pre+mid) post, trace_append σ a pre mid]
  exact subinterval_surplus_bound L S _ _ _ nd (trace_stays σ _ _ _ inside) (trace_stays σ _ _ _ touched)

/-- Direct bound in pair units. The whole gap supplies one set of prefix
ranges. A slice may start or finish inside a lap or a local quartet. -/
theorem signed_pairs_le_sites_add_half_range (σ : SymbolField) (a pre mid post : Nat) (L S : List Cell)
    (nd : L.Nodup) (inside : ∀ j < mid, (W σ (a+pre+j)).cell ∈ L)
    (touched : ∀ j < mid, (W σ (a+pre+j)).cell ∈ S) :
    signedPairs L (trace σ (a+pre) mid) ≤ S.length +
      ((footprintLines L).map (fun k => prefixRange k (trace σ a (pre+mid+post)))).sum / 2 := by
  have h := physical_subinterval_bound σ a pre mid post L S nd inside touched
  rw [← twice_signed_pairs] at h
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus
