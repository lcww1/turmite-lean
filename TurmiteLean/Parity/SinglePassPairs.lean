import TurmiteLean.Parity.LapBias

/-! Pair consecutive reads at a cell in their actual LLRR blocks, starting
at phase 0 or 2. A leading phase 1 or 3 is left over from before the gap.
The score counts a reinforcing pair at its second departure. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges

/-- All exits at a site have the same axis. Opposite signs cancel, and
matching signs contribute one signed pair. -/
def pairScore : List Side → Int
  | a :: b :: rest =>
    (if directionSign a = directionSign b then directionSign a else 0) + pairScore rest
  | _ => 0

def completed (start : Symbol) (xs : List Side) :=
  pairScore (if parity start = 0 then xs else xs.drop 1)

/-- Only the trailing read, if present, is left over after full pairs. -/
private theorem trailing (xs : List Side) :
    ((xs.map directionSign).sum - 2 * pairScore xs).natAbs ≤ 1 := by
  match xs with
  | [] => decide
  | [a] => cases a <;> decide
  | a :: b :: rest =>
    have balance : directionSign a + directionSign b =
        2 * (if directionSign a = directionSign b then directionSign a else 0) := by
      cases a <;> cases b <;> decide
    have := trailing rest
    rw [pairScore,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    omega

/-- The leading orphan supplies a fixed centre for all prefixes, including
the empty prefix before the orphan has been seen. -/
private def centre (start : Symbol) (xs : List Side) : Int :=
  if parity start = 0 then 0 else (xs.head?.map directionSign).getD 0

private theorem residual (start : Symbol) (xs ys : List Side) :
    ((xs.map directionSign).sum - 2 * completed start xs - centre start (xs++ys)).natAbs ≤ 1 := by
  by_cases even : parity start = 0
  · simpa [completed,centre,even] using trailing xs
  cases xs with
  | nil =>
    cases ys with
    | nil => simp [centre,completed,pairScore]
    | cons a ys => cases a <;> simp [centre,completed,pairScore,even,directionSign]
  | cons a xs =>
    have := trailing xs
    simp [completed,centre,even]
    omega

/-- Signed completed pairs, aggregated on one departure line. -/
def completedLine (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :=
  ((S.filter (fun c => siteLine c == k)).map (fun c => completed (start c) (exits c t))).sum

private def initialOffset (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :=
  ((S.filter (fun c => siteLine c == k)).map (fun c => centre (start c) (exits c t))).sum

private theorem by_line (σ : SymbolField) (a n : Nat) (S : List Cell) (k : LineKey)
    (nd : S.Nodup) (pre rest : List Event) (eq : pre++rest = trace σ a n)
    (inside : ∀ e ∈ trace σ a n, e.1 ∈ S) :
    net k pre = ((S.filter (fun c => siteLine c == k)).map
      (fun c => ((exits c pre).map directionSign).sum)).sum := by
  let f := fun (c : Cell) (d : Side) => if siteLine c = k then directionSign d else 0
  have sub (e : Event) (h : e ∈ pre) : e ∈ trace σ a n := eq ▸ List.mem_append_left rest h
  have changeKey : net k pre = (pre.map (fun e => f e.1 e.2)).sum := by
    unfold net
    congr 1
    apply List.map_congr_left
    intro e he
    simp [f,physical_key σ a n e (sub e he)]
  rw [changeKey,sum_by_site f S pre nd (fun e h => inside e (sub e h))]
  clear inside nd
  induction S with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : siteLine c = k
    · simp [f,h] at ih ⊢
      exact ih
    · simp [f,h,List.map_const',List.sum_replicate_int] at ih ⊢
      exact ih

private theorem residual_line (σ : SymbolField) (a n : Nat) (S : List Cell) (k : LineKey)
    (nd : S.Nodup) (pre rest : List Event) (eq : pre++rest = trace σ a n)
    (inside : ∀ e ∈ trace σ a n, e.1 ∈ S) :
    let start := (W σ a).symbols
    (net k pre - 2 * completedLine start S k pre -
      initialOffset start S k (trace σ a n)).natAbs ≤ capacity S k := by
  rw [by_line σ a n S k nd pre rest eq inside,← eq]
  dsimp only [completedLine,initialOffset,capacity]
  induction S.filter (fun c => siteLine c == k) with
  | nil => simp
  | cons c cs ih =>
    have := residual ((W σ a).symbols c) (exits c pre) (exits c rest)
    have add : exits c (pre++rest) = exits c pre ++ exits c rest := by
      simp [exits]
    rw [← add] at this
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Extrema of a statistic on the prefixes of the remaining word, with
`pre` already processed. -/
private def extrema (f : List Event → Int) (pre : List Event) : List Event → Int × Int
  | [] => (f pre, f pre)
  | e :: es =>
    let p := extrema f (pre ++ [e]) es
    (min (f pre) p.1, max (f pre) p.2)

def completionWidth (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :=
  let b := extrema (completedLine start S k) [] t
  (b.2-b.1).natAbs

def completionRange (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  (ks.map (fun k => completionWidth start S k t)).sum

private theorem enclose (k : LineKey) (f : List Event → Int) (offset : Int) (cap : Nat)
    (pre rest : List Event)
    (h : ∀ xs ys, xs++ys = pre++rest → (net k xs - 2*f xs - offset).natAbs ≤ cap) :
    let r := prefixExtrema k rest
    let b := extrema f pre rest
    2*b.1 + offset - cap ≤ net k pre + r.1 ∧ net k pre + r.2 ≤ 2*b.2 + offset + cap := by
  induction rest generalizing pre with
  | nil =>
    have := h pre [] rfl
    simp only [extrema,prefixExtrema]
    omega
  | cons e es ih =>
    have here := h pre (e::es) rfl
    have tail := ih (pre++[e]) (fun xs ys eq => h xs ys (by simpa using eq))
    have eq : net k (pre++[e]) = net k pre + net k [e] := by simp [net]
    rw [eq] at tail
    simp only [extrema,prefixExtrema] at tail ⊢
    omega

/-- The raw line range costs twice the signed completion range plus at most
two units per site. Each line may use its own pair of extremizing times. -/
theorem line_range_le_completions (σ : SymbolField) (a n : Nat) (S : List Cell) (k : LineKey)
    (nd : S.Nodup) (inside : ∀ e ∈ trace σ a n, e.1 ∈ S) :
    prefixRange k (trace σ a n) ≤
      2*completionWidth (W σ a).symbols S k (trace σ a n) + 2*capacity S k := by
  let t := trace σ a n
  have h := enclose k (completedLine (W σ a).symbols S k)
    (initialOffset (W σ a).symbols S k t) (capacity S k) [] t
    (fun xs ys eq => residual_line σ a n S k nd xs ys eq inside)
  have zero : (prefixExtrema k t).1 ≤ 0 ∧ 0 ≤ (prefixExtrema k t).2 := by
    cases t <;> simp [prefixExtrema] <;> omega
  dsimp only [prefixRange,completionWidth,t] at *
  omega

/-- Physical ranges are bounded by phase-aligned reinforcing pairs and the
number of touched cells. No bound on the number of laps is required. -/
theorem range_le_completions (σ : SymbolField) (a n : Nat) (S : List Cell) (ks : List LineKey)
    (nd : S.Nodup) (keys : ks.Nodup) (inside : ∀ e ∈ trace σ a n, e.1 ∈ S) :
    totalRange ks (trace σ a n) ≤
      2*completionRange (W σ a).symbols S ks (trace σ a n) + 2*S.length := by
  have sum (K : List LineKey) : totalRange K (trace σ a n) ≤
      2*completionRange (W σ a).symbols S K (trace σ a n) + 2*(K.map (capacity S)).sum := by
    induction K with
    | nil => simp [totalRange,completionRange]
    | cons k ks ih =>
      have := line_range_le_completions σ a n S k nd inside
      simp only [totalRange,completionRange,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have := sum ks
  have := capacity_total S ks keys
  omega

/-- It suffices to bound the signed range of the reinforcing completions by
twice the untouched area. The span is evaluated on actual physical prefixes. -/
theorem area_budget_of_completions (σ : SymbolField) (a n : Nat) (L : List Cell)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) :
    let t := trace σ a n
    let S := (t.map Prod.fst).eraseDups
    let ks := footprintLines L
    completionRange (W σ a).symbols S ks t ≤ 2*(L.length-S.length) →
      S.length + totalRange ks t / 2 ≤ 2*L.length := by
  let t := trace σ a n
  let S := (t.map Prod.fst).eraseDups
  have mem (e : Event) (h : e ∈ t) : e.1 ∈ S := by
    simp only [S,List.mem_eraseDups]
    exact List.mem_map.mpr ⟨e,h,rfl⟩
  have sub : S ⊆ L := by
    intro c h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp h)
    exact trace_stays σ a n L inside e he
  have size : S.length ≤ L.length := (distinct_keys _).length_le_of_subset sub
  have bound := range_le_completions σ a n S (footprintLines L) (distinct_keys _) (distinct_keys _) mem
  dsimp only [S,t] at *
  omega

/-! A reinforcing pair requires the same incoming edge twice. When the
next aligned pair reinforces in the same direction, the predecessor switches. -/
private theorem phase_after (σ : SymbolField) (c : Cell) (a b : Nat)
    (ha : (W σ a).cell = c) (ab : a < b)
    (next : ∀ t, a < t → t < b → (W σ t).cell ≠ c) :
    (W σ b).symbols c = (W σ a).symbols c + 1 := by
  have gap := W_symbols_of_no_departure σ (a+1) (b-(a+1)) c
    (fun j hj => next _ (by omega) (by omega))
  rw [Nat.add_sub_of_le ab] at gap
  rw [gap]
  change (if c = (W σ a).cell then _ else _) = _
  rw [ite_eq_left ha.symm]
  rfl

/-- On an aligned pair with odd lap separation the two predecessors are
the very same neighbouring cell. Both times are positive here. -/
theorem reinforcing_predecessors (σ : SymbolField) (hb : BlockAligned σ) (a b : Nat)
    (lt : a+1 < b+1) (same : (W σ (b+1)).cell = (W σ (a+1)).cell)
    (next : ∀ t, a+1 < t → t < b+1 → (W σ t).cell ≠ (W σ (a+1)).cell)
    (phase : parity ((W σ (a+1)).symbols (W σ (a+1)).cell) = 0)
    (odd : lapIndex σ hb (a+1) % 2 ≠ lapIndex σ hb (b+1) % 2) :
    (W σ b).cell = (W σ a).cell := by
  have exits := aligned_pair_law σ hb _ _ lt same next phase
  rw [ite_eq_right odd] at exits
  have keep (s : Symbol) (h : parity s = 0) : rotorOf (s+1) = rotorOf s := by
    revert s; decide
  have inj (r : Rotor) (u v : Side) : turn r u = turn r v → u = v := by
    cases r <;> cases u <;> cases v <;> decide
  unfold exitSide at exits
  rw [same,phase_after σ _ _ _ rfl lt next,keep _ phase] at exits
  rw [W_pred_cell σ b,W_pred_cell σ a,same,inj _ _ _ exits]

/-- Successive aligned pairs cannot keep sending the ant in one direction
from the same predecessor. The rotor changes after exactly two reads. -/
theorem repeated_direction_switches_entry (σ : SymbolField) (a b c : Nat)
    (ab : a < b) (bc : b < c)
    (sameB : (W σ b).cell = (W σ a).cell) (sameC : (W σ c).cell = (W σ a).cell)
    (nextB : ∀ t, a < t → t < b → (W σ t).cell ≠ (W σ a).cell)
    (nextC : ∀ t, b < t → t < c → (W σ t).cell ≠ (W σ a).cell)
    (repeatDir : exitSide (W σ c) = exitSide (W σ a)) :
    (W σ c).heading = (W σ a).heading.opposite := by
  have flip (s : Symbol) (u v : Side) :
      turn (rotorOf (s+1+1)) u = turn (rotorOf s) v → u = v.opposite := by
    cases u <;> cases v <;> revert s <;> decide
  unfold exitSide at repeatDir
  rw [sameC,phase_after σ _ _ _ sameB bc nextC,phase_after σ _ _ _ rfl ab nextB] at repeatDir
  exact flip _ _ _ repeatDir

/-- The new certificate controls the original signed pair surplus on every
subinterval. Local quartet slots may be reset at the subinterval opening. -/
theorem signed_pairs_of_completions (σ : SymbolField) (a pre mid post : Nat) (L : List Cell)
    (nd : L.Nodup) (inside : ∀ j < pre+mid+post, (W σ (a+j)).cell ∈ L) :
    let t := trace σ a (pre+mid+post)
    let S := (t.map Prod.fst).eraseDups
    completionRange (W σ a).symbols S (footprintLines L) t ≤ 2*(L.length-S.length) →
      signedPairs L (trace σ (a+pre) mid) ≤ 2*L.length := by
  let n := pre+mid+post
  let S := ((trace σ a n).map Prod.fst).eraseDups
  have sub (j : Nat) (hj : j < mid) : (W σ (a+pre+j)).cell ∈ S := by
    have pos : pre+j < n := by unfold n; omega
    have idx : pre+j < (trace σ a n).length := by rw [trace_length]; exact pos
    have atj := VisitOrder.trace_at σ a n (pre+j) _ (List.getElem?_eq_getElem idx)
    apply List.mem_eraseDups.mpr
    refine List.mem_map.mpr ⟨_,List.getElem_mem idx,?_⟩
    rw [← atj,Nat.add_assoc]
  dsimp only
  intro h
  exact Nat.le_trans (signed_pairs_le_sites_add_half_range σ a pre mid post L S nd
    (fun j hj => by rw [Nat.add_assoc]; exact inside (pre+j) (by omega)) sub)
    (area_budget_of_completions σ a n L inside h)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges
