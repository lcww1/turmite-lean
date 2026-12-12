import TurmiteLean.Parity.SinglePassPairs

/-! Spatial cancellation for the signed scores of completed LLRR pairs.
Every group uses the same clock. Splitting a line lets the groups choose
their extremizing times independently. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges

private theorem here_bounds (f : List Event → Int) (pre t : List Event) :
    (extrema f pre t).1 ≤ f pre ∧ f pre ≤ (extrema f pre t).2 := by
  cases t <;> simp [extrema] <;> omega

theorem prefix_extrema_attained (f : List Event → Int) (pre t : List Event) :
    (∃ u v, u ++ v = t ∧ f (pre ++ u) = (extrema f pre t).1) ∧
    (∃ u v, u ++ v = t ∧ f (pre ++ u) = (extrema f pre t).2) := by
  induction t generalizing pre with
  | nil => simp [extrema]
  | cons e es ih =>
    obtain ⟨⟨a,b,ab,lo⟩,⟨c,d,cd,hi⟩⟩ := ih (pre ++ [e])
    simp only [extrema]
    constructor
    · rcases Int.le_total (f pre) (extrema f (pre ++ [e]) es).1 with h|h
      · exact ⟨[],e::es,rfl,by simp [Int.min_eq_left h]⟩
      · exact ⟨e::a,b,by simp [ab],by simpa [Int.min_eq_right h] using lo⟩
    · rcases Int.le_total (f pre) (extrema f (pre ++ [e]) es).2 with h|h
      · exact ⟨e::c,d,by simp [cd],by simpa [Int.max_eq_right h] using hi⟩
      · exact ⟨[],e::es,rfl,by simp [Int.max_eq_left h]⟩

theorem prefix_extrema_bounds (f : List Event → Int) (pre u v : List Event) :
    (extrema f pre (u++v)).1 ≤ f (pre++u) ∧
      f (pre++u) ≤ (extrema f pre (u++v)).2 := by
  induction u generalizing pre with
  | nil => simpa using here_bounds f pre v
  | cons e es ih =>
    have := ih (pre++[e])
    simp only [List.cons_append,extrema,List.append_assoc,List.nil_append] at this ⊢
    omega

private theorem line_append (start : SymbolField) (A B : List Cell) (k : LineKey) (t : List Event) :
    completedLine start (A++B) k t = completedLine start A k t + completedLine start B k t := by
  simp [completedLine,List.sum_append]

/-- At a common high prefix and a common low prefix, each child gives up
some of its own range. The two nonnegative losses account for *all* the
saving. The prefixes need not be ordered in time. -/
theorem merge_saving (start : SymbolField) (A B : List Cell) (k : LineKey) (t : List Event) :
    ∃ hi lo : List Event, (∃ v, hi++v = t) ∧ (∃ v, lo++v = t) ∧
      let loss (G : List Cell) := (completionWidth start G k t : Int) -
        (completedLine start G k hi - completedLine start G k lo)
      0 ≤ loss A ∧ 0 ≤ loss B ∧
      (completionWidth start (A++B) k t : Int) + loss A + loss B =
        (completionWidth start A k t : Int) + completionWidth start B k t := by
  obtain ⟨⟨l,u,lu,low⟩,⟨h,v,hv,high⟩⟩ := prefix_extrema_attained (completedLine start (A++B) k) [] t
  refine ⟨h,l,⟨v,hv⟩,⟨u,lu⟩,?_⟩
  have cover (G : List Cell) : completedLine start G k h - completedLine start G k l ≤
      (completionWidth start G k t : Int) := by
    have top := (prefix_extrema_bounds (completedLine start G k) [] h v).2
    have bottom := (prefix_extrema_bounds (completedLine start G k) [] l u).1
    rw [hv,List.nil_append] at top
    rw [lu,List.nil_append] at bottom
    dsimp only [completionWidth]
    omega
  have box := here_bounds (completedLine start (A++B) k) [] t
  rw [List.nil_append,line_append] at low high
  have := cover A
  have := cover B
  dsimp only [completionWidth] at *
  omega

/-- How much of the saving is due to opposite signed changes, and how much
is due to the two groups reaching their own extrema at different times?
Any choice of joint extremizers works, including the first such prefixes. -/
theorem merge_components (start : SymbolField) (A B : List Cell) (k : LineKey)
    (t hi lo : List Event) (high : ∃ v, hi++v = t) (low : ∃ v, lo++v = t)
    (joint : completedLine start (A++B) k hi - completedLine start (A++B) k lo =
      (completionWidth start (A++B) k t : Int)) :
    let change (G : List Cell) := completedLine start G k hi - completedLine start G k lo
    let w := completionWidth start (A++B) k t
    let separate := completionWidth start A k t + completionWidth start B k t
    let together := (change A).natAbs + (change B).natAbs
    w ≤ together ∧ together ≤ separate ∧
      w + (together - w) + (separate - together) = separate := by
  obtain ⟨u,hu⟩ := high
  obtain ⟨v,lv⟩ := low
  have le (G : List Cell) :
      (completedLine start G k hi - completedLine start G k lo).natAbs ≤
        completionWidth start G k t := by
    have top := prefix_extrema_bounds (completedLine start G k) [] hi u
    have bottom := prefix_extrema_bounds (completedLine start G k) [] lo v
    rw [hu,List.nil_append] at top
    rw [lv,List.nil_append] at bottom
    dsimp only [completionWidth]
    omega
  have left := le A
  have right := le B
  rw [line_append,line_append] at joint
  dsimp only
  omega

theorem completedLine_perm (start : SymbolField) (k : LineKey) (t : List Event)
    {A B : List Cell} (h : A.Perm B) :
    completedLine start A k t = completedLine start B k t := by
  suffices aux : ∀ {X Y : List Int}, X.Perm Y → X.sum = Y.sum from
    aux ((h.filter (fun c => siteLine c == k)).map _)
  intro X Y p
  induction p with
  | nil => rfl
  | cons c _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem empty_width (start : SymbolField) (k : LineKey) (t : List Event) :
    completionWidth start [] k t = 0 := by
  have aux (pre : List Event) : extrema (completedLine start [] k) pre t = (0,0) := by
    induction t generalizing pre with
    | nil => rfl
    | cons e es ih => rw [extrema,ih]; rfl
  simp [completionWidth,aux]

theorem width_le_groups (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event)
    (groups : List (List Cell)) (partition : groups.flatten.Perm S) :
    completionWidth start S k t ≤ (groups.map (fun G => completionWidth start G k t)).sum := by
  have eq : completedLine start S k = completedLine start groups.flatten k :=
    funext (fun u => completedLine_perm start k u partition.symm)
  have widthEq : completionWidth start S k t = completionWidth start groups.flatten k t := by
    unfold completionWidth
    rw [eq]
  rw [widthEq]
  clear widthEq
  clear eq partition
  induction groups with
  | nil => exact Nat.le_of_eq (empty_width start k t)
  | cons a gs ih =>
    obtain ⟨_,_,_,_,p,q,r⟩ := merge_saving start a gs.flatten k t
    simp only [List.flatten_cons,List.map_cons,List.sum_cons]
    dsimp only at p q r
    omega


/-- Pull out one label at a time. No assumption about the order of S or
about how many of the eligible cells were touched. -/
private def splitBy (label : Cell → Int) (S : List Cell) : List Int → List (List Cell)
  | [] => []
  | i :: is => S.filter (fun c => label c == i) ::
      splitBy label (S.filter (fun c => !(label c == i))) is

private theorem splitBy_perm (label : Cell → Int) (S : List Cell) (is : List Int)
    (cover : ∀ c ∈ S, label c ∈ is) : (splitBy label S is).flatten.Perm S := by
  induction is generalizing S with
  | nil =>
    cases S with
    | nil => exact .refl _
    | cons c cs => exact False.elim (by simpa using cover c (by simp))
  | cons i is ih =>
    let p := fun c => label c == i
    have tail := ih (S.filter (fun c => !p c)) (by
      intro c hc
      obtain ⟨h,ne⟩ := List.mem_filter.mp hc
      have he := cover c h
      simp [p] at ne
      exact (List.mem_cons.mp he).resolve_left ne)
    exact (tail.append_left (S.filter p)).trans (List.filter_append_perm p S)

/-- Consecutive eligible sites on one line are two lattice steps apart.
Signed division rounds down, also to the left of the origin. -/
def slot (c : Cell) : Int := (if oddColour c then c.1 else c.2) / 2

def bandGroups (w : Nat) (shift : Int) (S : List Cell) : List (List Cell) :=
  let label := fun c => (slot c + shift) / (w : Int)
  splitBy label S (S.map label).eraseDups

theorem bandGroups_perm (w : Nat) (shift : Int) (S : List Cell) :
    (bandGroups w shift S).flatten.Perm S := by
  apply splitBy_perm
  intro c hc
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)

/-- Each line can choose a different spatial offset. Sites on other lines
in a given band drop out in completedLine. -/
def bandRange (w : Nat) (shift : LineKey → Int) (start : SymbolField)
    (S : List Cell) (ks : List LineKey) (t : List Event) : Nat :=
  (ks.map fun k => ((bandGroups w (shift k) S).map fun G =>
    completionWidth start G k t).sum).sum

/-- The spatial certificate upper-bounds C for every trace, even across
partial laps. -/
theorem completionRange_le_bands (w : Nat) (shift : LineKey → Int) (start : SymbolField)
    (S : List Cell) (ks : List LineKey) (t : List Event) :
    completionRange start S ks t ≤ bandRange w shift start S ks t := by
  induction ks with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    exact Nat.add_le_add (width_le_groups start S k t _ (bandGroups_perm w (shift k) S)) ih

/-- A successful band test pays for the signed pair budget on every slice. -/
theorem signed_pairs_of_bands (σ : SymbolField) (a pre mid post : Nat) (L : List Cell)
    (nd : L.Nodup) (inside : ∀ j < pre+mid+post, (W σ (a+j)).cell ∈ L)
    (w : Nat) (shift : LineKey → Int) :
    let t := trace σ a (pre+mid+post)
    let S := (t.map Prod.fst).eraseDups
    bandRange w shift (W σ a).symbols S (footprintLines L) t ≤ 2*(L.length-S.length) →
      signedPairs L (trace σ (a+pre) mid) ≤ 2*L.length :=
  fun h => signed_pairs_of_completions σ a pre mid post L nd inside
    (Nat.le_trans (completionRange_le_bands w shift _ _ _ _) h)


/-- A reinforcing pair at positive clocks a+1 and b+1, indexed by the
two supplying departures. -/
structure ReinforcingPair (σ : SymbolField) (hb : BlockAligned σ) (a b : Nat) : Prop where
  before : a+1 < b+1
  same : (W σ (b+1)).cell = (W σ (a+1)).cell
  next : ∀ t, a+1 < t → t < b+1 → (W σ t).cell ≠ (W σ (a+1)).cell
  aligned : parity ((W σ (a+1)).symbols (W σ (a+1)).cell) = 0
  odd : lapIndex σ hb (a+1) % 2 ≠ lapIndex σ hb (b+1) % 2

variable {σ : SymbolField} {hb : BlockAligned σ} {a b c d : Nat}

theorem ReinforcingPair.source (p : ReinforcingPair σ hb a b) :
    (W σ b).cell = (W σ a).cell :=
  reinforcing_predecessors σ hb a b p.before p.same p.next p.aligned p.odd

theorem ReinforcingPair.direction (p : ReinforcingPair σ hb a b) :
    exitSide (W σ (b+1)) = exitSide (W σ (a+1)) := by
  have eq := aligned_pair_law σ hb _ _ p.before p.same p.next p.aligned
  rwa [ite_eq_right p.odd] at eq

private theorem facing (same : (W σ a).cell = (W σ c).cell)
    (diff : (W σ (a+1)).cell ≠ (W σ (c+1)).cell) :
    (W σ (c+1)).heading = (W σ (a+1)).heading.opposite := by
  have u := arrival_W σ a
  have v := arrival_W σ c
  unfold Arrival at u v
  rw [same] at u
  have axis (colour : Bool) (r s : Rotor) (h g : Side)
      (i : entryB colour h.opposite = true) (j : entryB colour g.opposite = true) :
      turn s g = turn r h ∨ turn s g = (turn r h).opposite := by
    cases colour <;> cases r <;> cases s <;> cases h <;> cases g <;> revert i j <;> decide
  have dirs : exitSide (W σ c) = exitSide (W σ a) ∨
      exitSide (W σ c) = (exitSide (W σ a)).opposite := axis _ _ _ _ _ u v
  rcases dirs with h|h
  · apply False.elim
    apply diff
    change neighbour (W σ a).cell (exitSide (W σ a)) =
      neighbour (W σ c).cell (exitSide (W σ c))
    rw [same,h]
  · exact h

/-- Distinct receivers of a shared source occupy consecutive eligible
slots of exactly the same line, also for negative coordinates. -/
theorem shared_source_slots (same : (W σ a).cell = (W σ c).cell)
    (diff : (W σ (a+1)).cell ≠ (W σ (c+1)).cell) :
    let x := (W σ (a+1)).cell
    let y := (W σ (c+1)).cell
    siteLine x = siteLine y ∧ (slot x - slot y).natAbs = 1 := by
  have move (n : Nat) :
      (W σ (n+1)).cell = neighbour (W σ n).cell (W σ (n+1)).heading := rfl
  have entry := arrival_W σ (a+1)
  unfold Arrival at entry
  rw [move a,oddColour_neighbour] at entry
  dsimp only
  rw [move a,move c,facing same diff,← same]
  simp only [siteLine,slot,oddColour_neighbour]
  cases col : oddColour (W σ a).cell <;> cases head : (W σ (a+1)).heading <;>
    simp [col,head,entryB,Side.opposite] at entry <;>
    simp [Side.opposite,neighbour] <;> omega

def readRotor (σ : SymbolField) (n : Nat) : Rotor :=
  rotorOf ((W σ n).symbols (W σ n).cell)

/-- Distinct receivers fed by the same predecessor lie on opposite sides.
Their *completed* signs cancel exactly when their opening rotors agree.
There is no synchrony or adjacency-in-time assumption. -/
theorem shared_source_cancellation (p : ReinforcingPair σ hb a b)
    (q : ReinforcingPair σ hb c d) (same : (W σ a).cell = (W σ c).cell)
    (diff : (W σ (a+1)).cell ≠ (W σ (c+1)).cell) :
    (W σ b).cell = (W σ d).cell ∧
    (directionSign (exitSide (W σ (b+1))) + directionSign (exitSide (W σ (d+1))) = 0 ↔
      readRotor σ (a+1) = readRotor σ (c+1)) := by
  refine ⟨p.source.trans (same.trans q.source.symm),?_⟩
  rw [p.direction,q.direction]
  have table (r s : Rotor) (h : Side) :
      directionSign (turn r h) + directionSign (turn s h.opposite) = 0 ↔ r = s := by
    cases r <;> cases s <;> cases h <;> decide
  unfold exitSide
  rw [facing same diff]
  exact table _ _ _

/-- Two successive reinforcements with the same sign at a receiver draw
twice from *each* neighbour. The new source is the reflection of the old
source in the receiver. -/
theorem repeated_pair_sources (p : ReinforcingPair σ hb a b)
    (q : ReinforcingPair σ hb c d) (bc : b+1 < c+1)
    (same : (W σ (c+1)).cell = (W σ (a+1)).cell)
    (next : ∀ t, b+1 < t → t < c+1 → (W σ t).cell ≠ (W σ (a+1)).cell)
    (repeatDir : exitSide (W σ (d+1)) = exitSide (W σ (b+1))) :
    let x := (W σ (a+1)).cell
    let h := (W σ (a+1)).heading
    (W σ a).cell = neighbour x h.opposite ∧ (W σ b).cell = neighbour x h.opposite ∧
    (W σ c).cell = neighbour x h ∧ (W σ d).cell = neighbour x h := by
  rw [p.direction,q.direction] at repeatDir
  have flip := repeated_direction_switches_entry σ _ _ _ p.before bc p.same same p.next next repeatDir
  have moved := W_pred_cell σ c
  rw [same,flip,Side.opposite_involutive] at moved
  exact ⟨W_pred_cell σ a,p.source.trans (W_pred_cell σ a),moved,q.source.trans moved⟩


/-- Widths of disjoint groups, with independent cuts on each line.
The partition only has to cover the eligible sites of that line. -/
def groupRange (groups : LineKey → List (List Cell)) (start : SymbolField)
    (ks : List LineKey) (t : List Event) : Nat :=
  (ks.map fun k => ((groups k).map fun G => completionWidth start G k t).sum).sum

/-- A group can omit untouched slots. For the adaptive test every group on
one line lies in some interval of w eligible slots. -/
def Fits (w : Nat) (G : List Cell) : Prop :=
  ∃ i : Int, ∀ c ∈ G, i ≤ slot c ∧ slot c < i + (w : Int)

/-- No spacing or size restriction on groups is needed for the inequality.
In particular the last cut can be chosen separately in each subproblem. -/
theorem completionRange_le_groups (groups : LineKey → List (List Cell))
    (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event)
    (partition : ∀ k ∈ ks, (groups k).flatten.Perm (S.filter fun c => siteLine c == k)) :
    completionRange start S ks t ≤ groupRange groups start ks t := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    have single := width_le_groups start _ k t _ (partition k (by simp))
    have filt : completedLine start (S.filter fun c => siteLine c == k) k =
        completedLine start S k := by
      funext u
      simp [completedLine,List.filter_filter]
    have width : completionWidth start (S.filter fun c => siteLine c == k) k t =
        completionWidth start S k t := by
      unfold completionWidth
      rw [filt]
    rw [width] at single
    exact Nat.add_le_add single (ih fun j h => partition j (by simp [h]))

/-- An adaptive certificate for C. A witness can use intervals of different
lengths on the same line, all with a common upper bound w. -/
def SpatialCertificate (w m : Nat) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (t : List Event) : Prop :=
  ∃ groups : LineKey → List (List Cell),
    (∀ k ∈ ks, (groups k).flatten.Perm (S.filter fun c => siteLine c == k)) ∧
    (∀ k ∈ ks, ∀ G ∈ groups k, Fits w G) ∧
    groupRange groups start ks t ≤ 2*(m-S.length)

theorem SpatialCertificate.bound {w m : Nat} {start : SymbolField} {S : List Cell}
    {ks : List LineKey} {t : List Event} (h : SpatialCertificate w m start S ks t) :
    completionRange start S ks t ≤ 2*(m-S.length) := by
  obtain ⟨groups,partition,_,cap⟩ := h
  exact Nat.le_trans (completionRange_le_groups groups start S ks t partition) cap

/-- After three equal turns the ant returns to the supplying cell.
Within a lap it has to leave that cell through its other exit, feeding
the receiver on the far side. -/
theorem three_turns_feed_opposite (σ : SymbolField) (hb : BlockAligned σ) (i j : Nat)
    (room : j+4 < (stageLap σ hb.finiteRotorSupport i).length) :
    let u := returnTime σ hb.finiteRotorSupport i + j
    readRotor σ (u+1) = readRotor σ (u+2) →
    readRotor σ (u+1) = readRotor σ (u+3) →
    (W σ (u+4)).cell = (W σ u).cell ∧
      exitSide (W σ (u+4)) = (exitSide (W σ u)).opposite ∧
      readRotor σ (u+4) ≠ readRotor σ (u+1) := by
  intro u e₂ e₃
  have move (n : Nat) : (W σ (n+1)).cell = neighbour (W σ n).cell (exitSide (W σ n)) := rfl
  have steer (n : Nat) : exitSide (W σ (n+1)) =
      turn (readRotor σ (n+1)) (exitSide (W σ n)) := rfl
  have square (x : Cell) (h : Side) (r : Rotor) :
      neighbour (neighbour (neighbour (neighbour x h) (turn r h)) (turn r (turn r h)))
        (turn r (turn r (turn r h))) = x ∧ turn r (turn r (turn r (turn r h))) = h := by
    cases h <;> cases r <;> simp [turn,turnLeft,turnRight,neighbour]
  have geom := square (W σ u).cell (exitSide (W σ u)) (readRotor σ (u+1))
  have back : (W σ (u+4)).cell = (W σ u).cell := by
    rw [move (u+3),move (u+2),move (u+1),move u,steer (u+2),steer (u+1),steer u,← e₃,← e₂]
    exact geom.1
  have opp : exitSide (W σ (u+4)) = (exitSide (W σ u)).opposite := by
    have other := VisitOrder.opposite_exits_in_lap σ hb i j (j+4) (by omega) room (by omega)
    dsimp only at other
    rw [← Nat.add_assoc] at other
    exact other back.symm
  refine ⟨back,opp,?_⟩
  intro eq
  rw [steer (u+3),steer (u+2),steer (u+1),steer u,eq,← e₃,← e₂,geom.2] at opp
  exact Side.opposite_ne _ opp.symm

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges
