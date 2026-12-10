import TurmiteLean.Parity.CornerVisits
import TurmiteLean.Parity.History

/-! Local visit bounds for the physical LLRR walker. At each cell choose one
vertical and one horizontal neighbour. The incoming axis is fixed by parity.
Only one turn can avoid both chosen neighbours. A two-unit colour potential
charges the remaining turns to departures at those neighbours. -/

namespace TurmiteLean.Parity.InteriorDuration

/-- Choose one neighbour on each axis. -/
structure Quadrant where
  north : Bool
  east : Bool
  deriving DecidableEq

def Quadrant.vertical (q : Quadrant) : Side := if q.north then .north else .south
def Quadrant.horizontal (q : Quadrant) : Side := if q.east then .east else .west

def Quadrant.entry (q : Quadrant) (odd : Bool) := if odd then q.horizontal else q.vertical
def Quadrant.exit (q : Quadrant) (odd : Bool) := if odd then q.vertical else q.horizontal

/-- The turn that can avoid the two neighbours at this checkerboard parity. -/
def Quadrant.freeTurn (q : Quadrant) (odd : Bool) : Rotor :=
  if turn .left (q.entry odd) = q.exit odd then .right else .left

private theorem forced (q : Quadrant) (odd : Bool) (h : Side) (r : Rotor)
    (arr : entryB odd h.opposite = true) (hin : h.opposite ≠ q.entry odd)
    (hout : turn r h ≠ q.exit odd) : r = q.freeTurn odd := by
  obtain ⟨v,u⟩ := q
  revert arr hin hout
  cases v <;> cases u <;> cases odd <;> cases h <;> cases r <;> decide

/-- Remaining credit in the four-colour cycle, between zero and two. -/
def credit (r : Rotor) (s : Symbol) : Nat :=
  let left := if s.val = 0 then 2 else if s.val = 2 then 0 else 1
  if r = .left then left else 2-left

private theorem credit_step (r : Rotor) (s : Symbol) :
    1 + credit r (s+1) = credit r s + (if rotorOf s = r then 0 else 2) := by
  cases r <;> revert s <;> decide

private theorem credit_le (r : Rotor) (s : Symbol) : credit r s ≤ 2 := by
  cases r <;> revert s <;> decide

private def hit (s : WalkerState) (c : Cell) : Nat := if s.cell = c then 1 else 0
private def entering (s : WalkerState) (c : Cell) (side : Side) : Nat :=
  if s.cell = c ∧ s.heading.opposite = side then 1 else 0

private theorem next_entry (σ : SymbolField) (t : Nat) (c : Cell) (d : Side) :
    entering (W σ (t+1)) c d ≤ hit (W σ t) (neighbour c d) := by
  unfold entering
  split
  next he =>
    have hp := W_pred_cell σ t
    rw [he.1, he.2] at hp
    simp [hit,hp]
  next => omega

private theorem local_step (σ : SymbolField) (t : Nat) (c : Cell) (q : Quadrant) :
    let s := W σ t
    let next := W σ (t+1)
    let i := q.entry (oddColour c)
    let o := q.exit (oddColour c)
    let r := q.freeTurn (oddColour c)
    hit s c + credit r (next.symbols c) ≤ credit r (s.symbols c) +
      2*entering s c i + 2*hit next (neighbour c o) := by
  dsimp only
  let s := W σ t
  let r := q.freeTurn (oddColour c)
  change hit s c + credit r _ ≤ credit r (s.symbols c) + 2*entering s c _ + _
  by_cases here : s.cell = c
  · have update : (W σ (t+1)).symbols c = s.symbols c + 1 := by
      change (if c = s.cell then s.symbols c + 1 else s.symbols c) = _
      simp [here]
    have hhit : hit (W σ t) c = 1 := by simp [hit, ← here, s]
    rw [update, hhit, credit_step]
    by_cases free : rotorOf (s.symbols c) = r
    · simp only [ite_eq_left free]; omega
    · rw [ite_eq_right free]
      by_cases ent : s.heading.opposite = q.entry (oddColour c)
      · have he : entering s c (q.entry (oddColour c)) = 1 := by simp [entering,here,ent]
        change _ ≤ _ + 2*entering s c _ + _
        rw [he]; omega
      · have ext : turn (rotorOf (s.symbols c)) s.heading = q.exit (oddColour c) := by
          apply Classical.byContradiction
          intro h
          have a : entryB (oddColour c) s.heading.opposite = true := by
            rw [← here]; exact arrival_W σ t
          exact free (forced q _ _ _ a ent h)
        have moved : (W σ (t+1)).cell = neighbour c (q.exit (oddColour c)) := by
          change neighbour s.cell (turn (rotorOf (s.symbols s.cell)) s.heading) = _
          rw [here,ext]
        simp [hit,moved]
  · have update : (W σ (t+1)).symbols c = (W σ t).symbols c := by
      change (if c = s.cell then s.symbols c + 1 else s.symbols c) = _
      rw [ite_eq_right (Ne.symm here)]
    have hhit : hit (W σ t) c = 0 := by exact ite_eq_right here
    rw [update,hhit]; dsimp only [s]; omega

private theorem count_succ (σ : SymbolField) (a n : Nat) (c : Cell) :
    departureCount σ a (n+1) c = departureCount σ a n c + hit (W σ (a+n)) c := by
  by_cases h : (W σ (a+n)).cell = c
  · simpa [hit,h] using departureCount_succ_of_eq σ a n c h
  · simpa [hit,h] using departureCount_succ_of_ne σ a n c h

private theorem tally (σ : SymbolField) (a n : Nat) (c : Cell) (q : Quadrant) :
    let i := q.entry (oddColour c)
    let o := q.exit (oddColour c)
    let r := q.freeTurn (oddColour c)
    departureCount σ a n c + credit r ((W σ (a+n)).symbols c) + 2*entering (W σ (a+n)) c i ≤
      credit r ((W σ a).symbols c) + 2*entering (W σ a) c i +
      2*departureCount σ a n (neighbour c i) + 2*departureCount σ (a+1) n (neighbour c o) := by
  dsimp only
  induction n with
  | zero => simp [departureCount_zero]
  | succ n ih =>
    have loc := local_step σ (a+n) c q
    have ent := next_entry σ (a+n) c (q.entry (oddColour c))
    dsimp only at loc
    simp only [count_succ, show a+1+n = a+n+1 by omega, show a+(n+1) = a+n+1 by omega]
    omega

private theorem move_end (σ : SymbolField) (a n : Nat) (c : Cell) :
    departureCount σ (a+1) n c + hit (W σ a) c =
      departureCount σ a n c + hit (W σ (a+n)) c := by
  have h := departureCount_add σ a 1 n c
  rw [Nat.add_comm 1 n, count_succ] at h
  rw [show 1 = 0+1 by rfl, count_succ, departureCount_zero] at h
  simp at h
  omega

/-- On a closed-pose interval the local visit count is bounded by its opening
colour credit plus twice the departures at one neighbour on each axis. -/
theorem closed_local (σ : SymbolField) (a n : Nat) (c : Cell) (q : Quadrant)
    (pos : (W σ a).cell = (W σ (a+n)).cell)
    (dir : (W σ a).heading = (W σ (a+n)).heading) :
    departureCount σ a n c + credit (q.freeTurn (oddColour c)) ((W σ (a+n)).symbols c) ≤
      credit (q.freeTurn (oddColour c)) ((W σ a).symbols c) +
      2*(departureCount σ a n (neighbour c q.vertical) +
         departureCount σ a n (neighbour c q.horizontal)) := by
  have h := tally σ a n c q
  dsimp only at h
  have endeq := move_end σ a n (neighbour c (q.exit (oddColour c)))
  simp only [entering,hit,← pos,← dir] at h endeq
  cases hc : oddColour c <;> simp [Quadrant.entry, Quadrant.exit,hc] at h endeq <;> omega

/-- Any physical interval, including one that ends partway through a lap.
The allowance of four covers two unmatched endpoint incidences. -/
theorem open_local (σ : SymbolField) (a n : Nat) (c : Cell) (q : Quadrant) :
    departureCount σ a n c ≤ credit (q.freeTurn (oddColour c)) ((W σ a).symbols c) + 4 +
      2*(departureCount σ a n (neighbour c q.vertical) +
         departureCount σ a n (neighbour c q.horizontal)) := by
  have h := tally σ a n c q
  dsimp only at h
  have shift := move_end σ a n (neighbour c (q.exit (oddColour c)))
  have e : entering (W σ a) c (q.entry (oddColour c)) ≤ 1 := by unfold entering; split <;> decide
  have o : hit (W σ (a+n)) (neighbour c (q.exit (oddColour c))) ≤ 1 := by unfold hit; split <;> decide
  cases hc : oddColour c <;> simp [Quadrant.entry, Quadrant.exit, hc] at h shift e o <;> omega

/-- A proof of a cell cap consists of exterior zeros and successive applications
of the local inequality. The opening field and the finite carrier are the only
walk data used to construct it. Use allowance 0 for returns or 4 for any interval. -/
inductive VisitCap (opening : SymbolField) (carrier : List Cell) (allowance : Nat) : Cell → Nat → Prop
  | outside (c : Cell) (absent : c ∉ carrier) : VisitCap opening carrier allowance c 0
  | pair (c : Cell) (q : Quadrant) {v h : Nat}
      (vertical : VisitCap opening carrier allowance (neighbour c q.vertical) v)
      (horizontal : VisitCap opening carrier allowance (neighbour c q.horizontal) h) :
      VisitCap opening carrier allowance c (credit (q.freeTurn (oddColour c)) (opening c) +
        allowance + 2*(v+h))

private theorem exterior_zero (σ : SymbolField) (a n : Nat) (carrier : List Cell)
    (stays : ∀ k < n, (W σ (a+k)).cell ∈ carrier) (c : Cell) (absent : c ∉ carrier) :
    departureCount σ a n c = 0 := by
  apply Classical.byContradiction
  intro nonzero
  obtain ⟨k, hk, atCell, _⟩ := exists_departure_with_count σ a c n 0 (by omega)
  exact absent (atCell ▸ stays k hk)

private theorem cap_sound (σ : SymbolField) (a n fee : Nat) (carrier : List Cell)
    (stays : ∀ k < n, (W σ (a+k)).cell ∈ carrier)
    (localBound : ∀ c (q : Quadrant), departureCount σ a n c ≤
      credit (q.freeTurn (oddColour c)) ((W σ a).symbols c) + fee +
      2*(departureCount σ a n (neighbour c q.vertical) +
         departureCount σ a n (neighbour c q.horizontal)))
    {c : Cell} {b : Nat} (cert : VisitCap (W σ a).symbols carrier fee c b) :
    departureCount σ a n c ≤ b := by
  induction cert with
  | outside c absent => simp [exterior_zero σ a n carrier stays c absent]
  | pair c q _ _ ihv ihh => have := localBound c q; omega

private theorem sum_step (L : List Cell) (f g : Cell → Nat) (x : Cell)
    (each : ∀ c, g c = f c + (if x = c then 1 else 0)) :
    (L.map f).sum + (if x ∈ L then 1 else 0) ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons c cs ih =>
    simp only [List.mem_cons, List.map_cons, List.sum_cons, each]
    by_cases h : x = c <;> by_cases t : x ∈ cs <;> simp [h,t] at * <;> omega

private theorem sum_visits (σ : SymbolField) (a n : Nat) (L : List Cell)
    (stays : ∀ k < n, (W σ (a+k)).cell ∈ L) : n ≤ (L.map (departureCount σ a n)).sum := by
  induction n with
  | zero => omega
  | succ n ih =>
    have prev := ih (fun k hk => stays k (by omega))
    have step := sum_step L (departureCount σ a n) (departureCount σ a (n+1)) (W σ (a+n)).cell
      (count_succ σ a n)
    simp [stays n (by omega)] at step
    omega

private theorem sum_mono (L : List Cell) (f g : Cell → Nat) (h : ∀ c ∈ L, f c ≤ g c) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h c (by simp)) (ih (fun d hd => h d (by simp [hd])))

/-- Sum the opening-field certificates to bound any discovery-free stretch
inside a finite list of previously departed cells, even across partial laps. -/
theorem open_duration (σ : SymbolField) (a n : Nat) (L : List Cell) (cap : Cell → Nat)
    (stays : ∀ k < n, (W σ (a+k)).cell ∈ L)
    (cert : ∀ c ∈ L, VisitCap (W σ a).symbols L 4 c (cap c)) : n ≤ (L.map cap).sum :=
  Nat.le_trans (sum_visits σ a n L stays) (sum_mono L _ cap (fun c hc =>
    cap_sound σ a n 4 L stays (open_local σ a n) (cert c hc)))

/-- Closed-pose version. If all laps avoid footprint corners, remove those
corners from the carrier before applying this bound. -/
theorem closed_duration (σ : SymbolField) (a n : Nat) (L : List Cell) (cap : Cell → Nat)
    (pos : (W σ a).cell = (W σ (a+n)).cell)
    (dir : (W σ a).heading = (W σ (a+n)).heading)
    (stays : ∀ k < n, (W σ (a+k)).cell ∈ L)
    (cert : ∀ c ∈ L, VisitCap (W σ a).symbols L 0 c (cap c)) : n ≤ (L.map cap).sum := by
  apply Nat.le_trans (sum_visits σ a n L stays)
  apply sum_mono
  intro c hc
  apply cap_sound σ a n 0 L stays _ (cert c hc)
  intro d q
  have := closed_local σ a n d q pos dir
  omega

/-- The diagonal coordinate increases by one at either selected neighbour. -/
def Quadrant.level (q : Quadrant) (c : Cell) : Int :=
  (if q.east then c.1 else -c.1) + (if q.north then c.2 else -c.2)

private theorem level_vertical (q : Quadrant) (c : Cell) :
    q.level (neighbour c q.vertical) = q.level c + 1 := by
  obtain ⟨v,h⟩ := q
  cases v <;> cases h <;> simp [Quadrant.vertical, Quadrant.level, neighbour] <;> omega

private theorem level_horizontal (q : Quadrant) (c : Cell) :
    q.level (neighbour c q.horizontal) = q.level c + 1 := by
  obtain ⟨v,h⟩ := q
  cases v <;> cases h <;> simp [Quadrant.horizontal, Quadrant.level, neighbour] <;> omega

/-- Number of diagonal layers up to the last occupied diagonal in direction q. -/
def depth (L : List Cell) (q : Quadrant) (c : Cell) : Nat :=
  (L.map (fun d => (q.level d - q.level c + 1).toNat)).foldr max 0

private theorem depth_covers (L : List Cell) (q : Quadrant) (c d : Cell) (hd : d ∈ L) :
    q.level d - q.level c < (depth L q c : Int) := by
  have le : (q.level d - q.level c + 1).toNat ≤ depth L q c := by
    induction L with
    | nil => simp at hd
    | cons x xs ih =>
      change _ ≤ max _ (depth xs q c)
      rcases List.mem_cons.mp hd with eq | mem
      · subst x; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)
  omega

/-- Uniform visit cap after k diagonal layers, using at most two units of
opening colour credit per site. -/
def layerCap (fee : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2 + fee + 4 * layerCap fee k

private theorem layer_visits (σ : SymbolField) (a n fee : Nat) (L : List Cell)
    (stays : ∀ k < n, (W σ (a+k)).cell ∈ L)
    (localBound : ∀ c (q : Quadrant), departureCount σ a n c ≤ 2 + fee +
      2*(departureCount σ a n (neighbour c q.vertical) +
         departureCount σ a n (neighbour c q.horizontal)))
    (q : Quadrant) (fuel : Nat) (c : Cell)
    (covers : ∀ d ∈ L, q.level d - q.level c < (fuel : Int)) :
    departureCount σ a n c ≤ layerCap fee fuel := by
  induction fuel generalizing c with
  | zero =>
    have absent : c ∉ L := fun hc => by have := covers c hc; omega
    simp [exterior_zero σ a n L stays c absent, layerCap]
  | succ k ih =>
    have v := ih (neighbour c q.vertical) (fun d hd => by
      rw [level_vertical]; have := covers d hd; omega)
    have h := ih (neighbour c q.horizontal) (fun d hd => by
      rw [level_horizontal]; have := covers d hd; omega)
    have := localBound c q
    simp only [layerCap]
    omega

/-- A computable, geometry-only duration bound. Each cell uses its best of
four diagonals. No certificate search or knowledge of the future is required. -/
def geometricLimit (fee : Nat) (L : List Cell) : Nat :=
  (L.map (fun c =>
    let bound := fun q => layerCap fee (depth L q c)
    min (min (bound ⟨true,true⟩) (bound ⟨true,false⟩))
        (min (bound ⟨false,true⟩) (bound ⟨false,false⟩)))).sum

private theorem geometric_duration (σ : SymbolField) (a n fee : Nat) (L : List Cell)
    (stays : ∀ k < n, (W σ (a+k)).cell ∈ L)
    (localBound : ∀ c (q : Quadrant), departureCount σ a n c ≤ 2 + fee +
      2*(departureCount σ a n (neighbour c q.vertical) +
         departureCount σ a n (neighbour c q.horizontal))) : n ≤ geometricLimit fee L := by
  apply Nat.le_trans (sum_visits σ a n L stays)
  apply sum_mono
  intro c _
  have bound (q : Quadrant) := layer_visits σ a n fee L stays localBound q (depth L q c) c
    (depth_covers L q c)
  exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨bound _, bound _⟩, Nat.le_min.mpr ⟨bound _, bound _⟩⟩

/-- All physical intervals with departures in L have a finite geometric bound. -/
theorem open_geometric_duration (σ : SymbolField) (a n : Nat) (L : List Cell)
    (stays : ∀ k < n, (W σ (a+k)).cell ∈ L) : n ≤ geometricLimit 4 L := by
  apply geometric_duration σ a n 4 L stays
  intro c q
  have := open_local σ a n c q
  have := credit_le (q.freeTurn (oddColour c)) ((W σ a).symbols c)
  omega

/-- Equal endpoint pose removes the allowance for partial laps. -/
theorem closed_geometric_duration (σ : SymbolField) (a n : Nat) (L : List Cell)
    (pos : (W σ a).cell = (W σ (a+n)).cell)
    (dir : (W σ a).heading = (W σ (a+n)).heading)
    (stays : ∀ k < n, (W σ (a+k)).cell ∈ L) : n ≤ geometricLimit 0 L := by
  apply geometric_duration σ a n 0 L stays
  intro c q
  have := closed_local σ a n c q pos dir
  have := credit_le (q.freeTurn (oddColour c)) ((W σ a).symbols c)
  omega

/-- By the deadline at least one departure occurs outside the opening carrier.
Taking L to be the opening footprint makes this a next-discovery bound. -/
theorem escape_by (σ : SymbolField) (a : Nat) (L : List Cell) :
    ∃ k ≤ geometricLimit 4 L, (W σ (a+k)).cell ∉ L := by
  apply Classical.byContradiction
  intro noExit
  have stays : ∀ k < geometricLimit 4 L + 1, (W σ (a+k)).cell ∈ L := by
    intro k hk
    apply Classical.byContradiction
    exact fun outside => noExit ⟨k, by omega, outside⟩
  have := open_geometric_duration σ a (geometricLimit 4 L + 1) L stays
  omega

/-- At every opening clock there is a first-ever departure by this deadline.
Deduplicating the opening footprint counts each site's budget only once. -/
theorem next_discovery (σ : SymbolField) (a : Nat) :
    ∃ k ≤ geometricLimit 4 (walkFootprint σ 0 a).eraseDups,
      (W σ (a+k)).visited (W σ (a+k)).cell = false := by
  let L := (walkFootprint σ 0 a).eraseDups
  obtain ⟨w, hw, out⟩ := escape_by σ a L
  obtain ⟨k, ⟨bound, outside⟩, first⟩ := exists_least_nat
    (fun j => j ≤ geometricLimit 4 L ∧ (W σ (a+j)).cell ∉ L) ⟨w, hw, out⟩
  refine ⟨k, bound, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro visited
  obtain ⟨t, ht, eq⟩ := (W_visited_iff σ _ _).mp visited
  by_cases before : t < a
  · apply outside
    apply List.mem_eraseDups.mpr
    apply (mem_walkFootprint σ 0 a _).mpr
    exact ⟨t, by omega, by simpa using eq⟩
  · have prev : t - a < k := by omega
    apply first (t-a) prev
    refine ⟨by omega, ?_⟩
    rw [show a + (t-a) = t by omega, eq]
    exact outside

/-- For a footprint in an axis-aligned box, its half-width and half-height
control the exponent. The spans w,h count lattice edges between the two ends. -/
theorem box_duration (σ : SymbolField) (a n : Nat) (L : List Cell) (x y : Int) (w h : Nat)
    (stays : ∀ k < n, (W σ (a+k)).cell ∈ L)
    (box : ∀ c ∈ L, x ≤ c.1 ∧ c.1 ≤ x+w ∧ y ≤ c.2 ∧ c.2 ≤ y+h) :
    n ≤ L.length * layerCap 4 (1 + w/2 + h/2) := by
  have axis (lo u z : Int) (s : Nat) (hu : lo ≤ u ∧ u ≤ lo+s) (hz : lo ≤ z ∧ z ≤ lo+s) :
      (if lo+s-u ≤ u-lo then z else -z) - (if lo+s-u ≤ u-lo then u else -u) ≤ (s/2 : Nat) := by
    split <;> omega
  have localBound (c : Cell) (q : Quadrant) := open_local σ a n c q
  have per (c : Cell) (hc : c ∈ L) : departureCount σ a n c ≤ layerCap 4 (1 + w/2 + h/2) := by
    let q : Quadrant := ⟨decide (y+h-c.2 ≤ c.2-y), decide (x+w-c.1 ≤ c.1-x)⟩
    apply layer_visits σ a n 4 L stays _ q
    · intro d hd
      have bc := box c hc
      have bd := box d hd
      have X := axis x c.1 d.1 w ⟨bc.1,bc.2.1⟩ ⟨bd.1,bd.2.1⟩
      have Y := axis y c.2 d.2 h bc.2.2 bd.2.2
      simp [Quadrant.level,q]
      omega
    · intro d p
      have := localBound d p
      have := credit_le (p.freeTurn (oddColour d)) ((W σ a).symbols d)
      omega
  have sum := sum_mono L (departureCount σ a n) (fun _ => layerCap 4 (1+w/2+h/2)) per
  rw [List.map_const', List.sum_replicate_nat] at sum
  exact Nat.le_trans (sum_visits σ a n L stays) sum

end TurmiteLean.Parity.InteriorDuration
