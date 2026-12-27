import TurmiteLean.Highways.PlateauSixteenLap.RankedDoubles

/-!
# Row one at the active ranks 4, 5, 6 and 7

**Conventions.** Ranks count the earlier active laps of [u, v) from zero, so ranks 4, ..., 7 are the active crossings 5, ..., 8.
Inactive laps may intervene. A is the boundary crossed first, i the large column next to it and m the side from A to i.
Put Z = (A, 1) and U = (i, 1). They share the link f, which is the side m of Z and the side opposite to m of U. A side is
used if it lies in the origin component of the tiling before the lap. A pairing alone does not say that a side is used.

**Results.** Let u < v be odd returns with equal data, v = u + 16 and origin weights of sum 16.
* `active_rank_step_above`: between active laps of consecutive ranks a symbol in a positive row changes only by the visits of
  the first of the two laps.
* `upper_square_double`: for adjacent columns p and q, if (p, 0), (q, 0) and (p, 1) pair their sides at the common corner and
  both cells of row one use south, then (q, 1) pairs south away from p and is visited twice. No return is assumed.
* `row_one_transitions`: at rank 4 both Z and U are double and pair south with m. At rank 5 Z has a single visit through
  north and f, U is double, and both pair south with the side opposite to m. At ranks 6 and 7 Z is unvisited, f is unused and
  U has a single visit through south and m.
* `row_one_schedule`: common witnesses for the layout, the crossing order, the two ranked doubles and these profiles.

**Scope.** The results are necessary conditions on a hypothetical pair of returns; it is not shown that such a pair exists,
nor that none exists. L + 1 = R - 1 is allowed. Nothing is claimed about the cells above the other large columns or above B.
No stage is evaluated.

**Route.** U uses south on every active lap. If f were unused at ranks 0, 1 and 2, U would have three single visits in one
block of two symbols. So f is used before the double lap d at A, and Z does not pair south with f at u. Apart from d, Z is
visited only through north and f. Once it pairs south with f, it is unvisited until d or v. As the rotors at u and v agree,
Z cannot pair south with f after d. This forces the double at Z, and the square forces the double at U.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- Rank 4: the cells above A and i are double. Both pair south with m and use the side opposite to m. -/
def RowOneFifth (A i : Int) (m : Side) (s : Nat) : Prop :=
  visitCount (lapIter s Parity.blank) (A,1) = 2 ∧
  (tiling (lapIter s Parity.blank) (A,1)).mate Side.south = m ∧
  OnGamma (lapIter s Parity.blank) ⟨(A,1),m.opposite⟩ ∧
  visitCount (lapIter s Parity.blank) (i,1) = 2 ∧
  (tiling (lapIter s Parity.blank) (i,1)).mate Side.south = m ∧
  OnGamma (lapIter s Parity.blank) ⟨(i,1),m.opposite⟩

/-- Rank 5: a single visit above A and a double above i. Both pair south with the side opposite to m and use m. -/
def RowOneSixth (A i : Int) (m : Side) (s : Nat) : Prop :=
  visitCount (lapIter s Parity.blank) (A,1) = 1 ∧
  (tiling (lapIter s Parity.blank) (A,1)).mate Side.south = m.opposite ∧
  OnGamma (lapIter s Parity.blank) ⟨(A,1),m⟩ ∧
  visitCount (lapIter s Parity.blank) (i,1) = 2 ∧
  (tiling (lapIter s Parity.blank) (i,1)).mate Side.south = m.opposite ∧
  OnGamma (lapIter s Parity.blank) ⟨(i,1),m⟩

/-- Ranks 6 and 7: no visit above A, the shared link is unused, and a single visit above i through south and m. -/
def RowOneLast (A i : Int) (m : Side) (s : Nat) : Prop :=
  visitCount (lapIter s Parity.blank) (A,1) = 0 ∧
  ¬ OnGamma (lapIter s Parity.blank) ⟨(i,1),m.opposite⟩ ∧
  visitCount (lapIter s Parity.blank) (i,1) = 1 ∧
  (tiling (lapIter s Parity.blank) (i,1)).mate Side.south = m ∧
  OnGamma (lapIter s Parity.blank) ⟨(i,1),Side.south⟩ ∧
  OnGamma (lapIter s Parity.blank) ⟨(i,1),m⟩

/-! ## Active ranks and symbols above row zero -/

/-- One lap adds its visits to the symbol. -/
private theorem symbol_succ (s : Nat) (x : Cell) :
    lapIter (s+1) Parity.blank x =
      lapIter s Parity.blank x + increment (visitCount (lapIter s Parity.blank) x) :=
  symbol_step s 0 x

/-- A cell keeps its symbol over laps that do not visit it. -/
private theorem symbol_unvisited (x : Cell) (s : Nat) : ∀ n,
    (∀ k, k < n → visitCount (lapIter (s+k) Parity.blank) x = 0) →
    lapIter (s+n) Parity.blank x = lapIter s Parity.blank x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hz
    have e : lapIter (s+(n+1)) Parity.blank x = _ := symbol_succ (s+n) x
    rw [e, hz n (Nat.lt_succ_self n), add_increment_zero, ih fun k hk => hz k (Nat.lt_succ_of_lt hk)]

/-- Smaller ranks occur earlier. -/
private theorem rank_order {u v : Nat} (he : EightActiveSlots u v) {s r k l : Nat} (hsv : s < v) (hr : u ≤ r)
    (h1 : AtActiveRank u s k) (h2 : AtActiveRank u r l) (hkl : k < l) : s < r := by
  obtain ⟨-, -, -, strict⟩ := he
  obtain ⟨-, e1⟩ := h1
  obtain ⟨a2, e2⟩ := h2
  rcases Nat.lt_trichotomy s r with g | g | g
  · exact g
  · rw [g] at e1; omega
  · have := strict r s hr g hsv a2; omega

/-- Two laps of the window with the same rank are equal. -/
private theorem rank_same {u v : Nat} (he : EightActiveSlots u v) {s r k : Nat} (hs : u ≤ s) (hsv : s < v)
    (hr : u ≤ r) (hrv : r < v) (h1 : AtActiveRank u s k) (h2 : AtActiveRank u r k) : s = r := by
  obtain ⟨-, -, -, strict⟩ := he
  obtain ⟨a1, e1⟩ := h1
  obtain ⟨a2, e2⟩ := h2
  rcases Nat.lt_trichotomy s r with g | g | g
  · have := strict s r hs g hrv a1; omega
  · exact g
  · have := strict r s hr g hsv a2; omega

/-- **Transport across inactive laps.** From one active lap to the next one, a symbol in a positive row changes by the
visits of the first lap only. -/
theorem active_rank_step_above (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (s r k : Nat) (hs : u ≤ s) (hsv : s < v) (hr : u ≤ r) (hrv : r < v)
    (ha : AtActiveRank u s k) (hb : AtActiveRank u r (k+1)) :
    s < r ∧ ∀ x : Cell, 1 ≤ x.2 →
      lapIter r Parity.blank x =
        lapIter s Parity.blank x + increment (visitCount (lapIter s Parity.blank) x) := by
  have he := eight_active_slots u v hu hv huv h16 h hW
  have hlt := rank_order he hsv hr ha hb (Nat.lt_succ_self k)
  refine ⟨hlt, fun x hx => ?_⟩
  obtain ⟨-, -, -, strict⟩ := he
  obtain ⟨a1, e1⟩ := ha
  have e2 := hb.2
  -- an active lap strictly between would have a rank strictly between k and k + 1
  have hgap : ∀ j, j < r-(s+1) → visitCount (lapIter (s+1+j) Parity.blank) x = 0 := by
    intro j hj
    refine (sixteen_inactive_loops u v hu hv huv h16 h hW (s+1+j) (by omega) (by omega)).2.2.2 (fun hact => ?_) x
      (Or.inl hx)
    have l1 := strict s (s+1+j) hs (by omega) (by omega) a1
    have l2 := strict (s+1+j) r (by omega) (by omega) hrv hact
    omega
  have key := symbol_unvisited x (s+1) (r-(s+1)) hgap
  rw [Nat.add_sub_cancel' (show s + 1 ≤ r from hlt)] at key
  rw [key, symbol_succ]

/-! ## Sides, visits and tiles -/

private theorem side_ne (m : Side) : m ≠ m.opposite := by cases m <;> decide

private theorem south_pair (T : Tile) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    (T.mate Side.south = m ∧ T.mate Side.north = m.opposite) ∨
    (T.mate Side.south = m.opposite ∧ T.mate Side.north = m) := by
  rcases hm with rfl | rfl <;> cases T <;> decide

/-- The two opposite sides together count the visits. -/
private theorem opposite_visits (s : Nat) (x : Cell) (t : Side) :
    (visitCount (lapIter s Parity.blank) x = 2 ↔
      OnGamma (lapIter s Parity.blank) ⟨x,t⟩ ∧ OnGamma (lapIter s Parity.blank) ⟨x,t.opposite⟩) ∧
    (OnGamma (lapIter s Parity.blank) ⟨x,t⟩ → ¬ OnGamma (lapIter s Parity.blank) ⟨x,t.opposite⟩ →
      visitCount (lapIter s Parity.blank) x = 1) := by
  have e : ind s 0 ⟨x,t⟩ + ind s 0 ⟨x,t.opposite⟩ = visitCount (lapIter s Parity.blank) x := ind_opp s 0 x t
  have l1 := ind_le_one s 0 ⟨x,t⟩
  have l2 := ind_le_one s 0 ⟨x,t.opposite⟩
  have o1 : ind s 0 ⟨x,t⟩ = 1 ↔ OnGamma (lapIter s Parity.blank) ⟨x,t⟩ := ind_one_iff s 0 ⟨x,t⟩
  have o2 : ind s 0 ⟨x,t.opposite⟩ = 1 ↔ OnGamma (lapIter s Parity.blank) ⟨x,t.opposite⟩ :=
    ind_one_iff s 0 ⟨x,t.opposite⟩
  refine ⟨⟨fun h2 => ⟨o1.mp (by omega), o2.mp (by omega)⟩, fun ⟨g1, g2⟩ => ?_⟩, fun g1 g2 => ?_⟩
  · have := o1.mpr g1; have := o2.mpr g2; omega
  · have := o1.mpr g1
    have : ind s 0 ⟨x,t.opposite⟩ ≠ 1 := fun c => g2 (o2.mp c)
    omega

/-- A used side is visited once or twice. -/
private theorem used_visits (s : Nat) (x : Cell) (t : Side) (g : OnGamma (lapIter s Parity.blank) ⟨x,t⟩) :
    visitCount (lapIter s Parity.blank) x = 1 ∨ visitCount (lapIter s Parity.blank) x = 2 := by
  have h0 : visitCount (lapIter s Parity.blank) x ≠ 0 := fun e => (visitCount_zero_iff _ _).mp e t g
  have h2 := visitCount_le_two (lapIter s Parity.blank) x
  omega

/-- The side paired with a used south side is used. -/
private theorem south_partner (s : Nat) (x : Cell) (t : Side)
    (e : (tiling (lapIter s Parity.blank) x).mate Side.south = t)
    (g : OnGamma (lapIter s Parity.blank) ⟨x,Side.south⟩) : OnGamma (lapIter s Parity.blank) ⟨x,t⟩ := by
  have k := (onGamma_mate (lapIter s Parity.blank) x Side.south).mpr g
  rwa [e] at k

/-! ## The square -/

/-- **The square.** If three tiles pair their sides at the common corner, the fourth one does not, since the used south side
at (p, 1) would lie on the closed square. The south side and the shared side of (q, 1) are then on its two arcs. -/
theorem upper_square_double (s : Nat) (p q : Int) (m : Side)
    (hadj : (q = p+1 ∧ m = Side.east) ∨ (q = p-1 ∧ m = Side.west))
    (hp : (tiling (lapIter s Parity.blank) (p,0)).mate Side.north = m)
    (hq : (tiling (lapIter s Parity.blank) (q,0)).mate Side.north = m.opposite)
    (hp' : (tiling (lapIter s Parity.blank) (p,1)).mate Side.south = m)
    (gp : OnGamma (lapIter s Parity.blank) ⟨(p,1),Side.south⟩)
    (gq : OnGamma (lapIter s Parity.blank) ⟨(q,1),Side.south⟩) :
    (tiling (lapIter s Parity.blank) (q,1)).mate Side.south = m ∧
    visitCount (lapIter s Parity.blank) (q,1) = 2 := by
  have hm : m = Side.east ∨ m = Side.west := hadj.elim (fun e => Or.inl e.2) fun e => Or.inr e.2
  have gm := south_partner s (p,1) m hp' gp
  have gf : OnGamma (lapIter s Parity.blank) ⟨(q,1),m.opposite⟩ := by
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (onGamma_cross (lapIter s Parity.blank) ⟨(p,1),Side.east⟩).mpr gm
    · exact (onGamma_cross (lapIter s Parity.blank) ⟨(p,1),Side.west⟩).mpr gm
  rcases south_pair (tiling (lapIter s Parity.blank) (q,1)) m hm with ⟨eS, eN⟩ | ⟨eS, -⟩
  · refine ⟨eS, (opposite_visits s (q,1) Side.south).1.mpr ⟨gq, ?_⟩⟩
    have k := onGamma_mate (lapIter s Parity.blank) (q,1) Side.north
    rw [eN] at k
    exact k.mp gf
  · exfalso
    rcases hadj with ⟨rfl, rfl⟩ | ⟨hqp, rfl⟩
    · have loop : SquareLoop (tiling (lapIter s Parity.blank)) p 0 := ⟨hp, hq, eS, hp'⟩
      exact square_above_exclusion _ p 0 (Int.le_refl 0) loop ⟨(p,1),Side.south⟩ (by simp [squarePorts]) gp
    · obtain rfl : p = q+1 := by omega
      have loop : SquareLoop (tiling (lapIter s Parity.blank)) q 0 := ⟨hq, hp, hp', eS⟩
      exact square_above_exclusion _ q 0 (Int.le_refl 0) loop ⟨(q+1,1),Side.south⟩ (by simp [squarePorts]) gp

/-! ## Symbol blocks -/

/-- One rotor r pairs south with m at the cell x. -/
private theorem south_rotor (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    ∃ r : Rotor, ∀ s : Nat,
      (tiling (lapIter s Parity.blank) x).mate Side.south = m ↔ rotorOf (lapIter s Parity.blank x) = r := by
  have table : ∃ r : Rotor, ∀ r' : Rotor, (Tile.ofRotor (oddColour x) r').mate Side.south = m ↔ r' = r := by
    rcases hm with rfl | rfl <;> cases oddColour x
    · exact ⟨.right, fun r' => by cases r' <;> decide⟩
    · exact ⟨.left, fun r' => by cases r' <;> decide⟩
    · exact ⟨.left, fun r' => by cases r' <;> decide⟩
    · exact ⟨.right, fun r' => by cases r' <;> decide⟩
  obtain ⟨r, hr⟩ := table
  exact ⟨r, fun s => hr _⟩

/-- The first symbol of the block r or the last symbol of the other block. -/
private abbrev Late (r : Rotor) (a : Symbol) : Prop :=
  (rotorOf a = r ∧ parity a = 0) ∨ (rotorOf a ≠ r ∧ parity a = 1)

private theorem late_after (r : Rotor) (a : Symbol) : rotorOf a ≠ r → Late r (a + increment 1) := by
  cases r <;> revert a <;> decide

private theorem late_single (r : Rotor) (a : Symbol) : Late r a → rotorOf (a + increment 1) = r := by
  cases r <;> revert a <;> decide

private theorem late_double (r : Rotor) (a : Symbol) :
    Late r a → parity a = 0 → rotorOf a = r := by
  cases r <;> revert a <;> decide

private theorem even_double (r : Rotor) (a : Symbol) :
    rotorOf a = r → parity a = 0 → rotorOf (a + increment 2) ≠ r ∧ parity (a + increment 2) = 0 := by
  cases r <;> revert a <;> decide

private theorem even_single (r : Rotor) (a : Symbol) :
    rotorOf a ≠ r → parity a = 0 → rotorOf (a + increment 1) ≠ r := by
  cases r <;> revert a <;> decide

/-! ## The cell above A -/

/-- Away from d, the cell above A has no visit, or a single one with south paired away from m. -/
private theorem upper_quiet {u v : Nat} {z : Int} {m : Side} {d : Nat} (hU : UpperBoundaryLinks u v z m d)
    {s : Nat} (hs : u ≤ s) (hsv : s < v) (hne : s ≠ d) :
    visitCount (lapIter s Parity.blank) (z,1) = 0 ∨
    (visitCount (lapIter s Parity.blank) (z,1) = 1 ∧
      (tiling (lapIter s Parity.blank) (z,1)).mate Side.south ≠ m) := by
  rcases (hU s hs hsv).2.2 hne with e | ⟨e, -, -, e'⟩
  · exact Or.inl e
  · exact Or.inr ⟨e, fun c => side_ne m (c.symm.trans e')⟩

/-- Once south is paired with m, this remains so over laps other than d. -/
private theorem upper_absorbing {u v : Nat} {z : Int} {m : Side} {d : Nat} (hU : UpperBoundaryLinks u v z m d)
    {s : Nat} (hs : u ≤ s) (h0 : (tiling (lapIter s Parity.blank) (z,1)).mate Side.south = m) : ∀ n,
    s + n ≤ v → (∀ k, k < n → s + k ≠ d) →
    (tiling (lapIter (s+n) Parity.blank) (z,1)).mate Side.south = m := by
  intro n
  induction n with
  | zero => intro _ _; exact h0
  | succ n ih =>
    intro hn hd
    have h1 := ih (by omega) fun k hk => hd k (by omega)
    rcases upper_quiet hU (s := s+n) (by omega) (by omega) (hd n (Nat.lt_succ_self n)) with e | ⟨-, e⟩
    · have k : lapIter (s+(n+1)) Parity.blank (z,1) = _ := symbol_succ (s+n) (z,1)
      rw [e, add_increment_zero] at k
      rw [tiling_apply, k, ← tiling_apply]
      exact h1
    · exact absurd h1 e

/-- The property `Late` persists over laps other than d. -/
private theorem upper_late {u v : Nat} {z : Int} {m : Side} {d : Nat} (hU : UpperBoundaryLinks u v z m d)
    {r : Rotor} (hr : ∀ s : Nat, (tiling (lapIter s Parity.blank) (z,1)).mate Side.south = m ↔
      rotorOf (lapIter s Parity.blank (z,1)) = r)
    {s : Nat} (hs : u ≤ s) (h0 : Late r (lapIter s Parity.blank (z,1))) : ∀ n,
    s + n ≤ v → (∀ k, k < n → s + k ≠ d) → Late r (lapIter (s+n) Parity.blank (z,1)) := by
  intro n
  induction n with
  | zero => intro _ _; exact h0
  | succ n ih =>
    intro hn hd
    have h1 := ih (by omega) fun k hk => hd k (by omega)
    have k : lapIter (s+(n+1)) Parity.blank (z,1) = _ := symbol_succ (s+n) (z,1)
    rcases upper_quiet hU (s := s+n) (by omega) (by omega) (hd n (Nat.lt_succ_self n)) with e | ⟨e, e'⟩
    · rw [e, add_increment_zero] at k
      rw [k]; exact h1
    · rw [e] at k
      rw [k]; exact late_after r _ fun c => e' ((hr (s+n)).mpr c)

/-- **The cell above A.** Suppose the side m of (z, 1) is used at some lap j before d. Then (z, 1) is double at d and pairs
south with m there. At the later laps south is not paired with m, and m is used at most once. -/
private theorem upper_history {u v : Nat} (h : BlankReturnDataEq u v) {z : Int} {m : Side} {d : Nat}
    (hm : m = Side.east ∨ m = Side.west) (hU : UpperBoundaryLinks u v z m d) (hud : u ≤ d) (hdv : d < v)
    {j : Nat} (hj : u ≤ j) (hjd : j < d) (gj : OnGamma (lapIter j Parity.blank) ⟨(z,1),m⟩) :
    visitCount (lapIter d Parity.blank) (z,1) = 2 ∧
    (tiling (lapIter d Parity.blank) (z,1)).mate Side.south = m ∧
    ∀ s t : Nat, d < s → s < t → t < v →
      OnGamma (lapIter s Parity.blank) ⟨(z,1),m⟩ → ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),m⟩ := by
  obtain ⟨r, hr⟩ := south_rotor (z,1) m hm
  -- a used side m away from d is a single visit, and south is paired away from m
  have single : ∀ s, u ≤ s → s < v → s ≠ d → OnGamma (lapIter s Parity.blank) ⟨(z,1),m⟩ →
      visitCount (lapIter s Parity.blank) (z,1) = 1 ∧ rotorOf (lapIter s Parity.blank (z,1)) ≠ r := by
    intro s hs hsv hne g
    rcases upper_quiet hU hs hsv hne with e | ⟨e, e'⟩
    · exact absurd g ((visitCount_zero_iff _ _).mp e _)
    · exact ⟨e, fun c => e' ((hr s).mpr c)⟩
  obtain ⟨vj, rj⟩ := single j hj (by omega) (by omega) gj
  -- the rotor at u, hence at v
  have ru : rotorOf (lapIter u Parity.blank (z,1)) ≠ r := by
    intro c
    have k := upper_absorbing hU (Nat.le_refl u) ((hr u).mpr c) (j-u) (by omega) fun k hk => by omega
    rw [Nat.add_sub_cancel' hj] at k
    exact rj ((hr j).mp k)
  have rv : rotorOf (lapIter v Parity.blank (z,1)) ≠ r := by rw [h.2.1 (z,1)]; exact ru
  -- hence the rotor at every lap after d
  have after : ∀ s, d < s → s ≤ v → rotorOf (lapIter s Parity.blank (z,1)) ≠ r := by
    intro s hs hsv c
    have k := upper_absorbing hU (show u ≤ s by omega) ((hr s).mpr c) (v-s) (by omega) fun k hk => by omega
    rw [Nat.add_sub_cancel' hsv] at k
    exact rv ((hr v).mp k)
  -- the symbol after a used lap, up to the next exceptional lap
  have late : ∀ s t, u ≤ s → s < v → s ≠ d → OnGamma (lapIter s Parity.blank) ⟨(z,1),m⟩ → s < t → t ≤ v →
      (∀ k, s < k → k < t → k ≠ d) → Late r (lapIter t Parity.blank (z,1)) := by
    intro s t hs hsv hne g hst htv hk
    obtain ⟨e, e'⟩ := single s hs hsv hne g
    have h1 := late_after r _ e'
    have k := symbol_succ s (z,1)
    rw [e] at k
    rw [← k] at h1
    have k2 := upper_late hU hr (show u ≤ s+1 by omega) h1 (t-(s+1)) (by omega) fun k hk' =>
      hk (s+1+k) (by omega) (by omega)
    rwa [Nat.add_sub_cancel' (show s + 1 ≤ t from hst)] at k2
  have ld := late j d hj (by omega) (by omega) gj hjd (by omega) fun k _ hk => by omega
  have sd := symbol_succ d (z,1)
  have rd := after (d+1) (Nat.lt_succ_self d) hdv
  have two : visitCount (lapIter d Parity.blank) (z,1) = 2 := by
    rcases used_visits d (z,1) Side.south ((hU d hud hdv).1.mpr rfl) with e | e
    · rw [e] at sd
      rw [sd] at rd
      exact absurd (late_single r _ ld) rd
    · exact e
  refine ⟨two, (hr d).mpr (late_double r _ ld (stageH1 Parity.blank blank_blockAligned d (z,1) two)), ?_⟩
  intro s t hs hst htv gs gt
  have lt := late s t (by omega) (by omega) (by omega) gs hst (by omega) fun k hk _ => by omega
  obtain ⟨e, -⟩ := single t (by omega) htv (by omega) gt
  have st := symbol_succ t (z,1)
  rw [e] at st
  have rt := after (t+1) (by omega) htv
  rw [st] at rt
  exact rt (late_single r _ lt)

/-! ## The four ranks -/

/-- **Row one at ranks 4 to 7.** At rank 4 the cells above A and i are double. At rank 5 the cell above A has a single visit
and the one above i is double. At ranks 6 and 7 the cell above A is unvisited and the one above i has a single visit. -/
theorem row_one_transitions (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (t : Nat) (A B i : Int) (m : Side) (d : Nat)
    (hf : FirstActivePair u v t A) (hl : BoundaryLayout L R A B i m)
    (hd : RankedBoundaryDouble u v A m d 4) :
    ∀ s : Nat, u ≤ s → s < v →
      (AtActiveRank u s 4 → RowOneFifth A i m s) ∧
      (AtActiveRank u s 5 → RowOneSixth A i m s) ∧
      (AtActiveRank u s 6 ∨ AtActiveRank u s 7 → RowOneLast A i m s) := by
  have he := eight_active_slots u v hu hv huv h16 h hW
  have hm : m = Side.east ∨ m = Side.west :=
    hl.elim (fun e => Or.inl e.2.2.2) fun e => Or.inr e.2.2.2
  have hz : BoundarySite L R A m :=
    hl.elim (fun e => Or.inl ⟨e.1, e.2.2.2⟩) fun e => Or.inr ⟨e.1, e.2.2.2⟩
  have hadj : (i = A+1 ∧ m = Side.east) ∨ (i = A-1 ∧ m = Side.west) := by
    rcases hl with ⟨e1, -, e2, e3⟩ | ⟨e1, -, e2, e3⟩
    · exact Or.inl ⟨by rw [e1, e2], e3⟩
    · exact Or.inr ⟨by rw [e1, e2], e3⟩
  have hU := boundary_upper_links u v hu hv huv h16 h hW L R hb A m hz d hd.1
  obtain ⟨-, -, -, -, -, hvis⟩ := first_column_visits u v hu hv huv h16 h hW L R hb t A B i m hf hl
  obtain ⟨⟨hud, hdv, -, -, hN, -⟩, -, rd, -⟩ := hd
  -- the shared link, and the south side above i on active laps
  have link : ∀ s, OnGamma (lapIter s Parity.blank) ⟨(A,1),m⟩ ↔
      OnGamma (lapIter s Parity.blank) ⟨(i,1),m.opposite⟩ := by
    intro s
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (onGamma_cross (lapIter s Parity.blank) ⟨(A,1),Side.east⟩).symm
    · exact (onGamma_cross (lapIter s Parity.blank) ⟨(A,1),Side.west⟩).symm
  have south : ∀ s, u ≤ s → s < v → ActiveLap s → OnGamma (lapIter s Parity.blank) ⟨(i,1),Side.south⟩ :=
    fun s hs hsv ha => (onGamma_cross (lapIter s Parity.blank) ⟨(i,0),Side.north⟩).mpr ((hvis s hs hsv).2.2.mpr ha)
  obtain ⟨r, hr⟩ := south_rotor (i,1) m hm
  -- an active lap without the shared link is a single visit to (i, 1) through south and m
  have away : ∀ s, u ≤ s → s < v → ActiveLap s → ¬ OnGamma (lapIter s Parity.blank) ⟨(i,1),m.opposite⟩ →
      visitCount (lapIter s Parity.blank) (i,1) = 1 ∧
      (tiling (lapIter s Parity.blank) (i,1)).mate Side.south = m ∧
      OnGamma (lapIter s Parity.blank) ⟨(i,1),m⟩ := by
    intro s hs hsv ha hn
    have gS := south s hs hsv ha
    rcases south_pair (tiling (lapIter s Parity.blank) (i,1)) m hm with ⟨e, -⟩ | ⟨e, -⟩
    · have gm := south_partner s (i,1) m e gS
      exact ⟨(opposite_visits s (i,1) m).2 gm hn, e, gm⟩
    · exact absurd (south_partner s (i,1) m.opposite e gS) hn
  have step := active_rank_step_above u v hu hv huv h16 h hW
  -- the shared link is used at one of the ranks 0, 1, 2
  have early : ∃ j, u ≤ j ∧ j < d ∧ OnGamma (lapIter j Parity.blank) ⟨(A,1),m⟩ := by
    apply Classical.byContradiction
    intro hno
    obtain ⟨s0, a0, b0, c0, e0⟩ := he.2.1 0 (by omega)
    obtain ⟨s1, a1, b1, c1, e1⟩ := he.2.1 1 (by omega)
    obtain ⟨s2, a2, b2, c2, e2⟩ := he.2.1 2 (by omega)
    have unused : ∀ s k, u ≤ s → s < v → AtActiveRank u s k → k < 4 →
        visitCount (lapIter s Parity.blank) (i,1) = 1 ∧ rotorOf (lapIter s Parity.blank (i,1)) = r := by
      intro s k hs hsv hk h4
      have hsd := rank_order he hsv hud hk rd h4
      obtain ⟨x1, x2, -⟩ := away s hs hsv hk.1 fun g => hno ⟨s, hs, hsd, (link s).mpr g⟩
      exact ⟨x1, (hr s).mp x2⟩
    obtain ⟨n0, r0⟩ := unused s0 0 a0 b0 ⟨c0, e0⟩ (by omega)
    obtain ⟨n1, r1⟩ := unused s1 1 a1 b1 ⟨c1, e1⟩ (by omega)
    obtain ⟨-, r2⟩ := unused s2 2 a2 b2 ⟨c2, e2⟩ (by omega)
    have t0 := (step s0 s1 0 a0 b0 a1 b1 ⟨c0, e0⟩ ⟨c1, e1⟩).2 (i,1) (Int.le_refl 1)
    have t1 := (step s1 s2 1 a1 b1 a2 b2 ⟨c1, e1⟩ ⟨c2, e2⟩).2 (i,1) (Int.le_refl 1)
    rw [n0] at t0
    rw [n1] at t1
    rw [t1, t0] at r2
    rw [t0] at r1
    exact cycle_origin r _ r0 r1 r2
  obtain ⟨j, hj, hjd, gj⟩ := early
  obtain ⟨zd, zm, zlast⟩ := upper_history h hm hU hud hdv hj hjd gj
  -- rank 4: the square gives the double above i
  have hq : (tiling (lapIter d Parity.blank) (i,0)).mate Side.north = m.opposite := by
    have k := (first_column_phase u v hu hv huv h16 h hW L R hb t A B i m hf hl d hud hdv).2
    rw [rd.2] at k
    exact k
  obtain ⟨im, id2⟩ := upper_square_double d A i m hadj hN hq zm ((hU d hud hdv).1.mpr rfl) (south d hud hdv rd.1)
  -- the state above i at rank 5
  have entry : ∀ s, u ≤ s → s < v → AtActiveRank u s 5 →
      d < s ∧ rotorOf (lapIter s Parity.blank (i,1)) ≠ r ∧ parity (lapIter s Parity.blank (i,1)) = 0 ∧
      (tiling (lapIter s Parity.blank) (i,1)).mate Side.south = m.opposite ∧
      OnGamma (lapIter s Parity.blank) ⟨(A,1),m⟩ := by
    intro s hs hsv hk
    obtain ⟨hlt, e⟩ := step d s 4 hud hdv hs hsv rd hk
    have e := e (i,1) (Int.le_refl 1)
    rw [id2] at e
    obtain ⟨x1, x2⟩ := even_double r _ ((hr d).mp im) (stageH1 Parity.blank blank_blockAligned d (i,1) id2)
    rw [← e] at x1 x2
    have eS : (tiling (lapIter s Parity.blank) (i,1)).mate Side.south = m.opposite := by
      rcases south_pair (tiling (lapIter s Parity.blank) (i,1)) m hm with ⟨c, -⟩ | ⟨c, -⟩
      · exact absurd ((hr s).mp c) x1
      · exact c
    exact ⟨hlt, x1, x2, eS, (link s).mpr (south_partner s (i,1) _ eS (south s hs hsv hk.1))⟩
  -- ranks 6 and 7
  have last : ∀ s, u ≤ s → s < v → (AtActiveRank u s 6 ∨ AtActiveRank u s 7) → RowOneLast A i m s := by
    intro s hs hsv hk
    obtain ⟨s5, a5, b5, c5, e5⟩ := he.2.1 5 (by omega)
    obtain ⟨h5, -, -, -, g5⟩ := entry s5 a5 b5 ⟨c5, e5⟩
    have h5s : s5 < s := hk.elim (fun k => rank_order he b5 hs ⟨c5, e5⟩ k (by omega))
      fun k => rank_order he b5 hs ⟨c5, e5⟩ k (by omega)
    have ha : ActiveLap s := hk.elim (fun k => k.1) fun k => k.1
    have hn := zlast s5 s h5 h5s hsv g5
    have hn' : ¬ OnGamma (lapIter s Parity.blank) ⟨(i,1),m.opposite⟩ := fun g => hn ((link s).mpr g)
    obtain ⟨x1, x2, x3⟩ := away s hs hsv ha hn'
    refine ⟨?_, hn', x1, x2, south s hs hsv ha, x3⟩
    rcases (hU s hs hsv).2.2 (by omega) with e | ⟨-, g, -⟩
    · exact e
    · exact absurd g hn
  intro s hs hsv
  refine ⟨fun hk => ?_, fun hk => ?_, last s hs hsv⟩
  · obtain rfl := rank_same he hs hsv hud hdv hk rd
    exact ⟨zd, zm, ((opposite_visits s (A,1) m).1.mp zd).2, id2, im, ((opposite_visits s (i,1) m).1.mp id2).2⟩
  · obtain ⟨hds, x1, x2, eS, g⟩ := entry s hs hsv hk
    obtain ⟨y1, y2⟩ : visitCount (lapIter s Parity.blank) (A,1) = 1 ∧
        (tiling (lapIter s Parity.blank) (A,1)).mate Side.south = m.opposite := by
      rcases (hU s hs hsv).2.2 (by omega) with e | ⟨e, -, -, e'⟩
      · exact absurd g ((visitCount_zero_iff _ _).mp e _)
      · exact ⟨e, e'⟩
    -- a single visit above i would leave the shared link used at rank 6
    have two : visitCount (lapIter s Parity.blank) (i,1) = 2 := by
      rcases used_visits s (i,1) Side.south (south s hs hsv hk.1) with e | e
      · exfalso
        obtain ⟨s6, a6, b6, c6, e6⟩ := he.2.1 6 (by omega)
        have k := (step s s6 5 hs hsv a6 b6 hk ⟨c6, e6⟩).2 (i,1) (Int.le_refl 1)
        rw [e] at k
        have w := even_single r _ x1 x2
        rw [← k] at w
        exact w ((hr s6).mp (last s6 a6 b6 (Or.inl ⟨c6, e6⟩)).2.2.2.1)
      · exact e
    exact ⟨y1, y2, g, two, eS, ((opposite_visits s (i,1) m).1.mp two).1⟩

/-- **The schedule.** For any witnesses L and R, derive the first active pair, its orientation, the crossing order and laps
a < b < c < d of the active ranks 4, 5, 6, 7. The first is the double at A, the third the double at B, and the cells above A
and i have the stated profiles. -/
theorem row_one_schedule (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R) :
    ∃ (t : Nat) (A B i : Int) (m : Side) (a b c d : Nat),
      FirstActivePair u v t A ∧ BoundaryLayout L R A B i m ∧
      FirstColumnVisits u v i m ∧ AABBAABB u v A B ∧
      u ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < v ∧
      RankedBoundaryDouble u v A m a 4 ∧ AtActiveRank u b 5 ∧
      RankedBoundaryDouble u v B m.opposite c 6 ∧ AtActiveRank u d 7 ∧
      RowOneFifth A i m a ∧ RowOneSixth A i m b ∧
      RowOneLast A i m c ∧ RowOneLast A i m d := by
  obtain ⟨t, A, B, i, m, a, c, hf, hl, hc, ho, -, rA, rB, -⟩ :=
    doubles_fifth_seventh u v hu hv huv h16 h hW L R hb
  have he := ho.2.1
  obtain ⟨b, ub, bv, ab, eb⟩ := he.2.1 5 (by omega)
  obtain ⟨d, ud, dv, ad, ed⟩ := he.2.1 7 (by omega)
  have rb : AtActiveRank u b 5 := ⟨ab, eb⟩
  have rd : AtActiveRank u d 7 := ⟨ad, ed⟩
  obtain ⟨⟨ua, av, -⟩, -, ra, -⟩ := id rA
  obtain ⟨⟨uc, cv, -⟩, -, rc, -⟩ := id rB
  have key := row_one_transitions u v hu hv huv h16 h hW L R hb t A B i m a hf hl rA
  exact ⟨t, A, B, i, m, a, b, c, d, hf, hl, hc, ho, ua,
    rank_order he av ub ra rb (by omega), rank_order he bv uc rb rc (by omega),
    rank_order he cv ud rc rd (by omega), dv, rA, rb, rB, rd,
    (key a ua av).1 ra, (key b ub bv).2.1 rb, (key c uc cv).2.2 (Or.inl rc), (key d ud dv).2.2 (Or.inr rd)⟩

end TurmiteLean.Highways.PlateauSixteenLap
