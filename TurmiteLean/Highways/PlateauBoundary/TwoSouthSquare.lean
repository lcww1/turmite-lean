import TurmiteLean.Highways.PlateauBoundary.OneLevelYInterface

/-!
# The upper square with two south uses

**Setting.** Laps of the blank LLRR history are absolute. I = z + 1 or I = z - 1, and m is the side of (z, 0) towards (I, 0). Put
H = (z, 1) and U = (I, 1). They share the edge f, which is the side m of H and the side `m.opposite` of U. The *free* sides are the
side `m.opposite` of H and the side m of U. The first and third results take a < c as the two south uses of H in [u, v).

**Results.**
* `two_south_square_doubles`: on the closed-open window [u, v), let H use south exactly at a and c and its free side at most there,
  let U use its free side only together with south, and let the rotors of H and of U at v be those at u. If the lower tiles pair
  north with the link and U uses south at a and at c, and U has south weight at least 7, then at both laps H and U pair south with m
  and U has a double visit.
* `south_between_upper_doubles` assumes that U pairs south with m and doubles at both a and c. On [a + 1, c), H uses neither south
  nor its free side, and U uses its free side only together with south. Then U has between one and four south uses there.
* `two_south_square_interior`: under the hypotheses of the first result, if a and c have opposite parity, the weight of the south
  side of U on [a + 1, c) is 2 or 4.

**Route.** At H and at U one rotor, K, pairs south with f, and the other, G, pairs south with the free side. `upperPot` is 0, 1 on one
block and 2, 1 on the other: on G and K at H, and on K and G at U. A lap changes it by its visits, up in the first block and
down in the second. If the end rotors agree, it changes by at most one. Let F and S count the uses of f and the south uses of U.
If H is in G at both a and c, its potential rises by at least 2. If H is in K at exactly one of them, F ≤ 3, U has a double in G at
that lap, and the potential of U gives S ≤ 6. Between a and c the potential of H gives F ≤ 2. That of U rises from 0 to 2, by at
most 2S and by at most 3F - S, so 1 ≤ S ≤ 4. The last result adds that on a lap using an edge its counter has the parity of the lap.

**Scope.** The columns must be adjacent. Either orientation is allowed. Only the third theorem requires opposite lap parities.
The side restrictions are hypotheses. No selected interface, fixed separation or count at the lower cells is assumed, and the
results leave occurrence open. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## The potential

`rise` and `rise_table` extend the private declarations of these names in TightSquare.lean, which adapt `pot` from
BalanceAndClosure.lean. `adj_horizontal` is copied from TightSquare.lean, `upper_link` restates the lemma there with indicators, and
`upper_lap` adapts `lap_profile` and `rise_step` there. -/

/-- The potential 0, 1 at the two symbols of the block b and 2, 1 at the two symbols of the other block. -/
private def rise (b : Rotor) (a : Symbol) : Nat :=
  match b with
  | .left => if a = 0 then 0 else if a = 2 then 2 else 1
  | .right => if a = 2 then 0 else if a = 0 then 2 else 1

private theorem rise_table : ∀ (b : Rotor) (a : Symbol), rise b a ≤ 2 ∧ ∀ k : Fin 3, (k.val = 2 → parity a = 0) →
    (rotorOf a = b → rise b (a + increment k.val) = rise b a + k.val) ∧
    (rotorOf a ≠ b → rise b (a + increment k.val) + k.val = rise b a) := by
  intro b
  cases b <;> decide

/-- Within one block the potential varies by at most one. -/
private theorem rise_close : ∀ (b : Rotor) (a a' : Symbol), rotorOf a = rotorOf a' → rise b a ≤ rise b a' + 1 := by
  intro b
  cases b <;> decide

/-- The potential of x before the lap at t. It is 0, 1 on the block pairing south with `m.opposite`. -/
private noncomputable def upperPot (x : Cell) (m : Side) (t : Nat) : Nat :=
  rise (rS (oddColour x) m.opposite) (lapIter t Parity.blank x)

private theorem upperPot_le (x : Cell) (m : Side) (t : Nat) : upperPot x m t ≤ 2 := (rise_table _ _).1

private theorem upperPot_close (x : Cell) (m : Side) (s t : Nat)
    (h : rotorOf (lapIter s Parity.blank x) = rotorOf (lapIter t Parity.blank x)) : upperPot x m s ≤ upperPot x m t + 1 :=
  rise_close _ _ _ h

/-- One lap at a cell. South is used as often as its partner, and the visits raise or lower the potential. -/
private theorem upper_lap (t : Nat) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    ((tiling (lapIter t Parity.blank) x).mate Side.south = m.opposite ∧
      ind t 0 ⟨x,m.opposite⟩ = ind t 0 ⟨x,Side.south⟩ ∧
      upperPot x m (t+1) = upperPot x m t + ind t 0 ⟨x,m⟩ + ind t 0 ⟨x,Side.south⟩) ∨
    ((tiling (lapIter t Parity.blank) x).mate Side.south = m ∧
      ind t 0 ⟨x,m⟩ = ind t 0 ⟨x,Side.south⟩ ∧
      upperPot x m (t+1) + ind t 0 ⟨x,m.opposite⟩ + ind t 0 ⟨x,Side.south⟩ = upperPot x m t) := by
  have table : ∀ (col : Bool) (r : Rotor) (m : Side), (m = Side.east ∨ m = Side.west) →
      (r = rS col m.opposite ∧ (Tile.ofRotor col r).mate Side.south = m.opposite) ∨
      (r ≠ rS col m.opposite ∧ (Tile.ofRotor col r).mate Side.south = m) := by
    intro col r m hm
    rcases hm with rfl | rfl <;> cases col <;> cases r <;> decide
  have hv := ind_opp t 0 x m
  have hS : ind t 0 ⟨x,(tiling (lapIter t Parity.blank) x).mate Side.south⟩ = ind t 0 ⟨x,Side.south⟩ :=
    gammaIndicator_mate _ x Side.south
  have step : lapIter (t+1) Parity.blank x = lapIter t Parity.blank x + increment (vis t 0 x) := symbol_step t 0 x
  have k := (rise_table (rS (oddColour x) m.opposite) (lapIter t Parity.blank x)).2
    ⟨vis t 0 x, Nat.lt_succ_of_le (visitCount_le_two _ x)⟩ (stageH1 Parity.blank blank_blockAligned t x)
  unfold upperPot
  rw [step]
  rcases table (oddColour x) (rotorOf (lapIter t Parity.blank x)) m hm with ⟨r, s⟩ | ⟨r, s⟩
  · have s' : (tiling (lapIter t Parity.blank) x).mate Side.south = m.opposite := s
    have k' := k.1 r
    rw [s'] at hS
    simp only at k'
    exact Or.inl ⟨s', hS, by omega⟩
  · have s' : (tiling (lapIter t Parity.blank) x).mate Side.south = m := s
    have k' := k.2 r
    rw [s'] at hS
    simp only at k'
    exact Or.inr ⟨s', hS, by omega⟩

private theorem adj_horizontal {i z : Int} {m : Side} (hadj : (i = z+1 ∧ m = Side.east) ∨ (i = z-1 ∧ m = Side.west)) :
    m = Side.east ∨ m = Side.west := hadj.elim (fun e => Or.inl e.2) fun e => Or.inr e.2

private theorem side_ne (m : Side) : m ≠ m.opposite := by cases m <;> decide

/-- The side f joins the two upper cells. -/
private theorem upper_link {i z : Int} {m : Side} (hadj : (i = z+1 ∧ m = Side.east) ∨ (i = z-1 ∧ m = Side.west)) (t : Nat) :
    ind t 0 ⟨(i,1),m.opposite⟩ = ind t 0 ⟨(z,1),m⟩ := by
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ind_cross t 0 ⟨(z,1),Side.east⟩
  · exact ind_cross t 0 ⟨(z,1),Side.west⟩

private theorem ind_free {x : Cell} {s : Side} {t : Nat}
    (h : OnGamma (lapIter t Parity.blank) ⟨x,s⟩ → OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩) :
    ind t 0 ⟨x,s⟩ ≤ ind t 0 ⟨x,Side.south⟩ := by
  have l := ind_le_one t 0 ⟨x,s⟩
  by_cases e : ind t 0 ⟨x,s⟩ = 1
  · have k := (ind_one_iff t 0 ⟨x,Side.south⟩).mpr (h ((ind_one_iff t 0 ⟨x,s⟩).mp e))
    omega
  · omega

private theorem indSum_next (u n : Nat) (p : LatticeHalfEdge) : indSum u p (n+1) = indSum u p n + ind (u+n) 0 p := rfl

/-! ## The two endpoints -/

/-- One if the lap p is before t, and zero otherwise. -/
private def past (p t : Nat) : Nat := if p < t then 1 else 0

private theorem past_one {p t : Nat} (h : p < t) : past p t = 1 := ite_eq_left h

private theorem past_zero {p t : Nat} (h : t ≤ p) : past p t = 0 := ite_eq_right (by omega)

private theorem past_next (p t : Nat) : (t = p ∧ past p t = 0 ∧ past p (t+1) = 1) ∨ (t ≠ p ∧ past p (t+1) = past p t) := by
  rcases Nat.lt_trichotomy t p with g | g | g
  · exact Or.inr ⟨by omega, by rw [past_zero (by omega), past_zero (by omega)]⟩
  · exact Or.inl ⟨g, past_zero (by omega), past_one (by omega)⟩
  · exact Or.inr ⟨by omega, by rw [past_one (by omega), past_one (by omega)]⟩

/-- H cannot pair south with the free side at both of its south uses. -/
private theorem not_both_free (u v p q : Nat) (z : Int) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hp : u ≤ p) (hpv : p < v) (hq : u ≤ q) (hqv : q < v) (hpq : p ≠ q)
    (hH : rotorOf (lapIter v Parity.blank (z,1)) = rotorOf (lapIter u Parity.blank (z,1)))
    (hS : ∀ t, u ≤ t → t < v → (OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ↔ t = p ∨ t = q))
    (hF : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ → t = p ∨ t = q)
    (ep : (tiling (lapIter p Parity.blank) (z,1)).mate Side.south = m.opposite)
    (eq : (tiling (lapIter q Parity.blank) (z,1)).mate Side.south = m.opposite) : False := by
  have sum : ∀ n, u + n ≤ v → upperPot (z,1) m u + past p (u+n) + past q (u+n) ≤ upperPot (z,1) m (u+n) := by
    intro n
    induction n with
    | zero =>
      intro _
      have e1 := past_zero (p := p) (t := u+0) (by omega)
      have e2 := past_zero (p := q) (t := u+0) (by omega)
      have e3 : upperPot (z,1) m (u+0) = upperPot (z,1) m u := rfl
      omega
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      have h1 : u ≤ u + n := by omega
      have h2 : u + n < v := by omega
      rw [← Nat.add_assoc]
      have sS := hS (u+n) h1 h2
      have sF := hF (u+n) h1 h2
      have l := upper_lap (u+n) (z,1) m hm
      have pp := past_next p (u+n)
      have pq := past_next q (u+n)
      by_cases g : u + n = p ∨ u + n = q
      · have s1 := (ind_one_iff (u+n) 0 ⟨(z,1),Side.south⟩).mpr (sS.mpr g)
        have e : (tiling (lapIter (u+n) Parity.blank) (z,1)).mate Side.south = m.opposite := by
          rcases g with g | g <;> rw [g] <;> assumption
        rcases l with ⟨-, -, l⟩ | ⟨e', -⟩
        · omega
        · exact absurd (e'.symm.trans e) (side_ne m)
      · have s0 := (ind_zero_iff (u+n) 0 ⟨(z,1),Side.south⟩).mpr fun k => g (sS.mp k)
        have f0 := (ind_zero_iff (u+n) 0 ⟨(z,1),m.opposite⟩).mpr fun k => g (sF k)
        rcases l with ⟨-, -, l⟩ | ⟨-, -, l⟩ <;> omega
  have k := sum (v-u) (by omega)
  rw [Nat.add_sub_cancel' (by omega : u ≤ v), past_one hpv, past_one hqv] at k
  have := upperPot_close (z,1) m v u hH
  omega

/-- If H pairs south with f at p and with the free side at q, and U has a double pairing south with m at p, then U has south weight
at most 6. -/
private theorem one_shared_bound (u v p q : Nat) (I z : Int) (m : Side)
    (hadj : (I = z+1 ∧ m = Side.east) ∨ (I = z-1 ∧ m = Side.west))
    (hp : u ≤ p) (hpv : p < v) (hq : u ≤ q) (hqv : q < v) (hpq : p ≠ q)
    (hH : rotorOf (lapIter v Parity.blank (z,1)) = rotorOf (lapIter u Parity.blank (z,1)))
    (hU : rotorOf (lapIter v Parity.blank (I,1)) = rotorOf (lapIter u Parity.blank (I,1)))
    (hS : ∀ t, u ≤ t → t < v → (OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ↔ t = p ∨ t = q))
    (hF : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ → t = p ∨ t = q)
    (hG : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(I,1),m⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(I,1),Side.south⟩)
    (ep : (tiling (lapIter p Parity.blank) (z,1)).mate Side.south = m)
    (eq : (tiling (lapIter q Parity.blank) (z,1)).mate Side.south = m.opposite)
    (dU : (tiling (lapIter p Parity.blank) (I,1)).mate Side.south = m)
    (dV : visitCount (lapIter p Parity.blank) (I,1) = 2) :
    edgeWeight u v ⟨(I,1),Side.south⟩ ≤ 6 := by
  have hm := adj_horizontal hadj
  -- the first line bounds the uses of f by the potential of H, the second the south uses of U by those of f
  have sum : ∀ n, u + n ≤ v →
      upperPot (z,1) m u + indSum u ⟨(z,1),m⟩ n + past q (u+n) ≤ upperPot (z,1) m (u+n) + 3 * past p (u+n) ∧
      indSum u ⟨(I,1),Side.south⟩ n + upperPot (I,1) m (u+n) + 4 * past p (u+n) ≤
        upperPot (I,1) m u + 3 * indSum u ⟨(z,1),m⟩ n := by
    intro n
    induction n with
    | zero =>
      intro _
      have e1 := past_zero (p := p) (t := u+0) (by omega)
      have e2 := past_zero (p := q) (t := u+0) (by omega)
      have e3 : upperPot (z,1) m (u+0) = upperPot (z,1) m u := rfl
      have e3' : upperPot (I,1) m (u+0) = upperPot (I,1) m u := rfl
      have e4 : ∀ r, indSum u r 0 = 0 := fun _ => rfl
      rw [e4, e4]
      omega
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h1 : u ≤ u + n := by omega
      have h2 : u + n < v := by omega
      rw [← Nat.add_assoc, indSum_next, indSum_next]
      have sS := hS (u+n) h1 h2
      have sF := hF (u+n) h1 h2
      have free := ind_free (hG (u+n) h1 h2)
      have link := upper_link hadj (u+n)
      have lH := upper_lap (u+n) (z,1) m hm
      have lU := upper_lap (u+n) (I,1) m hm
      have b1 := ind_le_one (u+n) 0 ⟨(z,1),m.opposite⟩
      have b2 := ind_le_one (u+n) 0 ⟨(I,1),Side.south⟩
      have pp := past_next p (u+n)
      have pq := past_next q (u+n)
      by_cases gp : u + n = p
      · have s1 := (ind_one_iff (u+n) 0 ⟨(z,1),Side.south⟩).mpr (sS.mpr (Or.inl gp))
        have vU : ind (u+n) 0 ⟨(I,1),m⟩ + ind (u+n) 0 ⟨(I,1),m.opposite⟩ = 2 := by
          rw [← dV, ← gp]
          exact ind_opp (u+n) 0 (I,1) m
        rw [← gp] at ep dU
        rcases lH with ⟨e, -⟩ | ⟨-, lH1, lH2⟩
        · exact absurd (ep.symm.trans e) (side_ne m)
        rcases lU with ⟨e, -⟩ | ⟨-, lU1, lU2⟩
        · exact absurd (dU.symm.trans e) (side_ne m)
        clear sS sF
        constructor <;> omega
      · have hh : upperPot (z,1) m (u+n) + ind (u+n) 0 ⟨(z,1),m⟩ + (past q (u+n+1) - past q (u+n)) ≤
            upperPot (z,1) m (u+n+1) := by
          by_cases gq : u + n = q
          · have s1 := (ind_one_iff (u+n) 0 ⟨(z,1),Side.south⟩).mpr (sS.mpr (Or.inr gq))
            rw [← gq] at eq
            rcases lH with ⟨-, -, lH⟩ | ⟨e, -⟩
            · omega
            · exact absurd (e.symm.trans eq) (side_ne m)
          · have g : ¬ (u + n = p ∨ u + n = q) := fun g => g.elim gp gq
            have s0 := (ind_zero_iff (u+n) 0 ⟨(z,1),Side.south⟩).mpr fun k => g (sS.mp k)
            have f0 := (ind_zero_iff (u+n) 0 ⟨(z,1),m.opposite⟩).mpr fun k => g (sF k)
            rcases lH with ⟨-, -, lH⟩ | ⟨-, lH1, lH⟩ <;> omega
        clear sS sF lH
        rcases lU with ⟨-, lU1, lU2⟩ | ⟨-, lU1, lU2⟩ <;> constructor <;> omega
  have hle : u ≤ v := by omega
  have k := sum (v-u) (by omega)
  rw [Nat.add_sub_cancel' hle, past_one hpv, past_one hqv, ← edgeWeight_eq u v hle ⟨(I,1),Side.south⟩] at k
  have c1 := upperPot_close (z,1) m v u hH
  have c2 := upperPot_close (I,1) m u v hU.symm
  omega

/-- **The two doubles.** Let H = (z, 1) use south on [u, v) exactly at a and c and its free side at most there, and let U = (I, 1) use
its free side only together with south. If the rotors of H and U at v are those at u, the lower tiles pair north with the link at
a and c, U uses south at both laps and U has south weight at least 7, then at both laps H and U pair south with m and U has a
double visit. -/
theorem two_south_square_doubles (u v a c : Nat) (I z : Int) (m : Side)
    (ha : u ≤ a) (hac : a < c) (hc : c < v)
    (hadj : (I = z+1 ∧ m = Side.east) ∨ (I = z-1 ∧ m = Side.west))
    (hH : rotorOf (lapIter v Parity.blank (z,1)) = rotorOf (lapIter u Parity.blank (z,1)))
    (hU : rotorOf (lapIter v Parity.blank (I,1)) = rotorOf (lapIter u Parity.blank (I,1)))
    (hS : ∀ t, u ≤ t → t < v →
      (OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ↔ t = a ∨ t = c))
    (hF : ∀ t, u ≤ t → t < v →
      OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ → t = a ∨ t = c)
    (hG : ∀ t, u ≤ t → t < v →
      OnGamma (lapIter t Parity.blank) ⟨(I,1),m⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(I,1),Side.south⟩)
    (hends : ∀ t : Nat, t = a ∨ t = c →
      (tiling (lapIter t Parity.blank) (z,0)).mate Side.north = m ∧
      (tiling (lapIter t Parity.blank) (I,0)).mate Side.north = m.opposite ∧
      OnGamma (lapIter t Parity.blank) ⟨(I,1),Side.south⟩)
    (hw : 7 ≤ edgeWeight u v ⟨(I,1),Side.south⟩) :
    ∀ t : Nat, t = a ∨ t = c →
      (tiling (lapIter t Parity.blank) (z,1)).mate Side.south = m ∧
      (tiling (lapIter t Parity.blank) (I,1)).mate Side.south = m ∧
      visitCount (lapIter t Parity.blank) (I,1) = 2 := by
  have hm := adj_horizontal hadj
  have hav : a < v := by omega
  have huc : u ≤ c := by omega
  have square : ∀ t : Nat, t = a ∨ t = c → (tiling (lapIter t Parity.blank) (z,1)).mate Side.south = m →
      (tiling (lapIter t Parity.blank) (I,1)).mate Side.south = m ∧ visitCount (lapIter t Parity.blank) (I,1) = 2 := by
    intro t ht e
    obtain ⟨hZ, hI, gU⟩ := hends t ht
    exact upper_square_double t z I m hadj hZ hI e ((hS t (by omega) (by omega)).mpr ht) gU
  have pair : ∀ t, (tiling (lapIter t Parity.blank) (z,1)).mate Side.south = m ∨
      (tiling (lapIter t Parity.blank) (z,1)).mate Side.south = m.opposite := fun t =>
    (upper_lap t (z,1) m hm).elim (fun e => Or.inr e.1) fun e => Or.inl e.1
  have both : (tiling (lapIter a Parity.blank) (z,1)).mate Side.south = m ∧
      (tiling (lapIter c Parity.blank) (z,1)).mate Side.south = m := by
    rcases pair a with e1 | e1 <;> rcases pair c with e2 | e2
    · exact ⟨e1, e2⟩
    · exfalso
      obtain ⟨d1, d2⟩ := square a (Or.inl rfl) e1
      have := one_shared_bound u v a c I z m hadj ha hav huc hc (by omega) hH hU hS hF hG e1 e2 d1 d2
      omega
    · exfalso
      obtain ⟨d1, d2⟩ := square c (Or.inr rfl) e2
      have := one_shared_bound u v c a I z m hadj huc hc ha hav (by omega) hH hU
        (fun t h1 h2 => (hS t h1 h2).trans Or.comm) (fun t h1 h2 g => (hF t h1 h2 g).symm) hG e2 e1 d1 d2
      omega
    · exact (not_both_free u v a c z m hm ha hav huc hc (by omega) hH hS hF e1 e2).elim
  intro t ht
  have e : (tiling (lapIter t Parity.blank) (z,1)).mate Side.south = m := by
    rcases ht with rfl | rfl
    · exact both.1
    · exact both.2
  exact ⟨e, square t ht e⟩

/-! ## Between the two doubles -/

/-- A double visit pairing south with m takes the potential from 2 to 0. -/
private theorem double_pot (t : Nat) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (e : (tiling (lapIter t Parity.blank) x).mate Side.south = m) (d : visitCount (lapIter t Parity.blank) x = 2) :
    upperPot x m t = 2 ∧ upperPot x m (t+1) = 0 := by
  have hv : ind t 0 ⟨x,m⟩ + ind t 0 ⟨x,m.opposite⟩ = 2 := by
    rw [← d]
    exact ind_opp t 0 x m
  have l := upperPot_le x m t
  rcases upper_lap t x m hm with ⟨e', -⟩ | ⟨-, k1, k2⟩
  · exact absurd (e.symm.trans e') (side_ne m)
  · omega

/-- **The strict interval.** Let U = (I, 1) pair south with m and have a double visit at a and at c. If strictly between them
H = (z, 1) uses neither south nor its free side, and U uses its free side only together with south, then U has at least one and at
most four south uses on the laps a + 1, …, c - 1. No return data are assumed. -/
theorem south_between_upper_doubles (a c : Nat) (I z : Int) (m : Side)
    (hac : a < c)
    (hadj : (I = z+1 ∧ m = Side.east) ∨ (I = z-1 ∧ m = Side.west))
    (hends : ∀ t : Nat, t = a ∨ t = c →
      (tiling (lapIter t Parity.blank) (I,1)).mate Side.south = m ∧
      visitCount (lapIter t Parity.blank) (I,1) = 2)
    (hquiet : ∀ t, a < t → t < c →
      ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ∧
      ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩)
    (hG : ∀ t, a < t → t < c →
      OnGamma (lapIter t Parity.blank) ⟨(I,1),m⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(I,1),Side.south⟩) :
    1 ≤ edgeWeight (a+1) c ⟨(I,1),Side.south⟩ ∧
    edgeWeight (a+1) c ⟨(I,1),Side.south⟩ ≤ 4 := by
  have hm := adj_horizontal hadj
  -- the uses of f are bounded by the potential of H, and the potential of U by its south uses and by those of f
  have sum : ∀ n, a + 1 + n ≤ c →
      upperPot (z,1) m (a+1) + indSum (a+1) ⟨(z,1),m⟩ n ≤ upperPot (z,1) m (a+1+n) ∧
      upperPot (I,1) m (a+1+n) ≤ upperPot (I,1) m (a+1) + 2 * indSum (a+1) ⟨(I,1),Side.south⟩ n ∧
      indSum (a+1) ⟨(I,1),Side.south⟩ n + upperPot (I,1) m (a+1+n) ≤
        upperPot (I,1) m (a+1) + 3 * indSum (a+1) ⟨(z,1),m⟩ n := by
    intro n
    induction n with
    | zero =>
      intro _
      have e3 : upperPot (z,1) m (a+1+0) = upperPot (z,1) m (a+1) := rfl
      have e3' : upperPot (I,1) m (a+1+0) = upperPot (I,1) m (a+1) := rfl
      have e4 : ∀ r, indSum (a+1) r 0 = 0 := fun _ => rfl
      rw [e4, e4]
      omega
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have h1 : a < a + 1 + n := by omega
      have h2 : a + 1 + n < c := by omega
      rw [← Nat.add_assoc, indSum_next, indSum_next]
      obtain ⟨q1, q2⟩ := hquiet _ h1 h2
      have s0 := (ind_zero_iff (a+1+n) 0 ⟨(z,1),Side.south⟩).mpr q1
      have f0 := (ind_zero_iff (a+1+n) 0 ⟨(z,1),m.opposite⟩).mpr q2
      have free := ind_free (hG _ h1 h2)
      have link := upper_link hadj (a+1+n)
      have hh : upperPot (z,1) m (a+1+n) + ind (a+1+n) 0 ⟨(z,1),m⟩ ≤ upperPot (z,1) m (a+1+n+1) := by
        rcases upper_lap (a+1+n) (z,1) m hm with ⟨-, -, l⟩ | ⟨-, l1, l⟩ <;> omega
      rcases upper_lap (a+1+n) (I,1) m hm with ⟨-, l1, l2⟩ | ⟨-, l1, l2⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  have hle : a + 1 ≤ c := hac
  have k := sum (c-(a+1)) (by omega)
  rw [Nat.add_sub_cancel' hle, ← edgeWeight_eq (a+1) c hle ⟨(I,1),Side.south⟩] at k
  have p1 := (double_pot a (I,1) m hm (hends a (Or.inl rfl)).1 (hends a (Or.inl rfl)).2).2
  have p2 := (double_pot c (I,1) m hm (hends c (Or.inr rfl)).1 (hends c (Or.inr rfl)).2).1
  have cap := upperPot_le (z,1) m c
  omega

/-- **The interior weight.** Under the hypotheses of `two_south_square_doubles`, if a and c have opposite parity, then U = (I, 1) has
exactly two or exactly four south uses on the strict interval a + 1, …, c - 1. Neither value is excluded here. -/
theorem two_south_square_interior (u v a c : Nat) (I z : Int) (m : Side)
    (ha : u ≤ a) (hac : a < c) (hc : c < v)
    (hadj : (I = z+1 ∧ m = Side.east) ∨ (I = z-1 ∧ m = Side.west))
    (hH : rotorOf (lapIter v Parity.blank (z,1)) = rotorOf (lapIter u Parity.blank (z,1)))
    (hU : rotorOf (lapIter v Parity.blank (I,1)) = rotorOf (lapIter u Parity.blank (I,1)))
    (hS : ∀ t, u ≤ t → t < v →
      (OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ↔ t = a ∨ t = c))
    (hF : ∀ t, u ≤ t → t < v →
      OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ → t = a ∨ t = c)
    (hG : ∀ t, u ≤ t → t < v →
      OnGamma (lapIter t Parity.blank) ⟨(I,1),m⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(I,1),Side.south⟩)
    (hends : ∀ t : Nat, t = a ∨ t = c →
      (tiling (lapIter t Parity.blank) (z,0)).mate Side.north = m ∧
      (tiling (lapIter t Parity.blank) (I,0)).mate Side.north = m.opposite ∧
      OnGamma (lapIter t Parity.blank) ⟨(I,1),Side.south⟩)
    (hw : 7 ≤ edgeWeight u v ⟨(I,1),Side.south⟩)
    (hpar : a % 2 ≠ c % 2) :
    edgeWeight (a+1) c ⟨(I,1),Side.south⟩ = 2 ∨
    edgeWeight (a+1) c ⟨(I,1),Side.south⟩ = 4 := by
  have d := two_south_square_doubles u v a c I z m ha hac hc hadj hH hU hS hF hG hends hw
  have b := south_between_upper_doubles a c I z m hac hadj (fun t ht => (d t ht).2)
    (fun t h1 h2 => ⟨fun g => by have := (hS t (by omega) (by omega)).mp g; omega,
      fun g => by have := hF t (by omega) (by omega) g; omega⟩)
    (fun t h1 h2 => hG t (by omega) (by omega))
  have ga := (hends a (Or.inl rfl)).2.2
  have pa := countAt_mod_two_on_gamma a _ ga
  have pc := countAt_mod_two_on_gamma c _ (hends c (Or.inr rfl)).2.2
  have s := countAt_step a ⟨(I,1),Side.south⟩
  have i1 := (ind_one_iff a 0 ⟨(I,1),Side.south⟩).mpr ga
  have w := countAt_add_edgeWeight (show a+1 ≤ c from hac) ⟨(I,1),Side.south⟩
  omega

end TurmiteLean.Highways.PlateauBoundary
