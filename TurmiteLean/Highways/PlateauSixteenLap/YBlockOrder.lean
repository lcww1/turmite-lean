import TurmiteLean.Highways.PlateauSixteenLap.PairAndGroup

/-!
# The visits to the light neighbour and the order of the five B blocks at W = 20

**Conditional scope.** `u` and `v` = u + 16 are odd returns of the actual blank history with equal return data, and the two
horizontal weights of O = (0, 0) over [u, v) have the sum W = 20. All statements about the history are necessary conditions
on such a hypothetical pair. It is not shown that one exists or that none does. No periodicity or symmetry of the history,
first contact, terminality or separation bound is assumed, and no stage is evaluated.

**Cells and sides.** b is the rotor of the heavier side of O, the side of weight 12. A is the block b and B is `otherBlock b`,
X = `pairCell b` is the neighbour on the heavier side and Y = `lightCell b` the opposite one. South and north are the
physical sides of Y. p is the mark with a double mate and P its pair, r the mark with a single mate and R its four-lap group,
as in `PairAndGroup`.

**Index.** `prLap u v p k` is the lap k places after the even lap of P in the cyclic order of [u, v), where u follows
v - 1. So P has the offsets 0 and 1, and p itself has the offset p % 2. Put a = `splitStart p`, which is 2 for even p and 4
for odd p. The symbols are followed from offset 0 to offset 15 only.

**The schedule.** N and S are single visits to Y through its north and its south side, s and d are one and two visits to O.

  offset     0, 1      a, a+1     a+4       a+7       a+10, a+11    the other eight
  Y          N N       S S        N         N         S S           not visited
  O          d d       s s        d         d         s s           s
  block at O A, B *    B          B         B         B             A

  * p starts in B and its mate in A: the order is B, A for even p and A, B for odd p.

* Each visit to Y uses its inward side and none uses its outward side. From the first S after P the visits read
  S S N N S S N N cyclically. This is the order of the visits; consecutive visits need not be consecutive laps.
* The five B blocks at O are p, the pair a, a+1, the lap a+4, the lap a+7 and the pair a+10, a+11.
* R occupies the offsets a+4, ..., a+7, so it starts at offset 6 for even p and at 8 for odd p. Its endpoints are its two
  double visits from B; the third one in [u, v) is p. The parity of r is not restricted.

**Results.** `prLap_window` is the arithmetic of the index. `twenty_y_lap` describes Y on a single lap and does not use the
position of R. `twenty_y_order_of_layout` derives the schedule for a given b, p and r with the results of `PairAndGroup`.
`twenty_y_block_order` has only the return, separation and W hypotheses, and supplies b, the two marks and their roles.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- The lap at the cyclic offset k from the even lap of the pair of p, as an absolute lap in [u, u + 16). -/
def prLap (u v p k : Nat) : Nat :=
  u + (((if p % 2 = 0 then p else mirrorMate u v p) - u + k) % 16)

/-- The offset of the first south visit to Y after the pair of p: 2 for even p and 4 for odd p. -/
def splitStart (p : Nat) : Nat := 2 + 2 * (p % 2)

/-- The neighbour of the origin opposite to `pairCell b`. -/
def lightCell (b : Rotor) : Cell := pairCell (otherBlock b)

/-- The position of the group of r, the seven laps that start with the origin in the block `otherBlock b`, with their
symbols and visit counts, and the completeness of this list and of the list of the four double visits. -/
def FiveBBlocks (u v : Nat) (b : Rotor) (p r : Nat) : Prop :=
  let L := prLap u v p
  let a := splitStart p
  (∀ j, j < 4 → groupLap u r j = L (a + 4 + j)) ∧
  GroupVisit (0,0) (otherBlock b) 0 2 (L (p % 2)) ∧
  GroupVisit (0,0) (otherBlock b) 0 1 (L a) ∧
  GroupVisit (0,0) (otherBlock b) 1 1 (L (a + 1)) ∧
  GroupVisit (0,0) (otherBlock b) 0 2 (L (a + 4)) ∧
  GroupVisit (0,0) (otherBlock b) 0 2 (L (a + 7)) ∧
  GroupVisit (0,0) (otherBlock b) 0 1 (L (a + 10)) ∧
  GroupVisit (0,0) (otherBlock b) 1 1 (L (a + 11)) ∧
  (∀ k, k < 16 →
    (rotorOf (lapIter (L k) Parity.blank (0,0)) = otherBlock b ↔
      k = p % 2 ∨ k = a ∨ k = a + 1 ∨ k = a + 4 ∨ k = a + 7 ∨ k = a + 10 ∨ k = a + 11) ∧
    (visitCount (lapIter (L k) Parity.blank) (0,0) = 2 ↔
      k = 0 ∨ k = 1 ∨ k = a + 4 ∨ k = a + 7))

/-- The visits to `lightCell b` at all sixteen offsets: at most one, inward, through the north side exactly on the laps that
visit the origin twice and through the south side exactly on those that visit it once from `otherBlock b`. -/
def YVisitPattern (u v : Nat) (b : Rotor) (p : Nat) : Prop :=
  let L := prLap u v p
  let a := splitStart p
  ∀ k, k < 16 →
    let σ := lapIter (L k) Parity.blank
    let y := lightCell b
    visitCount σ y ≤ 1 ∧
    ¬OnGamma σ ⟨y, pairSide (otherBlock b)⟩ ∧
    (OnGamma σ ⟨y, (pairSide (otherBlock b)).opposite⟩ ↔ visitCount σ y = 1) ∧
    (OnGamma σ ⟨y, Side.north⟩ ↔ k = 0 ∨ k = 1 ∨ k = a + 4 ∨ k = a + 7) ∧
    (OnGamma σ ⟨y, Side.south⟩ ↔ k = a ∨ k = a + 1 ∨ k = a + 10 ∨ k = a + 11) ∧
    (OnGamma σ ⟨y, Side.north⟩ ↔ visitCount σ (0,0) = 2) ∧
    (OnGamma σ ⟨y, Side.south⟩ ↔
      rotorOf (σ (0,0)) = otherBlock b ∧ visitCount σ (0,0) = 1)

/-! ## The cyclic index -/

/-- The even lap of the pair of p lies in the window. The offset p % 2 leads to p, the other one to its mate. -/
private theorem start_facts (u v : Nat) (hu : u % 2 = 1) (h16 : v = u + 16) (p : Nat) (hp : u ≤ p) (hpv : p < v) :
    ∃ d, d < 16 ∧ (∀ k, prLap u v p k = u + (d + k) % 16) ∧ u + (d + p % 2) % 16 = p ∧
      u + (d + (1 - p % 2)) % 16 = mirrorMate u v p := by
  subst h16
  refine ⟨(if p % 2 = 0 then p else mirrorMate u (u+16) p) - u, ?_, fun k => rfl, ?_, ?_⟩ <;>
    unfold mirrorMate <;> split <;> (try split) <;> omega

/-- **The index.** The offsets 0, ..., 15 enumerate [u, v) without repetition, the next offset is the cyclic successor, and
the offsets 0 and 1 are p and its mate, in the order given by the parity of p. -/
theorem prLap_window (u v : Nat) (hu : u % 2 = 1) (h16 : v = u + 16)
    (p : Nat) (hp : u ≤ p) (hpv : p < v) :
    (∀ k, u ≤ prLap u v p k ∧ prLap u v p k < v) ∧
    (∀ i j, i < 16 → j < 16 → prLap u v p i = prLap u v p j → i = j) ∧
    (∀ t, u ≤ t → t < v → ∃ k, k < 16 ∧ prLap u v p k = t) ∧
    (∀ k, prLap u v p (k+1) =
      if prLap u v p k + 1 = v then u else prLap u v p k + 1) ∧
    prLap u v p (p % 2) = p ∧ prLap u v p (1 - p % 2) = mirrorMate u v p := by
  obtain ⟨d, hd, hL, h1, h2⟩ := start_facts u v hu h16 p hp hpv
  refine ⟨fun k => ?_, fun i j hi hj e => ?_, fun t ht htv => ⟨(t - u + 16 - d) % 16, by omega, ?_⟩, fun k => ?_, ?_, ?_⟩
  · rw [hL]; omega
  · rw [hL, hL] at e; omega
  · rw [hL]; omega
  · rw [hL, hL]; split <;> omega
  · rw [hL]; exact h1
  · rw [hL]; exact h2

/-! ## Residues relative to the block b -/

/-- The symbol relative to the block b: 0, 1 in the block b and 2, 3 in the other block. -/
private def res (b : Rotor) (a : Symbol) : Nat := (a.val + (if b = .left then 0 else 2)) % 4

private theorem res_table : ∀ (b : Rotor) (a : Symbol), res b a < 4 ∧ (res b a < 2 → rotorOf a = b) ∧
    (rotorOf a = otherBlock b ↔ 2 ≤ res b a) ∧ res b a % 2 = a.val % 2 := by
  intro b
  cases b <;> decide

private theorem res_add : ∀ (b : Rotor) (a : Symbol) (m : Fin 3),
    res b (a + increment m.val) = (res b a + m.val) % 4 := by
  intro b
  cases b <;> decide

private theorem res_step (b : Rotor) (t : Nat) (x : Cell) : res b (lapIter (t+1) Parity.blank x) =
    (res b (lapIter t Parity.blank x) + visitCount (lapIter t Parity.blank) x) % 4 := by
  have e : lapIter (t+1) Parity.blank x =
      lapIter t Parity.blank x + increment (visitCount (lapIter t Parity.blank) x) := symbol_step t 0 x
  rw [e]
  exact res_add b _ ⟨_, Nat.lt_succ_of_le (visitCount_le_two _ _)⟩

/-- At a cell of row zero off the return mask the symbol at v is that at u. -/
private theorem join_symbol (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int)
    (hi : i = 0 ∨ i = 1 ∨ i = -1) : lapIter v Parity.blank (i,0) = lapIter u Parity.blank (i,0) := by
  rw [field_eq_toggle u v hu hv h]
  refine toggleOn_of_not _ fun hx => ?_
  have k := mask_ne u v hu hv h i hx
  omega

/-- The residue at the cyclic successor. -/
private theorem next_res (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (b : Rotor)
    (x : Cell) (hx : ∃ i : Int, (i = 0 ∨ i = 1 ∨ i = -1) ∧ x = (i,0)) (s : Nat) :
    res b (lapIter (if s + 1 = v then u else s + 1) Parity.blank x) =
      (res b (lapIter s Parity.blank x) + visitCount (lapIter s Parity.blank) x) % 4 := by
  obtain ⟨i, hi, rfl⟩ := hx
  split
  · next e => rw [← join_symbol u v hu hv h i hi, ← e]; exact res_step b s _
  · exact res_step b s _

private theorem light_column (b : Rotor) : ∃ i : Int, (i = 0 ∨ i = 1 ∨ i = -1) ∧ lightCell b = (i,0) := by
  cases b
  · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨-1, Or.inr (Or.inr rfl), rfl⟩

/-! ## One lap at the light neighbour -/

private theorem origin_same (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) b).mate Side.south = pairSide b := by cases b <;> decide

private theorem origin_other (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) (otherBlock b)).mate Side.south = pairSide (otherBlock b) := by cases b <;> decide

/-- In the block b the south side of Y is paired with its outward side. -/
private theorem light_same (b : Rotor) :
    (Tile.ofRotor (oddColour (lightCell b)) b).mate Side.south = pairSide (otherBlock b) := by cases b <;> decide

/-- In the other block the south side of Y is paired with its inward side. -/
private theorem light_other (b : Rotor) :
    (Tile.ofRotor (oddColour (lightCell b)) (otherBlock b)).mate Side.south = (pairSide (otherBlock b)).opposite := by
  cases b <;> decide

private theorem side_opposite (b : Rotor) : (pairSide b).opposite = pairSide (otherBlock b) := by cases b <;> rfl

private theorem light_edge (b : Rotor) :
    cross ⟨(0,0), pairSide (otherBlock b)⟩ = ⟨lightCell b, (pairSide (otherBlock b)).opposite⟩ := by cases b <;> rfl

private theorem ind_congr {s t : Nat} {p q : LatticeHalfEdge}
    (h : OnGamma (lapIter s Parity.blank) p ↔ OnGamma (lapIter t Parity.blank) q) : ind s 0 p = ind t 0 q := by
  by_cases g : OnGamma (lapIter s Parity.blank) p
  · rw [(ind_one_iff s 0 p).mpr g, (ind_one_iff t 0 q).mpr (h.mp g)]
  · rw [(ind_zero_iff s 0 p).mpr g, (ind_zero_iff t 0 q).mpr fun g' => g (h.mpr g')]

/-- The side paired with south is used exactly when south is used. -/
private theorem ind_mate {t : Nat} {x : Cell} {c : Rotor} {s : Side} (hr : rotorOf (lapIter t Parity.blank x) = c)
    (hm : (Tile.ofRotor (oddColour x) c).mate Side.south = s) : ind t 0 ⟨x,s⟩ = ind t 0 ⟨x,Side.south⟩ := by
  apply ind_congr
  have k := onGamma_mate (lapIter t Parity.blank) x Side.south
  rw [tiling_apply, hr, hm] at k
  exact k

/-- The south sides of X and Y are not used on the same lap, since a lap crosses the mirror axis at one column besides 0. -/
private theorem south_exclusive (b : Rotor) (t : Nat) (hX : OnGamma (lapIter t Parity.blank) ⟨pairCell b, Side.south⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨lightCell b, Side.south⟩ := by
  intro hY
  obtain ⟨a, -, ha⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  cases b
  · have h1 := (ha (-1)).mp hX
    have h2 := (ha 1).mp hY
    omega
  · have h1 := (ha 1).mp hX
    have h2 := (ha (-1)).mp hY
    omega

/-- One lap. a and y are the residues of O and Y, m and w their visit counts, i, s and n the uses of the inward, the south
and the north side of Y. -/
private def LightFacts (a y m w i s n : Nat) : Prop :=
  (a < 4 ∧ y < 4 ∧ 1 ≤ m ∧ m ≤ 2 ∧ w ≤ 1 ∧ i = w ∧ s + n = w) ∧
  (a < 2 → w + 1 = m) ∧ (2 ≤ a → w = 1) ∧ (y < 2 → s = 0) ∧ (2 ≤ y → s = w) ∧ (m = 2 → s = 0)

private theorem light_facts (b : Rotor) (t : Nat)
    (hout : ¬ OnGamma (lapIter t Parity.blank) ⟨lightCell b, pairSide (otherBlock b)⟩)
    (hs : visitCount (lapIter t Parity.blank) (0,0) = 2 → OnGamma (lapIter t Parity.blank) ⟨pairCell b, Side.south⟩) :
    LightFacts (res b (lapIter t Parity.blank (0,0))) (res b (lapIter t Parity.blank (lightCell b)))
      (visitCount (lapIter t Parity.blank) (0,0)) (visitCount (lapIter t Parity.blank) (lightCell b))
      (ind t 0 ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩) (ind t 0 ⟨lightCell b,Side.south⟩)
      (ind t 0 ⟨lightCell b,Side.north⟩) := by
  obtain ⟨a4, aS, aO, -⟩ := res_table b (lapIter t Parity.blank (0,0))
  obtain ⟨y4, yS, yO, -⟩ := res_table b (lapIter t Parity.blank (lightCell b))
  have eO : ind t 0 ⟨(0,0),pairSide b⟩ + ind t 0 ⟨(0,0),(pairSide b).opposite⟩ =
    visitCount (lapIter t Parity.blank) (0,0) := ind_opp t 0 _ _
  rw [side_opposite] at eO
  have eY : ind t 0 ⟨lightCell b,pairSide (otherBlock b)⟩ + ind t 0 ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩ =
    visitCount (lapIter t Parity.blank) (lightCell b) := ind_opp t 0 _ _
  have eN : ind t 0 ⟨lightCell b,Side.south⟩ + ind t 0 ⟨lightCell b,Side.north⟩ =
    visitCount (lapIter t Parity.blank) (lightCell b) := ind_opp t 0 _ Side.south
  have eC : ind t 0 ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩ = ind t 0 ⟨(0,0),pairSide (otherBlock b)⟩ := by
    rw [← light_edge]
    exact ind_congr (onGamma_cross _ _)
  have z : ind t 0 ⟨lightCell b,pairSide (otherBlock b)⟩ = 0 := (ind_zero_iff t 0 _).mpr hout
  have oS := origin_south_one t 0
  have l1 := ind_le_one t 0 ⟨(0,0),pairSide b⟩
  have l2 := ind_le_one t 0 ⟨(0,0),pairSide (otherBlock b)⟩
  have hA : res b (lapIter t Parity.blank (0,0)) < 2 → ind t 0 ⟨(0,0),pairSide b⟩ = 1 :=
    fun h => (ind_mate (aS h) (origin_same b)).trans oS
  have hB : 2 ≤ res b (lapIter t Parity.blank (0,0)) → ind t 0 ⟨(0,0),pairSide (otherBlock b)⟩ = 1 :=
    fun h => (ind_mate (aO.mpr h) (origin_other b)).trans oS
  have hYA : res b (lapIter t Parity.blank (lightCell b)) < 2 →
      ind t 0 ⟨lightCell b,pairSide (otherBlock b)⟩ = ind t 0 ⟨lightCell b,Side.south⟩ :=
    fun h => ind_mate (yS h) (light_same b)
  have hYB : 2 ≤ res b (lapIter t Parity.blank (lightCell b)) →
      ind t 0 ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩ = ind t 0 ⟨lightCell b,Side.south⟩ :=
    fun h => ind_mate (yO.mpr h) (light_other b)
  have hd : visitCount (lapIter t Parity.blank) (0,0) = 2 → ind t 0 ⟨lightCell b,Side.south⟩ = 0 :=
    fun h => (ind_zero_iff t 0 _).mpr (south_exclusive b t (hs h))
  unfold LightFacts
  omega

/-- At W = 20 the outward side of Y has weight zero, so no lap of [u, v) uses it. -/
private theorem light_outward (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20)
    (b : Rotor) (hb : edgeWeight u v ⟨(0,0),pairSide b⟩ = 12) (t : Nat) (ht : u ≤ t) (htv : t < v) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨lightCell b, pairSide (otherBlock b)⟩ := by
  have z : edgeWeight u v ⟨lightCell b, pairSide (otherBlock b)⟩ = 0 := by
    rcases sixteen_lap_w20_counts u v hu hv huv h16 h hW with ⟨hO, -, hY⟩ | ⟨hO, hY, -⟩
    · cases b
      · exact hY.1
      · exact absurd (hO.2.1.symm.trans hb) (by decide)
    · cases b
      · exact absurd (hO.1.symm.trans hb) (by decide)
      · exact hY.1
  rw [edgeWeight_eq u v (Nat.le_of_lt huv)] at z
  have k := (ind_zero_iff _ _ _).mp (indSum_zero_terms u _ (v-u) z (t-u) (by omega))
  rw [Nat.add_sub_of_le ht] at k
  exact k

/-- **One lap at Y.** Y is visited at most once, never through its outward side, and exactly when O starts in B or is
visited twice. In the second case the visit uses the north side, because X uses its south side. -/
theorem twenty_y_lap (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20)
    (b : Rotor) (hb : edgeWeight u v ⟨(0,0),pairSide b⟩ = 12)
    (p r : Nat) (hs : PRSouth u v b p r) (t : Nat) (ht : u ≤ t) (htv : t < v) :
    let σ := lapIter t Parity.blank
    let y := lightCell b
    visitCount σ y ≤ 1 ∧
    ¬OnGamma σ ⟨y, pairSide (otherBlock b)⟩ ∧
    (OnGamma σ ⟨y, (pairSide (otherBlock b)).opposite⟩ ↔ visitCount σ y = 1) ∧
    (visitCount σ y = 1 ↔ rotorOf (σ (0,0)) = otherBlock b ∨ visitCount σ (0,0) = 2) ∧
    (visitCount σ (0,0) = 2 → OnGamma σ ⟨y, Side.north⟩) := by
  intro σ y
  have out := light_outward u v hu hv huv h16 h hW b hb t ht htv
  have F := light_facts b t out (hs.2 t ht htv)
  have hr := (res_table b (lapIter t Parity.blank (0,0))).2.2.1
  have hi := ind_one_iff t 0 ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩
  have hn := ind_one_iff t 0 ⟨lightCell b,Side.north⟩
  rw [Nat.add_zero] at hi hn
  unfold LightFacts at F
  refine ⟨F.1.2.2.2.2.1, out, hi.symm.trans ?_, Iff.trans ?_ (or_congr hr.symm Iff.rfl), fun d => hn.mp ?_⟩
  · rw [F.1.2.2.2.2.2.1]
  · show visitCount (lapIter t Parity.blank) (lightCell b) = 1 ↔
      2 ≤ res b (lapIter t Parity.blank (0,0)) ∨ visitCount (lapIter t Parity.blank) (0,0) = 2
    omega
  · have d' : visitCount (lapIter t Parity.blank) (0,0) = 2 := d
    omega

/-! ## The recurrence of the residues

Pure arithmetic. e is the parity of p and n the offset at which R starts. O advances by two at the offsets 0, 1, n and
n + 3 and by one elsewhere. Y advances by one there and where O has residue 2 or 3. -/

private def oRes (e n : Nat) : Nat → Nat
  | 0 => 2 - 2 * e
  | k+1 => (oRes e n k + (if k = 0 ∨ k = 1 ∨ k = n ∨ k = n + 3 then 2 else 1)) % 4

private def yRes (e n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (yRes e n k + (if (k = 0 ∨ k = 1 ∨ k = n ∨ k = n + 3) ∨ 2 ≤ oRes e n k then 1 else 0)) % 4

/-- R starts with O at residue 2 and Y at residue 0 or 1. This fixes its offset. -/
private theorem group_offset : ∀ (e : Fin 2) (n : Fin 13), 2 ≤ n.val → oRes e.val n.val n.val = 2 →
    yRes e.val n.val n.val < 2 → n.val = 6 + 2 * e.val := by decide +kernel

/-- The residues at the sixteen offsets: where O is in B, the block of Y at the visits a, a+1, a+10, a+11, and that these
are the offsets at which O is in B without a double visit. -/
private theorem slot_table : ∀ (e : Fin 2) (k : Fin 16),
    (2 ≤ oRes e.val (6 + 2 * e.val) k.val ↔ k.val = e.val ∨ k.val = 2 + 2 * e.val ∨ k.val = 2 + 2 * e.val + 1 ∨
      k.val = 2 + 2 * e.val + 4 ∨ k.val = 2 + 2 * e.val + 7 ∨ k.val = 2 + 2 * e.val + 10 ∨ k.val = 2 + 2 * e.val + 11) ∧
    (k.val = 2 + 2 * e.val ∨ k.val = 2 + 2 * e.val + 1 ∨ k.val = 2 + 2 * e.val + 10 ∨ k.val = 2 + 2 * e.val + 11 →
      2 ≤ yRes e.val (6 + 2 * e.val) k.val) ∧
    (2 ≤ oRes e.val (6 + 2 * e.val) k.val ∧
        ¬ (k.val = 0 ∨ k.val = 1 ∨ k.val = 2 + 2 * e.val + 4 ∨ k.val = 2 + 2 * e.val + 7) ↔
      k.val = 2 + 2 * e.val ∨ k.val = 2 + 2 * e.val + 1 ∨ k.val = 2 + 2 * e.val + 10 ∨ k.val = 2 + 2 * e.val + 11) := by
  decide +kernel

/-- The symbols of O at the seven laps of the five B blocks. -/
private theorem block_table : ∀ e : Fin 2,
    oRes e.val (6 + 2 * e.val) e.val = 2 ∧ oRes e.val (6 + 2 * e.val) (2 + 2 * e.val) = 2 ∧
    oRes e.val (6 + 2 * e.val) (2 + 2 * e.val + 1) = 3 ∧ oRes e.val (6 + 2 * e.val) (2 + 2 * e.val + 4) = 2 ∧
    oRes e.val (6 + 2 * e.val) (2 + 2 * e.val + 7) = 2 ∧ oRes e.val (6 + 2 * e.val) (2 + 2 * e.val + 10) = 2 ∧
    oRes e.val (6 + 2 * e.val) (2 + 2 * e.val + 11) = 3 := by decide

/-! ## The order -/

/-- The start n of R as an offset. Disjointness from P excludes 0 and 1, and also 13, 14 and 15, where R would run through
offset 0. -/
private theorem group_start (u v : Nat) (hu : u % 2 = 1) (h16 : v = u + 16) (b : Rotor) (p r : Nat)
    (hl : PRLayout u v b p r) :
    ∃ n, 2 ≤ n ∧ n ≤ 12 ∧ ∀ j, groupLap u r j = prLap u v p (n + j) := by
  obtain ⟨⟨p1, p2, -⟩, -, -, -, -, -, -, nd, win⟩ := hl
  obtain ⟨-, -, sur, -, -, -⟩ := prLap_window u v hu h16 p p1 p2
  obtain ⟨d, hd, hL, e1, e2⟩ := start_facts u v hu h16 p p1 p2
  have w0 := win (groupLap u r 0) (by simp)
  obtain ⟨n, hn, e⟩ := sur _ w0.1 w0.2
  have G : ∀ j, groupLap u r j = u + (d + (n + j)) % 16 := by
    intro j
    rw [hL] at e
    unfold groupLap at e ⊢
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nd
  obtain ⟨⟨-, a0, a1, a2, a3⟩, ⟨m0, m1, m2, m3⟩, -⟩ := nd
  -- no lap of R has the offset 0 or 1
  have apart : ∀ j, groupLap u r j ≠ p → groupLap u r j ≠ mirrorMate u v p →
      (d + (n + j)) % 16 ≠ d % 16 ∧ (d + (n + j)) % 16 ≠ (d + 1) % 16 := by
    intro j h1 h2
    rw [G j] at h1 h2
    clear a0 a1 a2 a3 m0 m1 m2 m3 G e w0 win
    rcases Nat.mod_two_eq_zero_or_one p with c | c <;> rw [c] at e1 e2
    · exact ⟨fun k => h1 (by omega), fun k => h2 (by omega)⟩
    · exact ⟨fun k => h2 (by omega), fun k => h1 (by omega)⟩
  have b0 := apart 0 (Ne.symm a0) (Ne.symm m0)
  have b1 := (apart 1 (Ne.symm a1) (Ne.symm m1)).1
  have b2 := (apart 2 (Ne.symm a2) (Ne.symm m2)).1
  have b3 := (apart 3 (Ne.symm a3) (Ne.symm m3)).1
  clear apart a0 a1 a2 a3 m0 m1 m2 m3 e1 e2 e w0 win
  refine ⟨n, ?_, ?_, fun j => (G j).trans (hL _).symm⟩
  · clear b1 b2 b3 G
    have c0 : n ≠ 0 := fun k => b0.1 (by omega)
    have c1 : n ≠ 1 := fun k => b0.2 (by omega)
    omega
  · clear G b0
    have c1 : n ≠ 15 := fun k => b1 (by omega)
    have c2 : n ≠ 14 := fun k => b2 (by omega)
    have c3 : n ≠ 13 := fun k => b3 (by omega)
    omega

/-- The actual residues follow the recurrence up to offset 15. -/
private theorem residues_agree (o y m w i s g : Nat → Nat) (e n : Nat)
    (F : ∀ k, LightFacts (o k) (y k) (m k) (w k) (i k) (s k) (g k))
    (so : ∀ k, o (k+1) = (o k + m k) % 4) (sy : ∀ k, y (k+1) = (y k + w k) % 4)
    (two : ∀ k, k < 16 → (m k = 2 ↔ k = 0 ∨ k = 1 ∨ k = n ∨ k = n + 3))
    (o0 : o 0 = 2 - 2 * e) (y0 : y 0 = 0) : ∀ k, k < 16 → o k = oRes e n k ∧ y k = yRes e n k := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨o0, y0⟩
  | succ k ih =>
    intro hk
    obtain ⟨io, iy⟩ := ih (by omega)
    have t := two k (by omega)
    have a1 := so k
    have a2 := sy k
    obtain ⟨⟨-, -, m1, m2, -, -, -⟩, fA, fB, -, -, -⟩ := F k
    clear F so sy two ih
    constructor
    · show o (k+1) = (oRes e n k + (if k = 0 ∨ k = 1 ∨ k = n ∨ k = n + 3 then 2 else 1)) % 4
      rw [← io, a1]
      by_cases c : k = 0 ∨ k = 1 ∨ k = n ∨ k = n + 3
      · rw [ite_eq_left c, t.mpr c]
      · have c' : m k ≠ 2 := fun x => c (t.mp x)
        have c1 : m k = 1 := by clear t c; omega
        rw [ite_eq_right c, c1]
    · show y (k+1) = (yRes e n k + (if (k = 0 ∨ k = 1 ∨ k = n ∨ k = n + 3) ∨ 2 ≤ oRes e n k then 1 else 0)) % 4
      rw [← io, ← iy, a2]
      by_cases c : (k = 0 ∨ k = 1 ∨ k = n ∨ k = n + 3) ∨ 2 ≤ o k
      · have c1 : w k = 1 := by
          rcases c with c | c
          · have := t.mpr c
            clear t c
            omega
          · exact fB c
        rw [ite_eq_left c, c1]
      · have c2 : m k ≠ 2 := fun x => c (Or.inl (t.mp x))
        have c3 : ¬ 2 ≤ o k := fun x => c (Or.inr x)
        have c1 : w k = 0 := by clear t c; omega
        rw [ite_eq_right c, c1]

/-- One lap: with D for a double visit to O and S for a single one from B, Y uses its north side at D and south at S. -/
private theorem side_table {a y m w i s n : Nat} {D S : Prop} (f : LightFacts a y m w i s n) (t : m = 2 ↔ D)
    (hS : 2 ≤ a ∧ ¬ D ↔ S) (hy : S → 2 ≤ y) :
    (n = 1 ↔ D) ∧ (s = 1 ↔ S) ∧ (n = 1 ↔ m = 2) ∧ (s = 1 ↔ 2 ≤ a ∧ m = 1) := by
  unfold LightFacts at f
  by_cases d : D
  · have m2 := t.mpr d
    have nS : ¬ S := fun x => (hS.mpr x).2 d
    simp only [d, nS, iff_true, iff_false]
    clear t hS hy
    omega
  · have m2 : m ≠ 2 := fun x => d (t.mp x)
    by_cases c : S
    · have a2 := (hS.mpr c).1
      have y2 := hy c
      simp only [d, c, iff_true, iff_false]
      clear t hS hy
      omega
    · have a2 : ¬ 2 ≤ a := fun x => c (hS.mp ⟨x, d⟩)
      simp only [d, c, iff_false]
      clear t hS hy
      omega

/-- The double visits to O by offset, when R starts at the offset n. -/
private theorem doubles_by_offset (u v : Nat) (hu : u % 2 = 1) (h16 : v = u + 16) (b : Rotor) (p r n : Nat)
    (p1 : u ≤ p) (p2 : p < v) (n12 : n ≤ 12) (hG : ∀ j, groupLap u r j = prLap u v p (n + j))
    (hd : OriginDoubles u v b p r) (k : Nat) (hk : k < 16) :
    visitCount (lapIter (prLap u v p k) Parity.blank) (0,0) = 2 ↔ k = 0 ∨ k = 1 ∨ k = n ∨ k = n + 3 := by
  obtain ⟨win, inj, -, -, Lp, Lm⟩ := prLap_window u v hu h16 p p1 p2
  refine (hd.2 _ (win k).1 (win k).2).2.2.trans ?_
  rw [hG 0, hG 3]
  constructor
  · rintro (e | e | e | e)
    · have := inj k (p % 2) hk (by omega) (e.trans Lp.symm); omega
    · have := inj k (1 - p % 2) hk (by omega) (e.trans Lm.symm); omega
    · have := inj k (n + 0) hk (by omega) e; omega
    · have := inj k (n + 3) hk (by omega) e; omega
  · intro e
    have c : k = p % 2 ∨ k = 1 - p % 2 ∨ k = n + 0 ∨ k = n + 3 := by omega
    rcases c with c | c | c | c <;> rw [c]
    · exact Or.inl Lp
    · exact Or.inr (Or.inl Lm)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- A first symbol of the other block has residue 2. -/
private theorem res_first_other {b : Rotor} {t n : Nat} (hv : GroupVisit (0,0) (otherBlock b) 0 n t) :
    res b (lapIter t Parity.blank (0,0)) = 2 := by
  obtain ⟨h4, -, tB, tP⟩ := res_table b (lapIter t Parity.blank (0,0))
  have h1 := tB.mp hv.1
  have h2 := hv.2.1
  omega

/-- A first symbol of the block b has residue 0. -/
private theorem res_first_same {b : Rotor} {t n : Nat} (hv : GroupVisit (0,0) b 0 n t) :
    res b (lapIter t Parity.blank (0,0)) = 0 := by
  obtain ⟨h4, -, tB, tP⟩ := res_table b (lapIter t Parity.blank (0,0))
  have h1 : ¬ 2 ≤ res b (lapIter t Parity.blank (0,0)) := by
    intro k
    have k' := hv.1.symm.trans (tB.mpr k)
    revert k'
    cases b <;> decide
  have h2 := hv.2.1
  omega

/-- The offset of R, and at each offset the residues, the double visits to O and the facts of the lap. -/
private theorem offsets (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20)
    (b : Rotor) (hb : edgeWeight u v ⟨(0,0),pairSide b⟩ = 12)
    (p r : Nat) (hl : PRLayout u v b p r) (hd : OriginDoubles u v b p r) (hs : PRSouth u v b p r) :
    (∀ j, groupLap u r j = prLap u v p (2 + 2 * (p % 2) + 4 + j)) ∧
    ∀ k, k < 16 →
      res b (lapIter (prLap u v p k) Parity.blank (0,0)) = oRes (p % 2) (6 + 2 * (p % 2)) k ∧
      res b (lapIter (prLap u v p k) Parity.blank (lightCell b)) = yRes (p % 2) (6 + 2 * (p % 2)) k ∧
      (visitCount (lapIter (prLap u v p k) Parity.blank) (0,0) = 2 ↔
        k = 0 ∨ k = 1 ∨ k = 2 + 2 * (p % 2) + 4 ∨ k = 2 + 2 * (p % 2) + 7) ∧
      LightFacts (res b (lapIter (prLap u v p k) Parity.blank (0,0)))
        (res b (lapIter (prLap u v p k) Parity.blank (lightCell b)))
        (visitCount (lapIter (prLap u v p k) Parity.blank) (0,0))
        (visitCount (lapIter (prLap u v p k) Parity.blank) (lightCell b))
        (ind (prLap u v p k) 0 ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩)
        (ind (prLap u v p k) 0 ⟨lightCell b,Side.south⟩) (ind (prLap u v p k) 0 ⟨lightCell b,Side.north⟩) := by
  obtain ⟨n, n2, n12, hG⟩ := group_start u v hu h16 b p r hl
  obtain ⟨⟨p1, p2, -⟩, -, vO, vM, -, -, ⟨o0, -⟩, -, -⟩ := hl
  obtain ⟨win, -, -, succ, Lp, Lm⟩ := prLap_window u v hu h16 p p1 p2
  have two := doubles_by_offset u v hu h16 b p r n p1 p2 n12 hG hd
  have F := fun k => light_facts b (prLap u v p k)
    (light_outward u v hu hv huv h16 h hW b hb _ (win k).1 (win k).2) (hs.2 _ (win k).1 (win k).2)
  have so : ∀ k, res b (lapIter (prLap u v p (k+1)) Parity.blank (0,0)) =
      (res b (lapIter (prLap u v p k) Parity.blank (0,0)) +
        visitCount (lapIter (prLap u v p k) Parity.blank) (0,0)) % 4 := by
    intro k
    rw [succ]
    exact next_res u v hu hv h b (0,0) ⟨0, Or.inl rfl, rfl⟩ _
  have sy : ∀ k, res b (lapIter (prLap u v p (k+1)) Parity.blank (lightCell b)) =
      (res b (lapIter (prLap u v p k) Parity.blank (lightCell b)) +
        visitCount (lapIter (prLap u v p k) Parity.blank) (lightCell b)) % 4 := by
    intro k
    rw [succ]
    exact next_res u v hu hv h b (lightCell b) (light_column b) _
  have ep : p % 2 < 2 := Nat.mod_lt _ (by decide)
  have o_start : res b (lapIter (prLap u v p 0) Parity.blank (0,0)) = 2 - 2 * (p % 2) := by
    rcases Nat.mod_two_eq_zero_or_one p with c | c
    · rw [c] at Lp ⊢
      rw [Lp]
      exact res_first_other vO
    · rw [c] at Lm ⊢
      rw [show prLap u v p 0 = mirrorMate u v p from Lm]
      exact res_first_same vM
  -- north at the offsets 0 and 1, so both residues of Y are in A
  have in_A : ∀ {k}, k < 16 → visitCount (lapIter (prLap u v p k) Parity.blank) (0,0) = 2 →
      res b (lapIter (prLap u v p k) Parity.blank (lightCell b)) < 2 ∧
      visitCount (lapIter (prLap u v p k) Parity.blank) (lightCell b) = 1 := by
    intro k _ d
    have f := F k
    unfold LightFacts at f
    clear F so sy two hG
    omega
  have y_start : res b (lapIter (prLap u v p 0) Parity.blank (lightCell b)) = 0 := by
    have k0 := in_A (by decide) ((two 0 (by decide)).mpr (Or.inl rfl))
    have k1 := in_A (by decide) ((two 1 (by decide)).mpr (Or.inr (Or.inl rfl)))
    have s0 : res b (lapIter (prLap u v p 1) Parity.blank (lightCell b)) =
        (res b (lapIter (prLap u v p 0) Parity.blank (lightCell b)) +
          visitCount (lapIter (prLap u v p 0) Parity.blank) (lightCell b)) % 4 := sy 0
    clear F so sy two hG
    omega
  have agree := residues_agree _ _ _ _ _ _ _ (p % 2) n F so sy two o_start y_start
  have n16 : n < 16 := by omega
  have hn : n = 6 + 2 * (p % 2) := by
    obtain ⟨a1, a2⟩ := agree n n16
    have on := res_first_other o0
    rw [hG 0] at on
    have yn := (in_A n16 ((two n n16).mpr (Or.inr (Or.inr (Or.inl rfl))))).1
    exact group_offset ⟨p % 2, ep⟩ ⟨n, by omega⟩ n2 (a1.symm.trans on) (a2 ▸ yn)
  subst hn
  refine ⟨fun j => (hG j).trans (congrArg _ (by omega)), fun k hk =>
    ⟨(agree k hk).1, (agree k hk).2, (two k hk).trans ?_, F k⟩⟩
  clear F so sy two hG agree
  omega

/-- **The order from the layout.** The complete schedule at Y and the five B blocks at O, for either block b, either parity
of p and either parity of r. -/
theorem twenty_y_order_of_layout (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20)
    (b : Rotor) (hb : edgeWeight u v ⟨(0,0),pairSide b⟩ = 12)
    (p r : Nat) (hl : PRLayout u v b p r) (hd : OriginDoubles u v b p r) (hs : PRSouth u v b p r) :
    YVisitPattern u v b p ∧ FiveBBlocks u v b p r := by
  obtain ⟨hG, H⟩ := offsets u v hu hv huv h16 h hW b hb p r hl hd hs
  obtain ⟨win, -⟩ := prLap_window u v hu h16 p hl.1.1 hl.1.2.1
  have ep : p % 2 < 2 := Nat.mod_lt _ (by decide)
  have rot : ∀ k, rotorOf (lapIter (prLap u v p k) Parity.blank (0,0)) = otherBlock b ↔
      2 ≤ res b (lapIter (prLap u v p k) Parity.blank (0,0)) := fun k => (res_table b _).2.2.1
  constructor
  · unfold YVisitPattern splitStart
    intro L a k hk σ x
    obtain ⟨c1, c2, c3, -, -⟩ :=
      twenty_y_lap u v hu hv huv h16 h hW b hb p r hs (prLap u v p k) (win k).1 (win k).2
    obtain ⟨ho, hy, t, f⟩ := H k hk
    obtain ⟨-, t2, t3⟩ := slot_table ⟨p % 2, ep⟩ ⟨k, hk⟩
    obtain ⟨q1, q2, q3, q4⟩ := side_table f t (ho.symm ▸ t3) (hy.symm ▸ t2)
    have north := ind_one_iff (prLap u v p k) 0 ⟨lightCell b,Side.north⟩
    have south := ind_one_iff (prLap u v p k) 0 ⟨lightCell b,Side.south⟩
    exact ⟨c1, c2, c3, north.symm.trans q1, south.symm.trans q2, north.symm.trans q3,
      south.symm.trans (q4.trans (and_congr (rot k).symm Iff.rfl))⟩
  · unfold FiveBBlocks splitStart
    intro L a
    have block : ∀ k j, k < 16 → oRes (p % 2) (6 + 2 * (p % 2)) k = 2 + j → j < 2 →
        rotorOf (lapIter (L k) Parity.blank (0,0)) = otherBlock b ∧ (lapIter (L k) Parity.blank (0,0)).val % 2 = j := by
      intro k j hk h1 h2
      have q := (res_table b (lapIter (prLap u v p k) Parity.blank (0,0))).2.2.2
      have q' := (H k hk).1
      refine ⟨(rot k).mpr (by omega), ?_⟩
      show (lapIter (prLap u v p k) Parity.blank (0,0)).val % 2 = j
      omega
    have double : ∀ k j, k < 16 → oRes (p % 2) (6 + 2 * (p % 2)) k = 2 + j → j < 2 →
        (k = 0 ∨ k = 1 ∨ k = 2 + 2 * (p % 2) + 4 ∨ k = 2 + 2 * (p % 2) + 7) →
        GroupVisit (0,0) (otherBlock b) j 2 (L k) := fun k j hk h1 h2 h3 =>
      ⟨(block k j hk h1 h2).1, (block k j hk h1 h2).2, (H k hk).2.2.1.mpr h3⟩
    have single : ∀ k j, k < 16 → oRes (p % 2) (6 + 2 * (p % 2)) k = 2 + j → j < 2 →
        ¬ (k = 0 ∨ k = 1 ∨ k = 2 + 2 * (p % 2) + 4 ∨ k = 2 + 2 * (p % 2) + 7) →
        GroupVisit (0,0) (otherBlock b) j 1 (L k) := by
      intro k j hk h1 h2 h3
      obtain ⟨-, -, t, f⟩ := H k hk
      have ne : visitCount (lapIter (prLap u v p k) Parity.blank) (0,0) ≠ 2 := fun x => h3 (t.mp x)
      have f1 := f.1.2.2.1
      have f2 := f.1.2.2.2.1
      refine ⟨(block k j hk h1 h2).1, (block k j hk h1 h2).2, ?_⟩
      show visitCount (lapIter (prLap u v p k) Parity.blank) (0,0) = 1
      clear t f h3
      omega
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := block_table ⟨p % 2, ep⟩
    exact ⟨fun j _ => hG j, double _ 0 (by omega) b0 (by decide) (by omega),
      single _ 0 (by omega) b1 (by decide) (by omega), single _ 1 (by omega) b2 (by decide) (by omega),
      double _ 0 (by omega) b3 (by decide) (by omega), double _ 0 (by omega) b4 (by decide) (by omega),
      single _ 0 (by omega) b5 (by decide) (by omega), single _ 1 (by omega) b6 (by decide) (by omega),
      fun k hk => ⟨(rot k).trans (by rw [(H k hk).1]; exact (slot_table ⟨p % 2, ep⟩ ⟨k, hk⟩).1), (H k hk).2.2.1⟩⟩

/-- **The order at W = 20.** From the return, separation and W hypotheses alone: the heavier side b, its marks i < j, their
roles p and r, and for these the visits to Y and the five B blocks at O. -/
theorem twenty_y_block_order (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20) :
    ∃ b i j p r, edgeWeight u v ⟨(0,0),pairSide b⟩ = 12 ∧
      TwoMarks u v b i j ∧ FourUses u v b i j ∧
      ((p = i ∧ r = j) ∨ (p = j ∧ r = i)) ∧
      PRLayout u v b p r ∧ OriginDoubles u v b p r ∧ PRSouth u v b p r ∧
      YVisitPattern u v b p ∧ FiveBBlocks u v b p r := by
  obtain ⟨b, i, j, p, r, hb, hm, hf, hpr, hl, hd, hs⟩ := twenty_pr_decomposition u v hu hv huv h16 h hW
  exact ⟨b, i, j, p, r, hb, hm, hf, hpr, hl, hd, hs,
    twenty_y_order_of_layout u v hu hv huv h16 h hW b hb p r hl hd hs⟩

end TurmiteLean.Highways.PlateauSixteenLap
