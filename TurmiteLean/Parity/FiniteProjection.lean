import TurmiteLean.Parity.VisitedSet

/-!
# The finite projection of a walker state on a finite cell set

For a cell set D, `ProjEq D w w'` says that w and w' have the same head cell and heading, the same symbols and the
same visited flags at the cells of D, and the same counter parity at every half-edge p with an endpoint cell in D
(p.cell or (cross p).cell in D, so the boundary edges of D are included). It is an equivalence relation.

**The explicit finite representation.** For a list L of cells, `projBits L w` is a list of exactly 7 · |L| + 2 bits
(`projBits_length`): two heading bits (`headingBits`, through the reviewed `Side.enumeration`), then, for each entry
x of L in order, seven bits (`cellBits`): the two bits of the symbol, the visited bit, and the counter parities of
the four half-edges ⟨x, north⟩, ⟨x, east⟩, ⟨x, south⟩, ⟨x, west⟩. `projCode L w` is the index of the head cell in L
plus |L| times the binary value of the bits. With the head in L the code is below S(|L|) = |L| · 2 ^ (7 · |L| + 2)
(`projCode_lt`; `projectedStateBound`), and equal codes give equal projections (`projCode_injective`). There the two
half-edge representatives p and cross p of a physical edge are identified by the cross-consistency of the counters:
a boundary half-edge p whose own cell is outside L is read through cross p, whose cell is in L. Along the actual walk
cross-consistency is proved (`run_crossConsistent` from zero counters), not assumed (`projCode_injective_W`). An
entry repeated in L only repeats its seven bits: the code stays injective and the bound uses |L|.

`incident_edges_bound`: the physical edges with an endpoint cell in L have representatives among the 4 · |L|
half-edges of the cells of L.

`projection_step` (L6 of Appendix C of the finite-reduction audit): equal projections have equal next projections
while the head lies in D. The next head cell and heading are determined even when the next cell lies outside D (the
exit, `projEq_exit`), and the step reads no symbol outside D (`exitSide_congr`: only the symbol at the head cell and
the heading are read). `projEq_run` iterates it. `before_departure` (L6b): while the head stays in D, every cell
outside D is unvisited and keeps its start symbol, and every edge with no endpoint cell in D has count 0.

`bounded_pigeonhole` and `running_projection_repeats`: if the head of the actual walk stays in the cells of L up to
time S(|L|), two times a < b ≤ S(|L|) have equal projections. No finite-state encoding, cardinality,
cross-consistency, commutation or pigeonhole conclusion is a hypothesis: each is proved here or in the reviewed
modules. `exists_nodup_presentation` and `projectedStateBound_nodup_le`: duplicates in L only enlarge the bound.

Nothing here evaluates a trajectory, and no transition on representations is defined.
-/

namespace TurmiteLean.Parity

/-- **The finite projection on D**, as a relation: the same head cell and heading, the same symbols and visited
flags at the cells of D, and the same counter parity at every half-edge with an endpoint cell in D (boundary edges
included). -/
def ProjEq (D : Cell → Prop) (w w' : WalkerState) : Prop :=
  w.cell = w'.cell ∧ w.heading = w'.heading ∧ (∀ x : Cell, D x → w.symbols x = w'.symbols x) ∧
    (∀ x : Cell, D x → w.visited x = w'.visited x) ∧
    ∀ p : LatticeHalfEdge, (D p.cell ∨ D (cross p).cell) → w.counters p % 2 = w'.counters p % 2

/-- `ProjEq D` is reflexive. -/
theorem ProjEq.refl (D : Cell → Prop) (w : WalkerState) : ProjEq D w w :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- `ProjEq D` is symmetric. -/
theorem ProjEq.symm {D : Cell → Prop} {w w' : WalkerState} (h : ProjEq D w w') : ProjEq D w' w :=
  ⟨h.1.symm, h.2.1.symm, fun x hx => (h.2.2.1 x hx).symm, fun x hx => (h.2.2.2.1 x hx).symm,
    fun p hp => (h.2.2.2.2 p hp).symm⟩

/-- `ProjEq D` is transitive. -/
theorem ProjEq.trans {D : Cell → Prop} {w w' w'' : WalkerState} (h : ProjEq D w w') (h' : ProjEq D w' w'') :
    ProjEq D w w'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun x hx => (h.2.2.1 x hx).trans (h'.2.2.1 x hx),
    fun x hx => (h.2.2.2.1 x hx).trans (h'.2.2.2.1 x hx), fun p hp => (h.2.2.2.2 p hp).trans (h'.2.2.2.2 p hp)⟩

/-- Equal projections put the head in D together. -/
theorem ProjEq.head_mem_iff {D : Cell → Prop} {w w' : WalkerState} (h : ProjEq D w w') : D w.cell ↔ D w'.cell := by
  rw [h.1]

/-- Little-endian binary value of a list of bits. -/
def bitValue (bs : List Nat) : Nat := bs.foldr (fun b acc => b + 2 * acc) 0

/-- The binary value of a cons: the low bit plus twice the value of the rest. -/
theorem bitValue_cons (b : Nat) (bs : List Nat) : bitValue (b :: bs) = b + 2 * bitValue bs := rfl

/-- (i) A list of bits of length k has binary value below 2 ^ k. -/
theorem bitValue_lt (bs : List Nat) (h : ∀ b, b ∈ bs → b < 2) : bitValue bs < 2 ^ bs.length := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    have hb : b < 2 := h b (List.mem_cons.mpr (Or.inl rfl))
    have ih' := ih (fun c hc => h c (List.mem_cons.mpr (Or.inr hc)))
    rw [bitValue_cons, List.length_cons, Nat.pow_succ]
    omega

/-- (ii) The binary value is injective on lists of bits of the same length. -/
theorem bitValue_injective (bs : List Nat) : ∀ cs : List Nat, bs.length = cs.length →
    (∀ b, b ∈ bs → b < 2) → (∀ c, c ∈ cs → c < 2) → bitValue bs = bitValue cs → bs = cs := by
  induction bs with
  | nil =>
    intro cs hl _ _ _
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [List.length_nil, List.length_cons] at hl
      omega
  | cons b bs ih =>
    intro cs hl hb hc he
    cases cs with
    | nil =>
      rw [List.length_nil, List.length_cons] at hl
      omega
    | cons c cs =>
      rw [bitValue_cons, bitValue_cons] at he
      have hb0 : b < 2 := hb b (List.mem_cons.mpr (Or.inl rfl))
      have hc0 : c < 2 := hc c (List.mem_cons.mpr (Or.inl rfl))
      have hbc : b = c := by omega
      have hrest : bitValue bs = bitValue cs := by omega
      have hl' : bs.length = cs.length := by
        rw [List.length_cons, List.length_cons] at hl
        omega
      rw [hbc, ih cs hl' (fun x hx => hb x (List.mem_cons.mpr (Or.inr hx)))
        (fun x hx => hc x (List.mem_cons.mpr (Or.inr hx))) hrest]

/-- The two heading bits, through the reviewed enumeration `Side.enumeration`. -/
def headingBits (h : Side) : List Nat :=
  [(Side.enumeration.toFun h).val, (Side.enumeration.toFun h).val / 2].map (· % 2)

/-- The seven bits of a cell x in the projection of w: two symbol bits, the visited bit, and the counter parities of
the four half-edges of x (north, east, south, west). -/
def cellBits (w : WalkerState) (x : Cell) : List Nat :=
  [(w.symbols x).val, (w.symbols x).val / 2, (w.visited x).toNat, w.counters ⟨x, .north⟩,
    w.counters ⟨x, .east⟩, w.counters ⟨x, .south⟩, w.counters ⟨x, .west⟩].map (· % 2)

/-- The bit list of the projection of w on the cells of L: two heading bits, then seven bits per entry of L. -/
def projBits (L : List Cell) (w : WalkerState) : List Nat :=
  headingBits w.heading ++ L.flatMap (cellBits w)

/-- The code of the projection: the index of the head cell in L, then the bit list in mixed radix. -/
def projCode (L : List Cell) (w : WalkerState) : Nat :=
  L.idxOf w.cell + L.length * bitValue (projBits L w)

/-- The advertised bound S(m) = m · 2 ^ (7m + 2) on running projected states with head in a set of m cells. -/
def projectedStateBound (m : Nat) : Nat := m * 2 ^ (7 * m + 2)

/-- The bound, literally: S(m) = m * 2 ^ (7 * m + 2). -/
theorem projectedStateBound_eq (m : Nat) : projectedStateBound m = m * 2 ^ (7 * m + 2) := rfl

/-- The heading takes two bits. -/
theorem headingBits_length (h : Side) : (headingBits h).length = 2 := rfl

/-- Each entry of L takes seven bits. -/
theorem cellBits_length (w : WalkerState) (x : Cell) : (cellBits w x).length = 7 := rfl

/-- The cell blocks of L take 7 · |L| bits. -/
theorem flatMap_cellBits_length (w : WalkerState) (L : List Cell) :
    (L.flatMap (cellBits w)).length = 7 * L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, List.length_append, ih, cellBits_length, List.length_cons]
    omega

/-- The bit list has exactly 7 · |L| + 2 entries (duplicates of L included). -/
theorem projBits_length (L : List Cell) (w : WalkerState) : (projBits L w).length = 7 * L.length + 2 := by
  show (headingBits w.heading ++ L.flatMap (cellBits w)).length = 7 * L.length + 2
  rw [List.length_append, headingBits_length, flatMap_cellBits_length]
  omega

/-- Every entry of a list reduced modulo 2 is a bit. -/
theorem mem_map_mod_two {b : Nat} {l : List Nat} (h : b ∈ l.map (· % 2)) : b < 2 := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
  exact Nat.mod_lt a (by decide)

/-- Every entry of the bit list is a bit. -/
theorem projBits_lt_two (L : List Cell) (w : WalkerState) : ∀ b, b ∈ projBits L w → b < 2 := by
  intro b hb
  have hb' : b ∈ headingBits w.heading ++ L.flatMap (cellBits w) := hb
  rcases List.mem_append.mp hb' with h | h
  · exact mem_map_mod_two h
  · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
    exact mem_map_mod_two hx

/-- (iii) **The code bound.** With the head in L the code is below |L| · 2 ^ (7 · |L| + 2). -/
theorem projCode_lt (L : List Cell) (w : WalkerState) (hw : w.cell ∈ L) :
    projCode L w < L.length * 2 ^ (7 * L.length + 2) := by
  have hi : L.idxOf w.cell < L.length := List.idxOf_lt_length_iff.mpr hw
  have hb : bitValue (projBits L w) < 2 ^ (7 * L.length + 2) := by
    have h := bitValue_lt (projBits L w) (projBits_lt_two L w)
    rw [projBits_length] at h
    exact h
  have hmul : L.length * (bitValue (projBits L w) + 1) ≤ L.length * 2 ^ (7 * L.length + 2) :=
    Nat.mul_le_mul_left _ hb
  rw [Nat.mul_add, Nat.mul_one] at hmul
  show L.idxOf w.cell + L.length * bitValue (projBits L w) < L.length * 2 ^ (7 * L.length + 2)
  omega

/-- The code bound in the `projectedStateBound` form. -/
theorem projCode_lt_bound (L : List Cell) (w : WalkerState) (hw : w.cell ∈ L) :
    projCode L w < projectedStateBound L.length :=
  projCode_lt L w hw

/-- The two heading bits determine the heading (a check of the sixteen pairs of sides). -/
theorem headingBits_injective {h h' : Side} (he : headingBits h = headingBits h') : h = h' := by
  cases h <;> cases h' <;> first | rfl | exact absurd he (by decide)

/-- Equal concatenated cell blocks have equal blocks at every entry of L (each block has seven bits). -/
theorem flatMap_cellBits_injective (w w' : WalkerState) (L : List Cell)
    (h : L.flatMap (cellBits w) = L.flatMap (cellBits w')) : ∀ x, x ∈ L → cellBits w x = cellBits w' x := by
  induction L with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons y L ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [cellBits_length, cellBits_length])
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h1
    · exact ih h2 x hx'

/-- Decoding one cell: equal seven-bit blocks give equal symbols, visited flags and four counter parities. -/
theorem cellBits_decode {w w' : WalkerState} {x : Cell} (h : cellBits w x = cellBits w' x) :
    w.symbols x = w'.symbols x ∧ w.visited x = w'.visited x ∧
      ∀ s : Side, w.counters ⟨x, s⟩ % 2 = w'.counters ⟨x, s⟩ % 2 := by
  have h' : [(w.symbols x).val % 2, (w.symbols x).val / 2 % 2, (w.visited x).toNat % 2,
      w.counters ⟨x, .north⟩ % 2, w.counters ⟨x, .east⟩ % 2, w.counters ⟨x, .south⟩ % 2,
      w.counters ⟨x, .west⟩ % 2] =
    [(w'.symbols x).val % 2, (w'.symbols x).val / 2 % 2, (w'.visited x).toNat % 2,
      w'.counters ⟨x, .north⟩ % 2, w'.counters ⟨x, .east⟩ % 2, w'.counters ⟨x, .south⟩ % 2,
      w'.counters ⟨x, .west⟩ % 2] := h
  obtain ⟨e1, h'⟩ := List.cons.inj h'
  obtain ⟨e2, h'⟩ := List.cons.inj h'
  obtain ⟨e3, h'⟩ := List.cons.inj h'
  obtain ⟨e4, h'⟩ := List.cons.inj h'
  obtain ⟨e5, h'⟩ := List.cons.inj h'
  obtain ⟨e6, h'⟩ := List.cons.inj h'
  obtain ⟨e7, _⟩ := List.cons.inj h'
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext
    have := (w.symbols x).isLt
    have := (w'.symbols x).isLt
    omega
  · revert e3
    cases w.visited x <;> cases w'.visited x <;> first | (intro _; rfl) | (intro e; exact absurd e (by decide))
  · intro s
    cases s
    · exact e4
    · exact e5
    · exact e6
    · exact e7

/-- (iv) **Injectivity of the code**, the two half-edge representatives identified by cross-consistency. -/
theorem projCode_injective (L : List Cell) (w w' : WalkerState) (hw : w.cell ∈ L) (hw' : w'.cell ∈ L)
    (he : projCode L w = projCode L w') (hc : CrossConsistent w.counters) (hc' : CrossConsistent w'.counters) :
    ProjEq (· ∈ L) w w' := by
  have hi : L.idxOf w.cell < L.length := List.idxOf_lt_length_iff.mpr hw
  have hi' : L.idxOf w'.cell < L.length := List.idxOf_lt_length_iff.mpr hw'
  have hpos : 0 < L.length := by omega
  have he' : L.idxOf w.cell + L.length * bitValue (projBits L w) =
      L.idxOf w'.cell + L.length * bitValue (projBits L w') := he
  have hidx : L.idxOf w.cell = L.idxOf w'.cell := by
    have h1 : (L.idxOf w.cell + L.length * bitValue (projBits L w)) % L.length =
        (L.idxOf w'.cell + L.length * bitValue (projBits L w')) % L.length := by rw [he']
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h1
    exact h1
  have hval : bitValue (projBits L w) = bitValue (projBits L w') := by
    have h2 : (L.idxOf w.cell + L.length * bitValue (projBits L w)) / L.length =
        (L.idxOf w'.cell + L.length * bitValue (projBits L w')) / L.length := by rw [he']
    rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hi,
      Nat.div_eq_of_lt hi'] at h2
    omega
  have hcell : w.cell = w'.cell := by
    have get : ∀ (a b : Nat) (ha : a < L.length) (hb : b < L.length), a = b → L[a] = L[b] := by
      intro a b ha hb hab
      subst hab
      rfl
    exact (List.getElem_idxOf hi).symm.trans ((get _ _ hi hi' hidx).trans (List.getElem_idxOf hi'))
  have hbits : projBits L w = projBits L w' :=
    bitValue_injective _ _ (by rw [projBits_length, projBits_length]) (projBits_lt_two L w)
      (projBits_lt_two L w') hval
  have hbits' : headingBits w.heading ++ L.flatMap (cellBits w) =
      headingBits w'.heading ++ L.flatMap (cellBits w') := hbits
  obtain ⟨hhead, hcells⟩ := List.append_inj hbits' (by rw [headingBits_length, headingBits_length])
  have hdec := fun x hx => cellBits_decode (flatMap_cellBits_injective w w' L hcells x hx)
  have hpar : ∀ p : LatticeHalfEdge, p.cell ∈ L → w.counters p % 2 = w'.counters p % 2 := by
    intro p hp
    exact (hdec p.cell hp).2.2 p.side
  refine ⟨hcell, headingBits_injective hhead, fun x hx => (hdec x hx).1, fun x hx => (hdec x hx).2.1, ?_⟩
  intro p hp
  rcases hp with hp | hp
  · exact hpar p hp
  · have h1 : w.counters p = w.counters (cross p) := by
      have := hc (cross p)
      rw [cross_involutive] at this
      exact this
    have h2 : w'.counters p = w'.counters (cross p) := by
      have := hc' (cross p)
      rw [cross_involutive] at this
      exact this
    rw [h1, h2]
    exact hpar (cross p) hp

/-- Injectivity of the code along the actual execution: cross-consistency is proved, not assumed. -/
theorem projCode_injective_W (σ₀ : SymbolField) (L : List Cell) (a b : Nat) (ha : (W σ₀ a).cell ∈ L)
    (hb : (W σ₀ b).cell ∈ L) (he : projCode L (W σ₀ a) = projCode L (W σ₀ b)) :
    ProjEq (· ∈ L) (W σ₀ a) (W σ₀ b) :=
  projCode_injective L _ _ ha hb he (run_crossConsistent a _ fun _ => rfl) (run_crossConsistent b _ fun _ => rfl)

/-- The half-edges of the cells of L: four per entry. -/
def incidentHalfEdges (L : List Cell) : List LatticeHalfEdge :=
  L.flatMap (fun x => [⟨x, .north⟩, ⟨x, .east⟩, ⟨x, .south⟩, ⟨x, .west⟩])

/-- Four half-edges per entry of L. -/
theorem incidentHalfEdges_length (L : List Cell) : (incidentHalfEdges L).length = 4 * L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have e : incidentHalfEdges (x :: L) =
        [⟨x, .north⟩, ⟨x, .east⟩, ⟨x, .south⟩, ⟨x, .west⟩] ++ incidentHalfEdges L := List.flatMap_cons
    have h4 : ([⟨x, .north⟩, ⟨x, .east⟩, ⟨x, .south⟩, ⟨x, .west⟩] : List LatticeHalfEdge).length = 4 := rfl
    rw [e, List.length_append, ih, h4, List.length_cons]
    omega

/-- The half-edges of the cells of L are exactly the half-edges whose cell is in L. -/
theorem mem_incidentHalfEdges (L : List Cell) (p : LatticeHalfEdge) : p ∈ incidentHalfEdges L ↔ p.cell ∈ L := by
  constructor
  · intro hp
    obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp hp
    rcases List.mem_cons.mp hpx with h | hpx
    · rw [h]; exact hx
    rcases List.mem_cons.mp hpx with h | hpx
    · rw [h]; exact hx
    rcases List.mem_cons.mp hpx with h | hpx
    · rw [h]; exact hx
    rcases List.mem_cons.mp hpx with h | hpx
    · rw [h]; exact hx
    exact absurd hpx List.not_mem_nil
  · intro hp
    refine List.mem_flatMap.mpr ⟨p.cell, hp, ?_⟩
    obtain ⟨c, s⟩ := p
    cases s
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (List.mem_cons.mpr (Or.inl rfl)))))))

/-- **The incident physical edges.** Every half-edge p with an endpoint cell in L (p.cell ∈ L or (cross p).cell ∈ L,
boundary edges included) has one of its two representatives p, cross p among the 4 · |L| half-edges of the cells
of L; so the physical edges incident to the cells of L are at most 4 · |L|. -/
theorem incident_edges_bound (L : List Cell) :
    ∃ es : List LatticeHalfEdge, es.length = 4 * L.length ∧
      ∀ p : LatticeHalfEdge, (p.cell ∈ L ∨ (cross p).cell ∈ L) → p ∈ es ∨ cross p ∈ es := by
  refine ⟨incidentHalfEdges L, incidentHalfEdges_length L, ?_⟩
  intro p hp
  rcases hp with hp | hp
  · exact Or.inl ((mem_incidentHalfEdges L p).mpr hp)
  · exact Or.inr ((mem_incidentHalfEdges L (cross p)).mpr hp)

/-- The exit side reads only the symbol at the head cell and the heading. -/
theorem exitSide_congr {w w' : WalkerState} (hs : w.symbols w.cell = w'.symbols w'.cell)
    (hh : w.heading = w'.heading) : exitSide w = exitSide w' := by
  show turn (rotorOf (w.symbols w.cell)) w.heading = turn (rotorOf (w'.symbols w'.cell)) w'.heading
  rw [hs, hh]

/-- **L6 (Appendix C).** The projection commutes with the genuine step while the head is in D. -/
theorem projection_step :
    ∀ (D : Cell → Prop) (w w' : WalkerState), D w.cell → w.cell = w'.cell → w.heading = w'.heading →
      (∀ x : Cell, D x → w.symbols x = w'.symbols x) → (∀ x : Cell, D x → w.visited x = w'.visited x) →
      (∀ p : LatticeHalfEdge, (D p.cell ∨ D (cross p).cell) → w.counters p % 2 = w'.counters p % 2) →
      (step w).cell = (step w').cell ∧ (step w).heading = (step w').heading ∧
        (∀ x : Cell, D x → (step w).symbols x = (step w').symbols x) ∧
        (∀ x : Cell, D x → (step w).visited x = (step w').visited x) ∧
        ∀ p : LatticeHalfEdge, (D p.cell ∨ D (cross p).cell) →
          (step w).counters p % 2 = (step w').counters p % 2 := by
  intro D w w' hD hcell hhead hsym hvis hpar
  have hexit : exitSide w = exitSide w' := by
    apply exitSide_congr _ hhead
    rw [← hcell]
    exact hsym w.cell hD
  refine ⟨?_, hexit, ?_, ?_, ?_⟩
  · show neighbour w.cell (exitSide w) = neighbour w'.cell (exitSide w')
    rw [hcell, hexit]
  · intro x hx
    show (if x = w.cell then w.symbols x + 1 else w.symbols x) =
      (if x = w'.cell then w'.symbols x + 1 else w'.symbols x)
    rw [hcell, hsym x hx]
  · intro x hx
    show (w.visited x || decide (x = w.cell)) = (w'.visited x || decide (x = w'.cell))
    rw [hcell, hvis x hx]
  · intro p hp
    show (w.counters p + if p = ⟨w.cell, exitSide w⟩ ∨ p = cross ⟨w.cell, exitSide w⟩ then 1 else 0) % 2 =
      (w'.counters p + if p = ⟨w'.cell, exitSide w'⟩ ∨ p = cross ⟨w'.cell, exitSide w'⟩ then 1 else 0) % 2
    rw [hcell, hexit, Nat.add_mod, hpar p hp, ← Nat.add_mod]

/-- L6 in the `ProjEq` form. -/
theorem projEq_step {D : Cell → Prop} {w w' : WalkerState} (hD : D w.cell) (h : ProjEq D w w') :
    ProjEq D (step w) (step w') :=
  projection_step D w w' hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Iterated L6: equal projections stay equal for `n` steps while the head of the first run stays in D before
time `n`. The state at time `n` itself may have its head outside D (an exit): its projection is still equal. -/
theorem projEq_run (D : Cell → Prop) (w w' : WalkerState) (h : ProjEq D w w') :
    ∀ n : Nat, (∀ k : Nat, k < n → D (run k w).cell) → ProjEq D (run n w) (run n w') := by
  intro n
  induction n with
  | zero => intro _; exact h
  | succ n ih =>
    intro hk
    exact projEq_step (hk n (Nat.lt_succ_self n)) (ih (fun k hk' => hk k (Nat.lt_succ_of_lt hk')))

/-- **The exit, explicitly.** From equal projections with the head in D the next head cells are equal, inside or
outside D; the step reads no symbol outside D. -/
theorem projEq_exit {D : Cell → Prop} {w w' : WalkerState} (hD : D w.cell) (h : ProjEq D w w') :
    (step w).cell = (step w').cell ∧ (D (step w).cell ↔ D (step w').cell) := by
  have h' := projEq_step hD h
  exact ⟨h'.1, h'.head_mem_iff⟩

/-- Counters before departure: an edge with no endpoint cell in D has not been crossed. -/
theorem counters_zero_before_departure (σ₀ : SymbolField) (D : Cell → Prop) :
    ∀ n : Nat, (∀ k : Nat, k < n → D (W σ₀ k).cell) →
      ∀ p : LatticeHalfEdge, ¬ D p.cell → ¬ D (cross p).cell → (W σ₀ n).counters p = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    intro hk p hp hcp
    have hDn : D (W σ₀ n).cell := hk n (Nat.lt_succ_self n)
    have hne : ¬ (p = ⟨(W σ₀ n).cell, exitSide (W σ₀ n)⟩ ∨ p = cross ⟨(W σ₀ n).cell, exitSide (W σ₀ n)⟩) := by
      rintro (h | h)
      · exact hp (by rw [h]; exact hDn)
      · exact hcp (by rw [h, cross_involutive]; exact hDn)
    show (W σ₀ n).counters p +
        (if p = ⟨(W σ₀ n).cell, exitSide (W σ₀ n)⟩ ∨ p = cross ⟨(W σ₀ n).cell, exitSide (W σ₀ n)⟩ then 1 else 0) = 0
    rw [ite_eq_right hne, ih (fun k hk' => hk k (Nat.lt_succ_of_lt hk')) p hp hcp]

/-- **L6b (Appendix C).** Before the head leaves D: outside D every cell is unvisited and keeps its start symbol, and
no edge without an endpoint in D has been crossed. -/
theorem before_departure :
    ∀ (σ₀ : SymbolField) (n : Nat) (D : Cell → Prop), (∀ k : Nat, k < n → D (W σ₀ k).cell) →
      (∀ x : Cell, ¬ D x → (W σ₀ n).visited x = false ∧ (W σ₀ n).symbols x = σ₀ x) ∧
      ∀ p : LatticeHalfEdge, ¬ D p.cell → ¬ D (cross p).cell → (W σ₀ n).counters p = 0 := by
  intro σ₀ n D hk
  have hvis : ∀ x : Cell, ¬ D x → (W σ₀ n).visited x = false := by
    intro x hx
    cases hv : (W σ₀ n).visited x with
    | false => rfl
    | true =>
      obtain ⟨k, hkn, rfl⟩ := (W_visited_iff σ₀ n x).mp hv
      exact absurd (hk k hkn) hx
  exact ⟨fun x hx => ⟨hvis x hx, unvisited_symbols_start σ₀ n x (hvis x hx)⟩,
    counters_zero_before_departure σ₀ D n hk⟩

/-- **A bounded pigeonhole.** N + 1 arguments 0, …, N with values below N contain a repetition a < b ≤ N. -/
theorem bounded_pigeonhole (N : Nat) (f : Nat → Nat) (hf : ∀ k, k ≤ N → f k < N) :
    ∃ a b, a < b ∧ b ≤ N ∧ f a = f b := by
  apply Classical.byContradiction
  intro hno
  have hinj : ∀ a b, a ≤ N → b ≤ N → f a = f b → a = b := by
    intro a b ha hb he
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact absurd ⟨a, b, h, hb, he⟩ hno
    · exact h
    · exact absurd ⟨b, a, h, ha, he.symm⟩ hno
  have nd : ((List.range (N + 1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb hne he
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    exact hne (hinj a b (by omega) (by omega) he)
  have hsub : (List.range (N + 1)).map f ⊆ List.range N := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
    have hk' := List.mem_range.mp hk
    exact List.mem_range.mpr (hf k (by omega))
  have hlen := nd.length_le_of_subset hsub
  rw [List.length_map, List.length_range, List.length_range] at hlen
  omega

/-- **The bound on running projected states.** If the head of the actual walk stays in the cells of L up to time
S = |L| · 2 ^ (7 · |L| + 2), two times a < b ≤ S have equal projections on L. Nothing is assumed beyond the head
staying in L: the code bound, the code injectivity, cross-consistency and the pigeonhole are proved. -/
theorem running_projection_repeats (σ₀ : SymbolField) (L : List Cell)
    (hin : ∀ k, k ≤ L.length * 2 ^ (7 * L.length + 2) → (W σ₀ k).cell ∈ L) :
    ∃ a b, a < b ∧ b ≤ L.length * 2 ^ (7 * L.length + 2) ∧ ProjEq (· ∈ L) (W σ₀ a) (W σ₀ b) := by
  obtain ⟨a, b, hab, hb, he⟩ := bounded_pigeonhole (L.length * 2 ^ (7 * L.length + 2))
    (fun k => projCode L (W σ₀ k)) (fun k hk => projCode_lt L _ (hin k hk))
  exact ⟨a, b, hab, hb, projCode_injective_W σ₀ L a b (hin a (by omega)) (hin b hb) he⟩

/-- The bound is monotone in the number of entries. -/
theorem projectedStateBound_mono {m m' : Nat} (h : m ≤ m') : projectedStateBound m ≤ projectedStateBound m' :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) (by omega))

/-- A list presents the same cells as a duplicate-free list that is no longer. -/
theorem exists_nodup_presentation (L : List Cell) :
    ∃ L' : List Cell, L'.Nodup ∧ L'.length ≤ L.length ∧ ∀ x : Cell, x ∈ L' ↔ x ∈ L := by
  induction L with
  | nil => exact ⟨[], List.nodup_nil, Nat.le_refl 0, fun _ => Iff.rfl⟩
  | cons a L ih =>
    obtain ⟨L', hnd, hlen, hmem⟩ := ih
    by_cases ha : a ∈ L
    · refine ⟨L', hnd, by rw [List.length_cons]; omega, fun x => ?_⟩
      rw [hmem, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact ha
        · exact hx
    · refine ⟨a :: L', List.nodup_cons.mpr ⟨fun h => ha ((hmem a).mp h), hnd⟩,
        by rw [List.length_cons, List.length_cons]; omega, fun x => ?_⟩
      rw [List.mem_cons, List.mem_cons, hmem]

/-- **Duplicates are conservative.** A duplicate-free list with the members of L is no longer than L, so its bound is
no larger than the bound computed from L. -/
theorem projectedStateBound_nodup_le (L L' : List Cell) (hnd : L'.Nodup) (hmem : ∀ x : Cell, x ∈ L' ↔ x ∈ L) :
    L'.length ≤ L.length ∧ projectedStateBound L'.length ≤ projectedStateBound L.length := by
  have hlen : L'.length ≤ L.length := hnd.length_le_of_subset (fun x hx => (hmem x).mp hx)
  exact ⟨hlen, projectedStateBound_mono hlen⟩

end TurmiteLean.Parity
