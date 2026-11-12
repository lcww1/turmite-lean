import TurmiteLean.Parity.FiniteProjection
import TurmiteLean.Parity.NonRepetition

/-!
# A finite code for confined walker states (item 3: the finite encoding)

Item 3 of the m6-confined-duration commission (`docs/m6_confined_duration_instruction_verbatim.md`): the finite
encoding used by the duration theorem of `ConfinedDuration.lean`. Let L be a finite list of cells, m = L.length.

* `symbolBits w x`: the two bits of the four-valued symbol of w at x.
* `arrivalHeadingBit`: one bit for the heading, north and east giving 0, south and west giving 1. At a cell of either
  colour the two headings allowed by `Arrival` (north and south at an even cell, east and west at an odd cell) get
  different bits: `arrival_heading_cases`, `arrivalHeadingBit_injective` and `arrivalHeadingBit_lt_two` are closed
  finite tables over `Bool` and `Side`, checked by `decide`.
* `carrierCode L w`: the index of the head cell in L, plus m times the sum of the heading bit and twice the binary
  value of the 2 * m symbol bits of the entries of L.

`W_heading_cases`: on the actual walk the heading is one of the two Arrival-compatible headings of the head cell's
colour; `Arrival` is derived from the walk (`arrival_W`), not assumed. `carrierCode_lt`: with the head in L the code
is below 2 * m * 4 ^ m (m head positions, two headings, 4 ^ m symbol patterns on L). `carrierCode_decode`: equal
codes of two states with heads in L give equal head cells, equal heading bits and equal symbols at every entry of L;
the heading itself is recovered from its bit through Arrival in `ConfinedDuration.lean`.

The code counts the head's position, two headings and four-valued symbols on L: it contains no visited bit and no
crossing-counter bit. It is not the reviewed `projCode` of `FiniteProjection.lean` (two heading bits and seven bits
per cell, with the bound m * 2 ^ (7 * m + 2)); that code and its bound are not used here. The three definitions are
plain functions used inside proofs as a counting device, not an interface, a generator or a procedure. Nothing is
evaluated.
-/

namespace TurmiteLean.Parity

/-- **The two symbol bits** of the walker state `w` at the cell `x`: the symbol value and its half, each reduced
modulo 2. -/
def symbolBits (w : WalkerState) (x : Cell) : List Nat :=
  [(w.symbols x).val, (w.symbols x).val / 2].map (· % 2)

/-- **The heading bit**: north and east give 0, south and west give 1, so that the two Arrival-compatible headings
of either colour (north and south, east and west) get different bits. -/
def arrivalHeadingBit : Side → Nat
  | Side.north => 0
  | Side.east => 0
  | Side.south => 1
  | Side.west => 1

/-- **The carrier code** of `w` relative to the list `L`: the index of the head cell in `L`, plus `L.length` times
the heading bit plus twice the binary value of the symbol bits of the entries of `L`. -/
def carrierCode (L : List Cell) (w : WalkerState) : Nat :=
  L.idxOf w.cell + L.length * (arrivalHeadingBit w.heading + 2 * bitValue (L.flatMap (symbolBits w)))

/-- **The two Arrival-compatible headings** (a closed finite table over `Bool` and `Side`): if the incoming side is
an entry side of the colour `odd`, the heading is east or west at an odd cell, north or south at an even one. -/
theorem arrival_heading_cases : ∀ (odd : Bool) (h : Side), entryB odd h.opposite = true →
    h = (if odd then Side.east else Side.north) ∨ h = (if odd then Side.west else Side.south) := by
  intro odd h
  cases odd <;> cases h <;> decide

/-- The heading bit separates the two Arrival-compatible headings of each colour (a closed finite table). -/
theorem arrivalHeadingBit_injective : ∀ (odd : Bool) (h h' : Side), entryB odd h.opposite = true → entryB odd h'.opposite = true →
    arrivalHeadingBit h = arrivalHeadingBit h' → h = h' := by
  intro odd h h'
  cases odd <;> cases h <;> cases h' <;> decide

/-- The heading bit is a bit (a closed finite table over `Side`). -/
theorem arrivalHeadingBit_lt_two : ∀ (h : Side), arrivalHeadingBit h < 2 := by
  intro h
  cases h <;> decide

/-- **Two headings on the actual walk**: at every time the heading is one of the two Arrival-compatible headings of
the head cell's colour; `Arrival` is derived from the walk (`arrival_W`). -/
theorem W_heading_cases : ∀ (σ₀ : SymbolField) (n : Nat),
    (W σ₀ n).heading = (if oddColour (W σ₀ n).cell then Side.east else Side.north) ∨
    (W σ₀ n).heading = (if oddColour (W σ₀ n).cell then Side.west else Side.south) := by
  intro σ₀ n
  have h : entryB (oddColour (W σ₀ n).cell) (W σ₀ n).heading.opposite = true := arrival_W σ₀ n
  exact arrival_heading_cases (oddColour (W σ₀ n).cell) (W σ₀ n).heading h

/-- Two symbol bits per entry of `L` (repeated entries included). -/
theorem symbolBits_flatMap_length : ∀ (w : WalkerState) (L : List Cell), (L.flatMap (symbolBits w)).length = 2 * L.length := by
  intro w L
  induction L with
  | nil => rfl
  | cons x L ih =>
    have h2 : (symbolBits w x).length = 2 := rfl
    rw [List.flatMap_cons, List.length_append, ih, h2, List.length_cons]
    omega

/-- The binary value of the symbol bits of `L` is below 4 ^ L.length (`bitValue_lt`, every entry being a bit). -/
theorem symbolBits_value_lt : ∀ (w : WalkerState) (L : List Cell), bitValue (L.flatMap (symbolBits w)) < 4 ^ L.length := by
  intro w L
  have hbits : ∀ b, b ∈ L.flatMap (symbolBits w) → b < 2 := by
    intro b hb
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hb
    exact mem_map_mod_two hx
  have h := bitValue_lt (L.flatMap (symbolBits w)) hbits
  rw [symbolBits_flatMap_length, Nat.pow_mul] at h
  exact h

/-- **The code bound**: with the head in `L` the carrier code is below 2 * m * 4 ^ m, where m = L.length (m head
positions, two headings, 4 ^ m symbol patterns on `L`). -/
theorem carrierCode_lt : ∀ (L : List Cell) (w : WalkerState), w.cell ∈ L → carrierCode L w < 2 * L.length * 4 ^ L.length := by
  intro L w hw
  have hi : L.idxOf w.cell < L.length := List.idxOf_lt_length_iff.mpr hw
  have hh : arrivalHeadingBit w.heading < 2 := arrivalHeadingBit_lt_two w.heading
  have hv : bitValue (L.flatMap (symbolBits w)) < 4 ^ L.length := symbolBits_value_lt w L
  have h1 : L.length * (arrivalHeadingBit w.heading + 2 * bitValue (L.flatMap (symbolBits w)) + 1) ≤
      L.length * (2 * 4 ^ L.length) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at h1
  have h2 : L.length * (2 * 4 ^ L.length) = 2 * L.length * 4 ^ L.length := by
    rw [Nat.mul_left_comm L.length 2 (4 ^ L.length), Nat.mul_assoc 2 L.length (4 ^ L.length)]
  show L.idxOf w.cell + L.length * (arrivalHeadingBit w.heading + 2 * bitValue (L.flatMap (symbolBits w))) <
    2 * L.length * 4 ^ L.length
  omega

/-- **Decoding**: equal carrier codes of two states with heads in `L` give equal head cells, equal heading bits and
equal symbols at every entry of `L`. A statement about two states; no walk is involved. -/
theorem carrierCode_decode : ∀ (L : List Cell) (w w' : WalkerState), w.cell ∈ L → w'.cell ∈ L → carrierCode L w = carrierCode L w' →
    w.cell = w'.cell ∧ arrivalHeadingBit w.heading = arrivalHeadingBit w'.heading ∧
      ∀ (x : Cell), x ∈ L → w.symbols x = w'.symbols x := by
  intro L w w' hw hw' he
  have hi : L.idxOf w.cell < L.length := List.idxOf_lt_length_iff.mpr hw
  have hi' : L.idxOf w'.cell < L.length := List.idxOf_lt_length_iff.mpr hw'
  have hpos : 0 < L.length := by omega
  have he' : L.idxOf w.cell + L.length * (arrivalHeadingBit w.heading + 2 * bitValue (L.flatMap (symbolBits w))) =
      L.idxOf w'.cell + L.length * (arrivalHeadingBit w'.heading + 2 * bitValue (L.flatMap (symbolBits w'))) := he
  have hidx : L.idxOf w.cell = L.idxOf w'.cell := by
    have h1 : (L.idxOf w.cell + L.length * (arrivalHeadingBit w.heading + 2 * bitValue (L.flatMap (symbolBits w)))) %
          L.length =
        (L.idxOf w'.cell + L.length * (arrivalHeadingBit w'.heading + 2 * bitValue (L.flatMap (symbolBits w')))) %
          L.length := by rw [he']
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h1
    exact h1
  have hrest : arrivalHeadingBit w.heading + 2 * bitValue (L.flatMap (symbolBits w)) =
      arrivalHeadingBit w'.heading + 2 * bitValue (L.flatMap (symbolBits w')) := by
    have h2 : (L.idxOf w.cell + L.length * (arrivalHeadingBit w.heading + 2 * bitValue (L.flatMap (symbolBits w)))) /
          L.length =
        (L.idxOf w'.cell + L.length * (arrivalHeadingBit w'.heading + 2 * bitValue (L.flatMap (symbolBits w')))) /
          L.length := by rw [he']
    rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hi,
      Nat.div_eq_of_lt hi'] at h2
    omega
  have hh := arrivalHeadingBit_lt_two w.heading
  have hh' := arrivalHeadingBit_lt_two w'.heading
  have hhead : arrivalHeadingBit w.heading = arrivalHeadingBit w'.heading := by omega
  have hval : bitValue (L.flatMap (symbolBits w)) = bitValue (L.flatMap (symbolBits w')) := by omega
  have hcell : w.cell = w'.cell := by
    have get : ∀ (a b : Nat) (ha : a < L.length) (hb : b < L.length), a = b → L[a] = L[b] := by
      intro a b ha hb hab
      subst hab
      rfl
    exact (List.getElem_idxOf hi).symm.trans ((get _ _ hi hi' hidx).trans (List.getElem_idxOf hi'))
  have hbit : ∀ (v : WalkerState) (b : Nat), b ∈ L.flatMap (symbolBits v) → b < 2 := by
    intro v b hb
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hb
    exact mem_map_mod_two hx
  have hbits : L.flatMap (symbolBits w) = L.flatMap (symbolBits w') :=
    bitValue_injective _ _ (by rw [symbolBits_flatMap_length, symbolBits_flatMap_length]) (hbit w) (hbit w') hval
  have hblocks : ∀ (M : List Cell), M.flatMap (symbolBits w) = M.flatMap (symbolBits w') →
      ∀ x, x ∈ M → symbolBits w x = symbolBits w' x := by
    intro M
    induction M with
    | nil => intro _ x hx; exact absurd hx List.not_mem_nil
    | cons y M ih =>
      intro h
      rw [List.flatMap_cons, List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (show (symbolBits w y).length = (symbolBits w' y).length from rfl)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h1
      · exact ih h2 x hx'
  refine ⟨hcell, hhead, fun x hx => ?_⟩
  have hx2 : [(w.symbols x).val % 2, (w.symbols x).val / 2 % 2] =
      [(w'.symbols x).val % 2, (w'.symbols x).val / 2 % 2] := hblocks L hbits x hx
  obtain ⟨e1, hx3⟩ := List.cons.inj hx2
  obtain ⟨e2, _⟩ := List.cons.inj hx3
  apply Fin.ext
  have := (w.symbols x).isLt
  have := (w'.symbols x).isLt
  omega

end TurmiteLean.Parity
