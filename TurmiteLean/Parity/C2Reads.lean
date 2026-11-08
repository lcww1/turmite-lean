import TurmiteLean.Parity.StoredArcs

/-!
# The C2 comparison, part 1: the M1 read boundary and the read events

Items 1, 2 and 6 of the m6-c2-comparison commission.

`C2Reads` is the shape of the three pointwise stored-record reads the C2 comparison needs, as plain functions: an F0
answer, an F1 answer and a GUARDED π read (`none` outside the Π-domain, `some` of the stored value inside it). It is
not an oracle type and it is never a free argument of the public wrapper: the only instance the wrapper uses is
`c2ReadsOf R`, taken from the record itself. The finite core (`C2Core.lean`) is generic over the shape only so that
its read-accounting and determinism theorems can be stated.

`c2ReadsOf` is the M1 boundary and the ONLY classical definition of the milestone: three classical pointwise
decisions (`R.F0 x`, `R.F1 x`, `R.erase.PiDom x`) and, inside the decided domain, the read `R.π ⟨x, h⟩` with the
decision's own membership proof. Outside the Π-domain nothing of `R.π` is read and no parity value is substituted;
`StoredArcState.π_irrel` records that the stored value does not depend on the membership proof.

`C2Read` is one executed stored-record read: which comparison (F0, F1, the Π-domain decision, the guarded π value),
its generated position, the cell and the answer actually used. There is no rotor read event: the rotor comparison
reads the observation's CAPTURED values and touches neither the record nor an oracle.

Scope. The adopted M2 construction is continued within its recorded scope. M1 is used only in its established sense
of individual pointwise stored-field or domain reads: the decisions `R.F0 x`, `R.F1 x` and `R.erase.PiDom x`, and the
guarded read `R.π ⟨x, h⟩` inside that domain, all inside `c2ReadsOf`. This remains a mathematical operational model
until U1 is resolved: the public R-dependent wrapper is not claimed executable merely because its list processing is
computable. Everything is symbolic: no trajectory or concrete candidate is evaluated, and no synthetic witness, Golly
run, extraction or validation rerun is involved. The comparison adds no external question and regenerates no
transcript. The correctness theorems are conditional on input authenticity; the checker is not an authenticity test
for arbitrary R. Not done here: no fold of the checker over the candidate population, no candidate labels, no Λ, no
procedure P, no achievement (c), no determination or non-determination claim on R, no parity recovery, no residual
elimination, no Addendum 4, no `arcsAtt` integration and no complete stored-record construction.
-/

namespace TurmiteLean.Parity

/-! ## The read shape and the M1 boundary -/

/-- The three pointwise stored-record reads of the C2 comparison, as plain functions. Not an oracle type: the public
wrapper only ever uses `c2ReadsOf R`, taken from the record itself. -/
structure C2Reads where
  /-- The F0 answer at a cell. -/
  f0 : Cell → Bool
  /-- The F1 answer at a cell. -/
  f1 : Cell → Bool
  /-- The GUARDED π read: `none` outside the Π-domain, `some` of the stored value inside it. -/
  pi : Cell → Option Parity

open Classical in
/-- **The M1 boundary.** Three classical pointwise decisions (`R.F0 x`, `R.F1 x`, `R.erase.PiDom x`) and the guarded
read of `R.π` inside its own domain, with the decision's own membership proof. The ONLY classical definition of the
milestone; it decides no equality of records or of oracle functions and no global proposition. -/
noncomputable def c2ReadsOf (R : StoredArcState) : C2Reads :=
  ⟨fun x => decide (R.F0 x), fun x => decide (R.F1 x),
    fun x => if h : R.erase.PiDom x then some (R.π ⟨x, h⟩) else none⟩

/-- `decide` with an explicitly supplied decision procedure (so that the decision procedure of a read is matched by
unification, not searched for). -/
theorem c2_decide_eq_true_iff {p : Prop} (d : Decidable p) : @decide p d = true ↔ p :=
  @decide_eq_true_iff p d

/-- The F0 read decides `R.F0 x`. -/
theorem c2ReadsOf_f0 (R : StoredArcState) (x : Cell) : (c2ReadsOf R).f0 x = true ↔ R.F0 x :=
  c2_decide_eq_true_iff _

/-- The F1 read decides `R.F1 x`. -/
theorem c2ReadsOf_f1 (R : StoredArcState) (x : Cell) : (c2ReadsOf R).f1 x = true ↔ R.F1 x :=
  c2_decide_eq_true_iff _

/-- Inside the Π-domain the guarded read returns the stored value (for any membership proof). -/
theorem c2ReadsOf_pi_of_dom (R : StoredArcState) (x : Cell) (h : R.erase.PiDom x) :
    (c2ReadsOf R).pi x = some (R.π ⟨x, h⟩) :=
  dite_eq_left h

/-- Outside the Π-domain the guarded read returns `none`: no out-of-domain read, no substituted parity. -/
theorem c2ReadsOf_pi_of_not_dom (R : StoredArcState) (x : Cell) (h : ¬ R.erase.PiDom x) :
    (c2ReadsOf R).pi x = none :=
  dite_eq_right h

/-- The guarded read answers exactly on R's own Π-domain. -/
theorem c2ReadsOf_pi_isSome (R : StoredArcState) (x : Cell) :
    ((c2ReadsOf R).pi x).isSome = true ↔ R.erase.PiDom x := by
  by_cases h : R.erase.PiDom x
  · rw [c2ReadsOf_pi_of_dom R x h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [c2ReadsOf_pi_of_not_dom R x h]
    exact ⟨fun hn => absurd hn Bool.false_ne_true, fun hx => absurd hx h⟩

/-- A guarded read returns `v` exactly when the cell is in R's Π-domain and the stored value there is `v`. -/
theorem c2ReadsOf_pi_some_iff (R : StoredArcState) (x : Cell) (v : Parity) :
    (c2ReadsOf R).pi x = some v ↔ ∃ h : R.erase.PiDom x, R.π ⟨x, h⟩ = v := by
  by_cases h : R.erase.PiDom x
  · rw [c2ReadsOf_pi_of_dom R x h]
    exact ⟨fun e => ⟨h, Option.some.inj e⟩, fun ⟨_, e⟩ => congrArg some e⟩
  · rw [c2ReadsOf_pi_of_not_dom R x h]
    exact ⟨(fun e => nomatch e), fun ⟨h', _⟩ => absurd h' h⟩

/-- **Independence from the membership proof**: the stored value at a cell of the Π-domain does not depend on the
proof of membership (proof irrelevance). -/
theorem StoredArcState.π_irrel (R : StoredArcState) (x : Cell) (hx hx' : R.erase.PiDom x) :
    R.π ⟨x, hx⟩ = R.π ⟨x, hx'⟩ :=
  rfl

/-! ## The read events -/

/-- **One executed stored-record read** of the comparison: which comparison, its generated position (0-based within
its own generated list), the cell, and the answer actually used. A `pi` event follows a `piDom … true` event at the
same position; there is no rotor event. -/
inductive C2Read where
  /-- An F0 read at a position of the first count-one list. -/
  | f0 (k : Nat) (x : Cell) (b : Bool)
  /-- An F1 read at a position of the second count-one list. -/
  | f1 (k : Nat) (x : Cell) (b : Bool)
  /-- A Π-domain decision at a position of the generated Π list. -/
  | piDom (k : Nat) (x : Cell) (b : Bool)
  /-- A guarded π value read at a position of the generated Π list (inside the decided domain only). -/
  | pi (k : Nat) (x : Cell) (v : Parity)

/-- The cell of a read event. -/
def C2Read.cell : C2Read → Cell
  | .f0 _ x _ => x
  | .f1 _ x _ => x
  | .piDom _ x _ => x
  | .pi _ x _ => x

/-- A read shape agrees with a recorded read when it gives the recorded answer at the recorded cell. -/
def C2Read.AgreesWith (I : C2Reads) : C2Read → Prop
  | .f0 _ x b => I.f0 x = b
  | .f1 _ x b => I.f1 x = b
  | .piDom _ x b => (I.pi x).isSome = b
  | .pi _ x v => I.pi x = some v

end TurmiteLean.Parity
