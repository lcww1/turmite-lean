import TurmiteLean.Parity.C2Reads
import TurmiteLean.Parity.TableFossils

/-!
# The C2 comparison, part 2: the finite Boolean comparison core and the executed-read account

Items 1, 2 and 4 of the m6-c2-comparison commission.

The four finite comparisons, as Boolean list operations over computed data only:
* `c2RotorsOk F rotors`: the captured input rotors against the candidate's decoded rotors `rotorOf (tableSymbols F x)`,
  over the captured rotor list (no record read, no oracle question);
* `c2F0Ok I F r₁`: the F0 answer against the computed exchange decision `tableExchanged F r₁` of the ORIGINAL table F,
  over the first count-one list `traceCountOne r₁`;
* `c2F1Ok I F₁ r₂`: the F1 answer against the computed exchange decision `tableExchanged F₁ r₂` of the computed LAP
  table F₁, over the second count-one list `traceCountOne r₂`;
* `c2PiOk I F pi`: the guarded check `c2PiCheck` over the generated Π list `pi` — outside R's Π-domain (`none`) the
  clause is vacuously true and nothing is read or substituted; inside it, the stored value against the parity of the
  ORIGINAL table F.

Evaluation policy (collect-all). `c2Core` first COLLECTS the comparison data in full — the ordered read lists
`c2ReadsF0 I 0 (traceCountOne r₁)`, `c2ReadsF1 I 0 (traceCountOne r₂)` and `c2ReadsPi I 0 pi`, at every generated
position — and only then decides the verdict by `c2Verdict`, which receives the collected events and the computed
geometry and NO read shape: every stored answer a verdict uses is a recorded one (`C2Read.check`), and no comparison
short-circuits a read away (`c2Core_eq_verdict`). The decided Booleans are the direct list tests (`c2Core_f0Ok`,
`c2Core_f1Ok`, `c2Core_piOk`). Counting convention: one event per F0 read, per F1 read, per Π-domain decision and per
guarded π value read; none for the rotor comparison, which reads the captured list.

Proved here: the four comparisons as their exact clauses (`c2RotorsOk_iff`, `c2F0Ok_iff`, `c2F1Ok_iff`, `c2PiOk_iff`);
the exact guarded π clause on the record's own reads (`c2PiOk_readsOf_iff`, `c2PiOk_readsOf_vacuous`) and the F0 and
F1 clauses (`c2F0Ok_readsOf_iff`, `c2F1Ok_readsOf_iff`); the executed-read account — every read in its generated
domain at its generated position with the answer used (`mem_c2ReadsF0`, `mem_c2ReadsF1`, `mem_c2ReadsPi`,
`c2Core_reads_mem`, `c2Core_reads_agrees`), π values read only inside R's own domain (`c2ReadsPi_pi_in_dom`), each
π value accompanied at its position by its own positive domain decision (`c2ReadsPi_pi_guarded`, a co-membership
statement; the list ORDER — the decision immediately before its value — is `c2ReadsPi_pi_adjacent` in
`C2ReadOrder.lean`), the exact and the
bounded read counts (`c2Core_reads_length`, `c2Core_reads_length_le`); and determinism on the recorded reads
(`c2Core_det`: agreement on the recorded reads gives the same verdicts AND the same account).

The core takes no record, oracle, index, period, history, certificate or proof; it reads the record only through the
three read functions of its shape, at the generated cells. It makes no classical decision and chooses no answer: its
only non-constructive footprint is that of the reviewed decoder it reads (`tableSymbols`, `tableExchanged`).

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

/-! ## The four finite comparisons -/

/-- **The rotor comparison** over the CAPTURED rotor list: each captured value against the candidate's decoded rotor.
No read of the record and no oracle question. -/
def c2RotorsOk (F : SymbolTable) (rotors : List (Cell × Rotor)) : Bool :=
  rotors.all (fun p => decide (p.2 = rotorOf (tableSymbols F p.1)))

/-- **The F0 comparison** over the first count-one list, against the computed exchange decision of the ORIGINAL
table. -/
def c2F0Ok (I : C2Reads) (F : SymbolTable) (r₁ : ReplayResult) : Bool :=
  (traceCountOne r₁).all (fun x => decide (I.f0 x = tableExchanged F r₁ x))

/-- **The F1 comparison** over the second count-one list, against the computed exchange decision of the computed LAP
table. -/
def c2F1Ok (I : C2Reads) (F₁ : SymbolTable) (r₂ : ReplayResult) : Bool :=
  (traceCountOne r₂).all (fun x => decide (I.f1 x = tableExchanged F₁ r₂ x))

/-- **The guarded π check at one cell**: outside the Π-domain (`none`) the clause is vacuously true — no parity value
is substituted and nothing is read; inside it, the stored value against the parity of the ORIGINAL table. -/
def c2PiCheck (I : C2Reads) (F : SymbolTable) (x : Cell) : Bool :=
  match I.pi x with
  | none => true
  | some v => decide (v = parity (tableSymbols F x))

/-- **The π comparison** over the generated Π list, cell by cell with the guard. -/
def c2PiOk (I : C2Reads) (F : SymbolTable) (pi : List Cell) : Bool :=
  pi.all (c2PiCheck I F)

/-! ## The collected comparison data and the verdict -/

/-- The F0 reads at the positions k, k + 1, … of a list, each with the answer used. -/
def c2ReadsF0 (I : C2Reads) : Nat → List Cell → List C2Read
  | _, [] => []
  | k, x :: xs => .f0 k x (I.f0 x) :: c2ReadsF0 I (k + 1) xs

/-- The F1 reads at the positions k, k + 1, … of a list, each with the answer used. -/
def c2ReadsF1 (I : C2Reads) : Nat → List Cell → List C2Read
  | _, [] => []
  | k, x :: xs => .f1 k x (I.f1 x) :: c2ReadsF1 I (k + 1) xs

/-- The reads at one position of the Π list: the domain decision, then — inside the domain only — the guarded value. -/
def c2PiReadsAt (I : C2Reads) (k : Nat) (x : Cell) : List C2Read :=
  match I.pi x with
  | none => [.piDom k x false]
  | some v => [.piDom k x true, .pi k x v]

/-- The Π reads at the positions k, k + 1, … of a list. -/
def c2ReadsPi (I : C2Reads) : Nat → List Cell → List C2Read
  | _, [] => []
  | k, x :: xs => c2PiReadsAt I k x ++ c2ReadsPi I (k + 1) xs

/-- **The verdict of one recorded read** against the computed geometry, timestamps explicit: an F0 answer against the
exchange decision of the ORIGINAL table `F` on its trace `r₁`; an F1 answer against that of the computed LAP table
`F₁` on `r₂`; a guarded π value against the parity of the ORIGINAL table `F`; a domain decision passes by itself
(outside the domain the clause is vacuous, inside it the value event that follows carries the check). -/
def C2Read.check (F : SymbolTable) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult) : C2Read → Bool
  | .f0 _ x b => decide (b = tableExchanged F r₁ x)
  | .f1 _ x b => decide (b = tableExchanged F₁ r₂ x)
  | .piDom _ _ _ => true
  | .pi _ x v => decide (v = parity (tableSymbols F x))

/-- **The comparison evidence**: the four verdicts and the ordered account of the stored-record reads performed. -/
structure C2Evidence where
  /-- The rotor verdict (captured values only). -/
  rotorsOk : Bool
  /-- The F0 verdict. -/
  f0Ok : Bool
  /-- The F1 verdict. -/
  f1Ok : Bool
  /-- The guarded π verdict. -/
  piOk : Bool
  /-- The ordered account of the stored-record reads: F0 reads, then F1 reads, then the Π reads. -/
  reads : List C2Read

/-- Acceptance: all four comparisons pass. -/
def C2Evidence.accepted (e : C2Evidence) : Bool := e.rotorsOk && e.f0Ok && e.f1Ok && e.piOk

/-- **The verdict from collected data**: it receives the captured rotor list, the computed geometry and the three
COLLECTED read lists, and no read shape, so every stored answer it uses is a recorded one. -/
def c2Verdict (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (readsF0 readsF1 readsPi : List C2Read) : C2Evidence :=
  ⟨c2RotorsOk F rotors, readsF0.all (C2Read.check F r₁ F₁ r₂), readsF1.all (C2Read.check F r₁ F₁ r₂),
    readsPi.all (C2Read.check F r₁ F₁ r₂), readsF0 ++ readsF1 ++ readsPi⟩

/-- **The finite comparison core** (collect-all): the three read lists are collected in full over their generated
positions, then the verdict is decided from them. Inputs: a read shape, the captured rotor list, the candidate's table
`F`, the first trace `r₁`, the computed lap table `F₁`, the second trace `r₂` and the generated Π list. -/
def c2Core (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (pi : List Cell) : C2Evidence :=
  c2Verdict rotors F r₁ F₁ r₂ (c2ReadsF0 I 0 (traceCountOne r₁)) (c2ReadsF1 I 0 (traceCountOne r₂))
    (c2ReadsPi I 0 pi)

/-! ## The comparisons as their clauses -/

/-- The rotor comparison is exactly agreement of every captured value with the decoded rotor. -/
theorem c2RotorsOk_iff (F : SymbolTable) (rotors : List (Cell × Rotor)) :
    c2RotorsOk F rotors = true ↔ ∀ p ∈ rotors, p.2 = rotorOf (tableSymbols F p.1) := by
  show rotors.all _ = true ↔ _
  rw [List.all_eq_true]
  exact ⟨fun h p hp => of_decide_eq_true (h p hp), fun h p hp => decide_eq_true (h p hp)⟩

/-- The F0 comparison is exactly agreement of the F0 answer with the computed decision on the first count-one list. -/
theorem c2F0Ok_iff (I : C2Reads) (F : SymbolTable) (r₁ : ReplayResult) :
    c2F0Ok I F r₁ = true ↔ ∀ x ∈ traceCountOne r₁, I.f0 x = tableExchanged F r₁ x := by
  show (traceCountOne r₁).all _ = true ↔ _
  rw [List.all_eq_true]
  exact ⟨fun h x hx => of_decide_eq_true (h x hx), fun h x hx => decide_eq_true (h x hx)⟩

/-- The F1 comparison is exactly agreement of the F1 answer with the computed decision of the lap table on the second
count-one list. -/
theorem c2F1Ok_iff (I : C2Reads) (F₁ : SymbolTable) (r₂ : ReplayResult) :
    c2F1Ok I F₁ r₂ = true ↔ ∀ x ∈ traceCountOne r₂, I.f1 x = tableExchanged F₁ r₂ x := by
  show (traceCountOne r₂).all _ = true ↔ _
  rw [List.all_eq_true]
  exact ⟨fun h x hx => of_decide_eq_true (h x hx), fun h x hx => decide_eq_true (h x hx)⟩

/-- The guarded check outside the domain: vacuously true. -/
theorem c2PiCheck_of_none (I : C2Reads) (F : SymbolTable) (x : Cell) (h : I.pi x = none) : c2PiCheck I F x = true := by
  delta c2PiCheck
  rw [h]

/-- The guarded check inside the domain: the stored value against the parity of the original table. -/
theorem c2PiCheck_of_some (I : C2Reads) (F : SymbolTable) (x : Cell) (v : Parity) (h : I.pi x = some v) :
    c2PiCheck I F x = decide (v = parity (tableSymbols F x)) := by
  delta c2PiCheck
  rw [h]

/-- The guarded check is exactly the implication "every value read equals the parity". -/
theorem c2PiCheck_iff (I : C2Reads) (F : SymbolTable) (x : Cell) :
    c2PiCheck I F x = true ↔ ∀ v : Parity, I.pi x = some v → v = parity (tableSymbols F x) := by
  cases h : I.pi x with
  | none =>
    rw [c2PiCheck_of_none I F x h]
    exact ⟨(fun _ v hv => nomatch hv), fun _ => rfl⟩
  | some w =>
    rw [c2PiCheck_of_some I F x w h]
    constructor
    · intro hw v hv
      rw [← Option.some.inj hv]
      exact of_decide_eq_true hw
    · intro hv
      exact decide_eq_true (hv w rfl)

/-- The π comparison is exactly the guarded implication at every cell of the Π list. -/
theorem c2PiOk_iff (I : C2Reads) (F : SymbolTable) (pi : List Cell) :
    c2PiOk I F pi = true ↔ ∀ x ∈ pi, ∀ v : Parity, I.pi x = some v → v = parity (tableSymbols F x) := by
  show pi.all (c2PiCheck I F) = true ↔ _
  rw [List.all_eq_true]
  exact ⟨fun h x hx => (c2PiCheck_iff I F x).mp (h x hx), fun h x hx => (c2PiCheck_iff I F x).mpr (h x hx)⟩

/-- **The exact guarded π clause** on the record's own reads: the Boolean test is the reviewed clause
`∀ x ∈ LPi, ∀ hx : R.erase.PiDom x, R.π ⟨x, hx⟩ = parity σ x` with σ the decoded ORIGINAL table and LPi the generated
list. Outside R's Π-domain the implication is vacuously true; nothing is substituted and no out-of-domain read is
made; the clause holds for EVERY membership proof (`StoredArcState.π_irrel`), and no stronger membership requirement
replaces it. -/
theorem c2PiOk_readsOf_iff (R : StoredArcState) (F : SymbolTable) (pi : List Cell) :
    c2PiOk (c2ReadsOf R) F pi = true ↔
      ∀ x ∈ pi, ∀ hx : R.erase.PiDom x, R.π ⟨x, hx⟩ = parity (tableSymbols F x) := by
  rw [c2PiOk_iff]
  constructor
  · intro h x hx hd
    cases hr : (c2ReadsOf R).pi x with
    | none => exact absurd ((c2ReadsOf_pi_isSome R x).mpr hd) (by rw [hr]; exact Bool.false_ne_true)
    | some w =>
      obtain ⟨h₀, e⟩ := (c2ReadsOf_pi_some_iff R x w).mp hr
      rw [StoredArcState.π_irrel R x hd h₀, e]
      exact h x hx w hr
  · intro h x hx v hv
    obtain ⟨h₀, e⟩ := (c2ReadsOf_pi_some_iff R x v).mp hv
    rw [← e]
    exact h x hx h₀

/-- Vacuous truth outside the domain: a Π list none of whose cells lies in R's Π-domain passes. -/
theorem c2PiOk_readsOf_vacuous (R : StoredArcState) (F : SymbolTable) (pi : List Cell)
    (h : ∀ x ∈ pi, ¬ R.erase.PiDom x) : c2PiOk (c2ReadsOf R) F pi = true :=
  (c2PiOk_readsOf_iff R F pi).mpr (fun x hx hd => absurd hd (h x hx))

/-- The F0 comparison on the record's own reads: `R.F0` against the computed decision on the first count-one list. -/
theorem c2F0Ok_readsOf_iff (R : StoredArcState) (F : SymbolTable) (r₁ : ReplayResult) :
    c2F0Ok (c2ReadsOf R) F r₁ = true ↔ ∀ x ∈ traceCountOne r₁, (R.F0 x ↔ tableExchanged F r₁ x = true) := by
  rw [c2F0Ok_iff]
  constructor
  · intro h x hx
    exact (c2ReadsOf_f0 R x).symm.trans (Bool.eq_iff_iff.mp (h x hx))
  · intro h x hx
    exact Bool.eq_iff_iff.mpr ((c2ReadsOf_f0 R x).trans (h x hx))

/-- The F1 comparison on the record's own reads: `R.F1` against the computed decision of the lap table on the second
count-one list. -/
theorem c2F1Ok_readsOf_iff (R : StoredArcState) (F₁ : SymbolTable) (r₂ : ReplayResult) :
    c2F1Ok (c2ReadsOf R) F₁ r₂ = true ↔ ∀ x ∈ traceCountOne r₂, (R.F1 x ↔ tableExchanged F₁ r₂ x = true) := by
  rw [c2F1Ok_iff]
  constructor
  · intro h x hx
    exact (c2ReadsOf_f1 R x).symm.trans (Bool.eq_iff_iff.mp (h x hx))
  · intro h x hx
    exact Bool.eq_iff_iff.mpr ((c2ReadsOf_f1 R x).trans (h x hx))

/-! ## The F0 and F1 read lists -/

theorem c2ReadsF0_cells (I : C2Reads) (k : Nat) (L : List Cell) : (c2ReadsF0 I k L).map C2Read.cell = L := by
  induction L generalizing k with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) (ih (k + 1))

theorem c2ReadsF0_length (I : C2Reads) (k : Nat) (L : List Cell) : (c2ReadsF0 I k L).length = L.length := by
  induction L generalizing k with
  | nil => rfl
  | cons x xs ih => exact congrArg (· + 1) (ih (k + 1))

/-- **Every F0 read, at its generated position**: the n-th cell of the list, read at position k + n, with the answer
used. -/
theorem mem_c2ReadsF0 (I : C2Reads) (k : Nat) (L : List Cell) (e : C2Read) :
    e ∈ c2ReadsF0 I k L ↔ ∃ n, ∃ h : n < L.length, e = .f0 (k + n) L[n] (I.f0 L[n]) := by
  induction L generalizing k with
  | nil => exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | cons x xs ih =>
    show e ∈ C2Read.f0 k x (I.f0 x) :: c2ReadsF0 I (k + 1) xs ↔ _
    rw [List.mem_cons, ih (k + 1)]
    constructor
    · rintro (h | ⟨n, hn, h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, h⟩
      · exact ⟨n + 1, Nat.succ_lt_succ hn,
          h.trans (congrArg (fun m => C2Read.f0 m xs[n] (I.f0 xs[n])) (Nat.add_right_comm k 1 n))⟩
    · rintro ⟨n, hn, h⟩
      cases n with
      | zero => exact Or.inl h
      | succ n =>
        have hn' : n < xs.length := Nat.lt_of_succ_lt_succ hn
        exact Or.inr ⟨n, hn',
          h.trans (congrArg (fun m => C2Read.f0 m xs[n] (I.f0 xs[n])) (Nat.add_right_comm k 1 n).symm)⟩

/-- Every recorded F0 answer is the answer of the read shape at the recorded cell. -/
theorem c2ReadsF0_agrees (I : C2Reads) (k : Nat) (L : List Cell) : ∀ e ∈ c2ReadsF0 I k L, e.AgreesWith I := by
  intro e he
  obtain ⟨n, _, rfl⟩ := (mem_c2ReadsF0 I k L e).mp he
  exact rfl

theorem c2ReadsF1_cells (I : C2Reads) (k : Nat) (L : List Cell) : (c2ReadsF1 I k L).map C2Read.cell = L := by
  induction L generalizing k with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) (ih (k + 1))

theorem c2ReadsF1_length (I : C2Reads) (k : Nat) (L : List Cell) : (c2ReadsF1 I k L).length = L.length := by
  induction L generalizing k with
  | nil => rfl
  | cons x xs ih => exact congrArg (· + 1) (ih (k + 1))

/-- **Every F1 read, at its generated position.** -/
theorem mem_c2ReadsF1 (I : C2Reads) (k : Nat) (L : List Cell) (e : C2Read) :
    e ∈ c2ReadsF1 I k L ↔ ∃ n, ∃ h : n < L.length, e = .f1 (k + n) L[n] (I.f1 L[n]) := by
  induction L generalizing k with
  | nil => exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | cons x xs ih =>
    show e ∈ C2Read.f1 k x (I.f1 x) :: c2ReadsF1 I (k + 1) xs ↔ _
    rw [List.mem_cons, ih (k + 1)]
    constructor
    · rintro (h | ⟨n, hn, h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, h⟩
      · exact ⟨n + 1, Nat.succ_lt_succ hn,
          h.trans (congrArg (fun m => C2Read.f1 m xs[n] (I.f1 xs[n])) (Nat.add_right_comm k 1 n))⟩
    · rintro ⟨n, hn, h⟩
      cases n with
      | zero => exact Or.inl h
      | succ n =>
        have hn' : n < xs.length := Nat.lt_of_succ_lt_succ hn
        exact Or.inr ⟨n, hn',
          h.trans (congrArg (fun m => C2Read.f1 m xs[n] (I.f1 xs[n])) (Nat.add_right_comm k 1 n).symm)⟩

/-- Every recorded F1 answer is the answer of the read shape at the recorded cell. -/
theorem c2ReadsF1_agrees (I : C2Reads) (k : Nat) (L : List Cell) : ∀ e ∈ c2ReadsF1 I k L, e.AgreesWith I := by
  intro e he
  obtain ⟨n, _, rfl⟩ := (mem_c2ReadsF1 I k L e).mp he
  exact rfl

/-! ## The Π read list -/

theorem c2PiReadsAt_of_none (I : C2Reads) (k : Nat) (x : Cell) (h : I.pi x = none) :
    c2PiReadsAt I k x = [.piDom k x false] := by
  delta c2PiReadsAt
  rw [h]

theorem c2PiReadsAt_of_some (I : C2Reads) (k : Nat) (x : Cell) (v : Parity) (h : I.pi x = some v) :
    c2PiReadsAt I k x = [.piDom k x true, .pi k x v] := by
  delta c2PiReadsAt
  rw [h]

theorem mem_c2PiReadsAt (I : C2Reads) (k : Nat) (x : Cell) (e : C2Read) :
    e ∈ c2PiReadsAt I k x ↔ e = .piDom k x (I.pi x).isSome ∨ ∃ v, I.pi x = some v ∧ e = .pi k x v := by
  cases h : I.pi x with
  | none =>
    rw [c2PiReadsAt_of_none I k x h, List.mem_singleton]
    exact ⟨Or.inl, fun h' => h'.elim id (fun ⟨_, hv, _⟩ => nomatch hv)⟩
  | some w =>
    rw [c2PiReadsAt_of_some I k x w h, List.mem_cons, List.mem_singleton]
    constructor
    · rintro (h' | h')
      · exact Or.inl h'
      · exact Or.inr ⟨w, rfl, h'⟩
    · rintro (h' | ⟨v, hv, h'⟩)
      · exact Or.inl h'
      · exact Or.inr (by rw [h', ← Option.some.inj hv])

/-- **Every Π read, at its generated position**: at the n-th cell of the list, position k + n, the domain decision
with the answer used, or a guarded value read with the value used, only where the guarded read returned it. -/
theorem mem_c2ReadsPi (I : C2Reads) (k : Nat) (L : List Cell) (e : C2Read) :
    e ∈ c2ReadsPi I k L ↔ ∃ n, ∃ h : n < L.length,
      e = .piDom (k + n) L[n] (I.pi L[n]).isSome ∨ ∃ v, I.pi L[n] = some v ∧ e = .pi (k + n) L[n] v := by
  induction L generalizing k with
  | nil => exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | cons x xs ih =>
    show e ∈ c2PiReadsAt I k x ++ c2ReadsPi I (k + 1) xs ↔ _
    rw [List.mem_append, mem_c2PiReadsAt, ih (k + 1)]
    constructor
    · rintro (h | ⟨n, hn, h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, h⟩
      · refine ⟨n + 1, Nat.succ_lt_succ hn, ?_⟩
        rw [Nat.add_right_comm k 1 n] at h
        exact h
    · rintro ⟨n, hn, h⟩
      cases n with
      | zero => exact Or.inl h
      | succ n =>
        refine Or.inr ⟨n, Nat.lt_of_succ_lt_succ hn, ?_⟩
        rw [Nat.add_right_comm k 1 n]
        exact h

/-- Every recorded Π read carries the answer of the read shape at the recorded cell. -/
theorem c2ReadsPi_agrees (I : C2Reads) (k : Nat) (L : List Cell) : ∀ e ∈ c2ReadsPi I k L, e.AgreesWith I := by
  intro e he
  obtain ⟨n, _, rfl | ⟨v, hv, rfl⟩⟩ := (mem_c2ReadsPi I k L e).mp he
  · exact rfl
  · exact hv

/-- A guarded value event records a value the read actually returned, at a cell of the list. -/
theorem c2ReadsPi_pi_some (I : C2Reads) (k : Nat) (L : List Cell) (n : Nat) (x : Cell) (v : Parity)
    (h : C2Read.pi n x v ∈ c2ReadsPi I k L) : I.pi x = some v ∧ x ∈ L := by
  obtain ⟨m, hm, h' | ⟨w, hw, h'⟩⟩ := (mem_c2ReadsPi I k L _).mp h
  · exact nomatch h'
  · injection h' with _ hx hv
    subst hx
    subst hv
    exact ⟨hw, List.getElem_mem hm⟩

/-- **The guard accompanies the value** (co-membership, NOT order): every guarded value event has, at the same
position and cell, a positive domain decision somewhere in the same account. This theorem proves membership only;
the list order (the decision immediately before its value) is `c2ReadsPi_pi_adjacent` in `C2ReadOrder.lean`. -/
theorem c2ReadsPi_pi_guarded (I : C2Reads) (k : Nat) (L : List Cell) (n : Nat) (x : Cell) (v : Parity)
    (h : C2Read.pi n x v ∈ c2ReadsPi I k L) : C2Read.piDom n x true ∈ c2ReadsPi I k L := by
  obtain ⟨m, hm, h' | ⟨w, hw, h'⟩⟩ := (mem_c2ReadsPi I k L _).mp h
  · exact nomatch h'
  · injection h' with hn hx _
    subst hn
    subst hx
    refine (mem_c2ReadsPi I k L _).mpr ⟨m, hm, Or.inl ?_⟩
    rw [hw, Option.isSome_some]

/-- **π values are read only within R's own domain**: on the record's own reads, every guarded value event is at a
cell of R's Π-domain and records the stored value there. -/
theorem c2ReadsPi_pi_in_dom (R : StoredArcState) (k : Nat) (L : List Cell) (n : Nat) (x : Cell) (v : Parity)
    (h : C2Read.pi n x v ∈ c2ReadsPi (c2ReadsOf R) k L) :
    R.erase.PiDom x ∧ ∃ hx : R.erase.PiDom x, R.π ⟨x, hx⟩ = v := by
  obtain ⟨hx, e⟩ := (c2ReadsOf_pi_some_iff R x v).mp (c2ReadsPi_pi_some (c2ReadsOf R) k L n x v h).1
  exact ⟨hx, hx, e⟩

/-- On the record's own reads, every recorded domain decision is R's own pointwise Π-domain decision. -/
theorem c2ReadsPi_piDom_decision (R : StoredArcState) (k : Nat) (L : List Cell) (n : Nat) (x : Cell) (b : Bool)
    (h : C2Read.piDom n x b ∈ c2ReadsPi (c2ReadsOf R) k L) : b = true ↔ R.erase.PiDom x := by
  have hag : ((c2ReadsOf R).pi x).isSome = b := c2ReadsPi_agrees (c2ReadsOf R) k L _ h
  rw [← hag]
  exact c2ReadsOf_pi_isSome R x

theorem c2PiReadsAt_length_le (I : C2Reads) (k : Nat) (x : Cell) : (c2PiReadsAt I k x).length ≤ 2 := by
  cases h : I.pi x with
  | none => rw [c2PiReadsAt_of_none I k x h]; exact Nat.le_succ 1
  | some v => rw [c2PiReadsAt_of_some I k x v h]; exact Nat.le_refl 2

/-- The exact Π read count: one domain decision per position, plus one value read per position inside the domain. -/
theorem c2ReadsPi_length (I : C2Reads) (k : Nat) (L : List Cell) :
    (c2ReadsPi I k L).length = L.length + (L.filter (fun x => (I.pi x).isSome)).length := by
  induction L generalizing k with
  | nil => rfl
  | cons x xs ih =>
    show (c2PiReadsAt I k x ++ c2ReadsPi I (k + 1) xs).length = _
    rw [List.length_append, ih (k + 1), List.length_cons]
    cases h : I.pi x with
    | none =>
      have hf : ¬ (fun y => (I.pi y).isSome) x = true := by
        show ¬ (I.pi x).isSome = true
        rw [h]
        exact Bool.false_ne_true
      rw [c2PiReadsAt_of_none I k x h, List.filter_cons_of_neg (p := fun y => (I.pi y).isSome) hf,
        List.length_singleton]
      omega
    | some v =>
      have hf : (fun y => (I.pi y).isSome) x = true := by
        show (I.pi x).isSome = true
        rw [h, Option.isSome_some]
      rw [c2PiReadsAt_of_some I k x v h, List.filter_cons_of_pos (p := fun y => (I.pi y).isSome) hf,
        List.length_cons, List.length_cons, List.length_cons, List.length_nil]
      omega

theorem c2ReadsPi_length_le (I : C2Reads) (k : Nat) (L : List Cell) : (c2ReadsPi I k L).length ≤ 2 * L.length := by
  rw [c2ReadsPi_length]
  have := List.length_filter_le (fun x => (I.pi x).isSome) L
  omega

/-! ## The verdict is decided from the recorded reads -/

theorem c2ReadsF0_all_check (I : C2Reads) (F : SymbolTable) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (k : Nat) (L : List Cell) :
    (c2ReadsF0 I k L).all (C2Read.check F r₁ F₁ r₂) = L.all (fun x => decide (I.f0 x = tableExchanged F r₁ x)) := by
  induction L generalizing k with
  | nil => rfl
  | cons x xs ih => exact congrArg (decide (I.f0 x = tableExchanged F r₁ x) && ·) (ih (k + 1))

theorem c2ReadsF1_all_check (I : C2Reads) (F : SymbolTable) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (k : Nat) (L : List Cell) :
    (c2ReadsF1 I k L).all (C2Read.check F r₁ F₁ r₂) = L.all (fun x => decide (I.f1 x = tableExchanged F₁ r₂ x)) := by
  induction L generalizing k with
  | nil => rfl
  | cons x xs ih => exact congrArg (decide (I.f1 x = tableExchanged F₁ r₂ x) && ·) (ih (k + 1))

theorem c2PiReadsAt_all_check (I : C2Reads) (F : SymbolTable) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (k : Nat) (x : Cell) :
    (c2PiReadsAt I k x).all (C2Read.check F r₁ F₁ r₂) = c2PiCheck I F x := by
  cases h : I.pi x with
  | none =>
    rw [c2PiReadsAt_of_none I k x h, c2PiCheck_of_none I F x h]
    rfl
  | some v =>
    rw [c2PiReadsAt_of_some I k x v h, c2PiCheck_of_some I F x v h, List.all_cons, List.all_cons, List.all_nil,
      Bool.and_true]
    rfl

theorem c2ReadsPi_all_check (I : C2Reads) (F : SymbolTable) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (k : Nat) (L : List Cell) :
    (c2ReadsPi I k L).all (C2Read.check F r₁ F₁ r₂) = c2PiOk I F L := by
  induction L generalizing k with
  | nil => rfl
  | cons x xs ih =>
    show (c2PiReadsAt I k x ++ c2ReadsPi I (k + 1) xs).all (C2Read.check F r₁ F₁ r₂) =
      (c2PiCheck I F x && c2PiOk I F xs)
    rw [List.all_append, ih (k + 1), c2PiReadsAt_all_check]

/-- Acceptance is the conjunction of the four verdicts. -/
theorem C2Evidence.accepted_iff (e : C2Evidence) :
    e.accepted = true ↔ e.rotorsOk = true ∧ e.f0Ok = true ∧ e.f1Ok = true ∧ e.piOk = true := by
  show (e.rotorsOk && e.f0Ok && e.f1Ok && e.piOk) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

/-- **Collect, then decide**: the core is the verdict of its own collected read lists. -/
theorem c2Core_eq_verdict (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) :
    c2Core I rotors F r₁ F₁ r₂ pi = c2Verdict rotors F r₁ F₁ r₂ (c2ReadsF0 I 0 (traceCountOne r₁))
      (c2ReadsF1 I 0 (traceCountOne r₂)) (c2ReadsPi I 0 pi) :=
  rfl

/-- The account of the core: the F0 reads, then the F1 reads, then the Π reads. -/
theorem c2Core_reads (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) :
    (c2Core I rotors F r₁ F₁ r₂ pi).reads =
      c2ReadsF0 I 0 (traceCountOne r₁) ++ c2ReadsF1 I 0 (traceCountOne r₂) ++ c2ReadsPi I 0 pi :=
  rfl

theorem c2Core_rotorsOk (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) :
    (c2Core I rotors F r₁ F₁ r₂ pi).rotorsOk = c2RotorsOk F rotors :=
  rfl

/-- The F0 verdict decided from the recorded reads is the direct F0 comparison. -/
theorem c2Core_f0Ok (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) :
    (c2Core I rotors F r₁ F₁ r₂ pi).f0Ok = c2F0Ok I F r₁ :=
  c2ReadsF0_all_check I F r₁ F₁ r₂ 0 (traceCountOne r₁)

/-- The F1 verdict decided from the recorded reads is the direct F1 comparison. -/
theorem c2Core_f1Ok (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) :
    (c2Core I rotors F r₁ F₁ r₂ pi).f1Ok = c2F1Ok I F₁ r₂ :=
  c2ReadsF1_all_check I F r₁ F₁ r₂ 0 (traceCountOne r₂)

/-- The π verdict decided from the recorded reads is the direct guarded π comparison. -/
theorem c2Core_piOk (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) :
    (c2Core I rotors F r₁ F₁ r₂ pi).piOk = c2PiOk I F pi :=
  c2ReadsPi_all_check I F r₁ F₁ r₂ 0 pi

/-- Acceptance by the core is the conjunction of the four finite comparisons. -/
theorem c2Core_accepted_iff (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) :
    (c2Core I rotors F r₁ F₁ r₂ pi).accepted = true ↔
      c2RotorsOk F rotors = true ∧ c2F0Ok I F r₁ = true ∧ c2F1Ok I F₁ r₂ = true ∧ c2PiOk I F pi = true := by
  rw [C2Evidence.accepted_iff, c2Core_rotorsOk, c2Core_f0Ok, c2Core_f1Ok, c2Core_piOk]

/-! ## The executed-read account of the core -/

/-- **Every read belongs to its generated finite domain**: F0 reads at cells of the first count-one list, F1 reads at
cells of the second, domain decisions and guarded value reads at cells of the generated Π list. -/
theorem c2Core_reads_mem (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) (e : C2Read)
    (he : e ∈ (c2Core I rotors F r₁ F₁ r₂ pi).reads) :
    (∃ n x b, e = .f0 n x b ∧ x ∈ traceCountOne r₁) ∨ (∃ n x b, e = .f1 n x b ∧ x ∈ traceCountOne r₂) ∨
      (∃ n x b, e = .piDom n x b ∧ x ∈ pi) ∨ (∃ n x v, e = .pi n x v ∧ x ∈ pi) := by
  rw [c2Core_reads, List.mem_append, List.mem_append] at he
  rcases he with (h | h) | h
  · obtain ⟨n, hn, rfl⟩ := (mem_c2ReadsF0 I 0 _ e).mp h
    exact Or.inl ⟨_, _, _, rfl, List.getElem_mem hn⟩
  · obtain ⟨n, hn, rfl⟩ := (mem_c2ReadsF1 I 0 _ e).mp h
    exact Or.inr (Or.inl ⟨_, _, _, rfl, List.getElem_mem hn⟩)
  · obtain ⟨n, hn, rfl | ⟨v, _, rfl⟩⟩ := (mem_c2ReadsPi I 0 pi e).mp h
    · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, List.getElem_mem hn⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, List.getElem_mem hn⟩))

/-- The exact read count of the core. -/
theorem c2Core_reads_length (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) :
    (c2Core I rotors F r₁ F₁ r₂ pi).reads.length =
      (traceCountOne r₁).length + (traceCountOne r₂).length +
        (pi.length + (pi.filter (fun x => (I.pi x).isSome)).length) := by
  rw [c2Core_reads, List.length_append, List.length_append, c2ReadsF0_length, c2ReadsF1_length, c2ReadsPi_length]

/-- **The finite read bound** from the generated list lengths (one event per F0 read, per F1 read, per Π-domain
decision and per guarded π read; none for the rotor comparison). -/
theorem c2Core_reads_length_le (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) :
    (c2Core I rotors F r₁ F₁ r₂ pi).reads.length ≤
      (traceCountOne r₁).length + (traceCountOne r₂).length + 2 * pi.length := by
  rw [c2Core_reads, List.length_append, List.length_append, c2ReadsF0_length, c2ReadsF1_length]
  have := c2ReadsPi_length_le I 0 pi
  omega

/-- Every recorded answer of the core is the answer of its read shape. -/
theorem c2Core_reads_agrees (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) :
    ∀ e ∈ (c2Core I rotors F r₁ F₁ r₂ pi).reads, e.AgreesWith I := by
  intro e he
  rw [c2Core_reads, List.mem_append, List.mem_append] at he
  rcases he with (h | h) | h
  · exact c2ReadsF0_agrees I 0 _ e h
  · exact c2ReadsF1_agrees I 0 _ e h
  · exact c2ReadsPi_agrees I 0 _ e h

/-! ## Determinism on the recorded reads -/

theorem c2ReadsF0_det (I I' : C2Reads) (k : Nat) (L : List Cell) (h : ∀ e ∈ c2ReadsF0 I k L, e.AgreesWith I') :
    c2ReadsF0 I' k L = c2ReadsF0 I k L ∧ ∀ x ∈ L, I'.f0 x = I.f0 x := by
  induction L generalizing k with
  | nil => exact ⟨rfl, fun _ hx => absurd hx List.not_mem_nil⟩
  | cons x xs ih =>
    have hx : I'.f0 x = I.f0 x := h (.f0 k x (I.f0 x)) List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (k + 1) (fun e he => h e (List.mem_cons_of_mem _ he))
    refine ⟨?_, ?_⟩
    · show C2Read.f0 k x (I'.f0 x) :: c2ReadsF0 I' (k + 1) xs = C2Read.f0 k x (I.f0 x) :: c2ReadsF0 I (k + 1) xs
      rw [hx, h1]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact h2 y hy

theorem c2ReadsF1_det (I I' : C2Reads) (k : Nat) (L : List Cell) (h : ∀ e ∈ c2ReadsF1 I k L, e.AgreesWith I') :
    c2ReadsF1 I' k L = c2ReadsF1 I k L ∧ ∀ x ∈ L, I'.f1 x = I.f1 x := by
  induction L generalizing k with
  | nil => exact ⟨rfl, fun _ hx => absurd hx List.not_mem_nil⟩
  | cons x xs ih =>
    have hx : I'.f1 x = I.f1 x := h (.f1 k x (I.f1 x)) List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (k + 1) (fun e he => h e (List.mem_cons_of_mem _ he))
    refine ⟨?_, ?_⟩
    · show C2Read.f1 k x (I'.f1 x) :: c2ReadsF1 I' (k + 1) xs = C2Read.f1 k x (I.f1 x) :: c2ReadsF1 I (k + 1) xs
      rw [hx, h1]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact h2 y hy

theorem c2PiReadsAt_congr (I I' : C2Reads) (k : Nat) (x : Cell) (h : I'.pi x = I.pi x) :
    c2PiReadsAt I' k x = c2PiReadsAt I k x := by
  delta c2PiReadsAt
  rw [h]

theorem c2ReadsPi_det (I I' : C2Reads) (k : Nat) (L : List Cell) (h : ∀ e ∈ c2ReadsPi I k L, e.AgreesWith I') :
    c2ReadsPi I' k L = c2ReadsPi I k L ∧ ∀ x ∈ L, I'.pi x = I.pi x := by
  induction L generalizing k with
  | nil => exact ⟨rfl, fun _ hx => absurd hx List.not_mem_nil⟩
  | cons x xs ih =>
    have hhead : ∀ e ∈ c2PiReadsAt I k x, e.AgreesWith I' := fun e he => h e (List.mem_append_left _ he)
    have htail := ih (k + 1) (fun e he => h e (List.mem_append_right _ he))
    have hx : I'.pi x = I.pi x := by
      cases hp : I.pi x with
      | none =>
        have hd : (I'.pi x).isSome = false :=
          hhead (.piDom k x false) (by rw [c2PiReadsAt_of_none I k x hp]; exact List.mem_singleton.mpr rfl)
        cases hq : I'.pi x with
        | none => rfl
        | some w =>
          rw [hq] at hd
          exact absurd hd.symm Bool.false_ne_true
      | some v =>
        exact hhead (.pi k x v)
          (by rw [c2PiReadsAt_of_some I k x v hp]; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    refine ⟨?_, ?_⟩
    · show c2PiReadsAt I' k x ++ c2ReadsPi I' (k + 1) xs = c2PiReadsAt I k x ++ c2ReadsPi I (k + 1) xs
      rw [c2PiReadsAt_congr I I' k x hx, htail.1]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact htail.2 y hy

/-- **Agreement on the recorded reads suffices**: a read shape that agrees with every recorded read gives the same
comparison result AND the same read account. -/
theorem c2Core_det (I I' : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell)
    (h : ∀ e ∈ (c2Core I rotors F r₁ F₁ r₂ pi).reads, e.AgreesWith I') :
    c2Core I' rotors F r₁ F₁ r₂ pi = c2Core I rotors F r₁ F₁ r₂ pi := by
  rw [c2Core_reads] at h
  have h1 := (c2ReadsF0_det I I' 0 _ (fun e he => h e (List.mem_append_left _ (List.mem_append_left _ he)))).1
  have h2 := (c2ReadsF1_det I I' 0 _ (fun e he => h e (List.mem_append_left _ (List.mem_append_right _ he)))).1
  have h3 := (c2ReadsPi_det I I' 0 _ (fun e he => h e (List.mem_append_right _ he))).1
  rw [c2Core_eq_verdict, c2Core_eq_verdict, h1, h2, h3]

end TurmiteLean.Parity
