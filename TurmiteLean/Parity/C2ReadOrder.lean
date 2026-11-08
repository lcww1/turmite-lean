import TurmiteLean.Parity.C2Compare

/-!
# The C2 population, part 1: the read order of the guarded π reads (the read-order correction)

Item 1 of the m6-c2-population commission, completed before the population layer is built.

The reviewed `c2ReadsPi_pi_guarded` (`C2Core.lean`, kept unchanged) proves CO-MEMBERSHIP only: from
`C2Read.pi n x v ∈ c2ReadsPi I k L` it concludes `C2Read.piDom n x true ∈ c2ReadsPi I k L`, a positive domain decision
at the same position and cell somewhere in the same list. Membership says nothing about the relative order of the two
events. The ORDER is proved here as an equation of the whole account:

* `c2ReadsPi_pi_adjacent`: every guarded value event `C2Read.pi n x v` of the Π account is IMMEDIATELY preceded by its
  own positive domain decision: `c2ReadsPi I k L = pre ++ [C2Read.piDom n x true, C2Read.pi n x v] ++ post` for some
  lists `pre` and `post`. It holds for the existing construction with no distinctness assumption on `L` (no `Nodup`
  and no decidable-equality hypothesis): the proof follows the list, one position at a time.
* `c2Core_pi_adjacent`: the same equation for the core's whole account (the F0 and F1 segments contain no value
  event: `c2ReadsF0_no_pi`, `c2ReadsF1_no_pi`, so `pre` absorbs both segments).
* `c2Compare_pi_adjacent`: the same equation for the account of the public wrapper; its four incomplete outcomes carry
  the empty account and its accepted and rejected outcomes carry the core account on the record's own reads
  (`c2Compare_reads_cases`).

The domain and recorded-answer theorems are preserved and lifted alongside: `c2Core_pi_in_dom` and
`c2Compare_pi_in_dom` (π values are read only inside R's own Π-domain, and record the stored value there), and
`c2Compare_reads_mem` (every read of the wrapper's account lies in the generated finite domain of the complete
geometry it compared). No reviewed definition is unfolded, simplified or changed here.

Scope. The adopted M2 construction and the M1 reading (individual pointwise stored-field or domain reads, all inside
the reviewed boundary `c2ReadsOf`, reused unchanged) are continued within their recorded scope. U1 remains
unresolved: this is a mathematical operational model, not a claim of executable stored-record access. Everything is
symbolic: no concrete trajectory or candidate is evaluated, and no synthetic witness, Golly run, extraction,
empirical validation, push, amendment of earlier commits or Addendum 4 work is involved. The correctness theorems are
conditional on input authenticity: neither readiness nor acceptance is an authenticity test. The coverage theorem is
representative coverage, not an enumeration of every compatible return index, and nonemptiness is claimed only for
an authentic ODD input. Not done here: no candidate labels, no Λ, no procedure P, no achievement (c), no
determination or non-determination assertion on R, no parity recovery, no residual elimination and no empirical
execution.
-/

namespace TurmiteLean.Parity

/-! ## The order of the guarded π reads in the Π account -/

/-- **The guard immediately precedes its value** (list ORDER, not membership): every guarded value event of the Π
account sits directly after its own positive domain decision, at the same position and cell. No distinctness of the
list is assumed. -/
theorem c2ReadsPi_pi_adjacent (I : C2Reads) (k : Nat) (L : List Cell) (n : Nat) (x : Cell) (v : Parity)
    (h : C2Read.pi n x v ∈ c2ReadsPi I k L) :
    ∃ pre post : List C2Read, c2ReadsPi I k L = pre ++ [C2Read.piDom n x true, C2Read.pi n x v] ++ post := by
  induction L generalizing k with
  | nil => exact absurd h List.not_mem_nil
  | cons y ys ih =>
    change C2Read.pi n x v ∈ c2PiReadsAt I k y ++ c2ReadsPi I (k + 1) ys at h
    show ∃ pre post : List C2Read,
      c2PiReadsAt I k y ++ c2ReadsPi I (k + 1) ys = pre ++ [C2Read.piDom n x true, C2Read.pi n x v] ++ post
    rcases List.mem_append.mp h with hh | ht
    · cases hy : I.pi y with
      | none =>
        rw [c2PiReadsAt_of_none I k y hy] at hh
        exact nomatch List.mem_singleton.mp hh
      | some w =>
        rw [c2PiReadsAt_of_some I k y w hy] at hh
        rw [c2PiReadsAt_of_some I k y w hy]
        rcases List.mem_cons.mp hh with e | hh'
        · exact nomatch e
        · have e := List.mem_singleton.mp hh'
          injection e with hn hx hv
          rw [hn, hx, hv]
          exact ⟨[], c2ReadsPi I (k + 1) ys, rfl⟩
    · obtain ⟨pre', post', hpp⟩ := ih (k + 1) ht
      refine ⟨c2PiReadsAt I k y ++ pre', post', ?_⟩
      rw [hpp, List.append_assoc pre', List.append_assoc (c2PiReadsAt I k y ++ pre'),
        List.append_assoc (c2PiReadsAt I k y)]

/-- The F0 segment of an account contains no guarded value event. -/
theorem c2ReadsF0_no_pi (I : C2Reads) (k : Nat) (L : List Cell) (n : Nat) (x : Cell) (v : Parity) :
    C2Read.pi n x v ∉ c2ReadsF0 I k L := by
  intro h
  obtain ⟨_, _, e⟩ := (mem_c2ReadsF0 I k L _).mp h
  exact nomatch e

/-- The F1 segment of an account contains no guarded value event. -/
theorem c2ReadsF1_no_pi (I : C2Reads) (k : Nat) (L : List Cell) (n : Nat) (x : Cell) (v : Parity) :
    C2Read.pi n x v ∉ c2ReadsF1 I k L := by
  intro h
  obtain ⟨_, _, e⟩ := (mem_c2ReadsF1 I k L _).mp h
  exact nomatch e

/-! ## The order lifted to the core account -/

/-- **The order in the core's whole account**: every guarded value event of the core account sits directly after its
own positive domain decision (`pre` contains the F0 and F1 segments). -/
theorem c2Core_pi_adjacent (I : C2Reads) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) (n : Nat) (x : Cell) (v : Parity)
    (h : C2Read.pi n x v ∈ (c2Core I rotors F r₁ F₁ r₂ pi).reads) :
    ∃ pre post : List C2Read,
      (c2Core I rotors F r₁ F₁ r₂ pi).reads = pre ++ [C2Read.piDom n x true, C2Read.pi n x v] ++ post := by
  rw [c2Core_reads] at h ⊢
  rcases List.mem_append.mp h with h01 | hpi
  · rcases List.mem_append.mp h01 with h0 | h1
    · exact absurd h0 (c2ReadsF0_no_pi I 0 _ n x v)
    · exact absurd h1 (c2ReadsF1_no_pi I 0 _ n x v)
  · obtain ⟨pre', post', hpp⟩ := c2ReadsPi_pi_adjacent I 0 pi n x v hpi
    refine ⟨c2ReadsF0 I 0 (traceCountOne r₁) ++ c2ReadsF1 I 0 (traceCountOne r₂) ++ pre', post', ?_⟩
    rw [hpp, List.append_assoc pre',
      List.append_assoc (c2ReadsF0 I 0 (traceCountOne r₁) ++ c2ReadsF1 I 0 (traceCountOne r₂) ++ pre'),
      List.append_assoc (c2ReadsF0 I 0 (traceCountOne r₁) ++ c2ReadsF1 I 0 (traceCountOne r₂))]

/-- **π values only inside R's own domain, in the core's whole account**: on the record's own reads, every guarded
value event of the core account is at a cell of R's Π-domain and records the stored value there. -/
theorem c2Core_pi_in_dom (R : StoredArcState) (rotors : List (Cell × Rotor)) (F : SymbolTable) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (pi : List Cell) (n : Nat) (x : Cell) (v : Parity)
    (h : C2Read.pi n x v ∈ (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).reads) :
    R.erase.PiDom x ∧ ∃ hx : R.erase.PiDom x, R.π ⟨x, hx⟩ = v := by
  rw [c2Core_reads] at h
  rcases List.mem_append.mp h with h01 | hpi
  · rcases List.mem_append.mp h01 with h0 | h1
    · exact absurd h0 (c2ReadsF0_no_pi _ 0 _ n x v)
    · exact absurd h1 (c2ReadsF1_no_pi _ 0 _ n x v)
  · exact c2ReadsPi_pi_in_dom R 0 pi n x v hpi

/-! ## The order lifted to the accepted and rejected accounts of the wrapper -/

/-- **The wrapper's account**: empty on the four incomplete outcomes; otherwise (accepted or rejected) a completed
observation, complete geometry, and exactly the core account on the record's own reads `c2ReadsOf R` of that
geometry with the captured rotor values (the reviewed outcome specs). -/
theorem c2Compare_reads_cases (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) :
    (c2Compare R obs F fuel).reads = [] ∨
      ∃ (s : ExploreState) (rotors : List (Cell × Rotor)) (qs : List Query) (r₁ : ReplayResult) (F₁ : SymbolTable)
        (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell),
        obs = .completed s rotors qs ∧ tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi ∧
          (c2Compare R obs F fuel).reads = (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).reads := by
  cases hout : c2Compare R obs F fuel with
  | observationIncomplete _ _ => exact Or.inl rfl
  | firstIncomplete _ _ _ => exact Or.inl rfl
  | secondIncomplete _ _ _ _ _ => exact Or.inl rfl
  | fossilsIncomplete _ _ _ _ _ _ _ => exact Or.inl rfl
  | accepted obs' F' r₁ F₁ r₂ sites rs pi ev =>
    obtain ⟨_, _, ⟨s, rotors, qs, hobs, hev⟩, hp, _⟩ := c2Compare_accepted_spec R obs F fuel hout
    exact Or.inr ⟨s, rotors, qs, r₁, F₁, r₂, sites, rs, pi, hobs, hp, congrArg C2Evidence.reads hev⟩
  | rejected obs' F' r₁ F₁ r₂ sites rs pi ev =>
    obtain ⟨_, _, ⟨s, rotors, qs, hobs, hev⟩, hp, _⟩ := c2Compare_rejected_spec R obs F fuel hout
    exact Or.inr ⟨s, rotors, qs, r₁, F₁, r₂, sites, rs, pi, hobs, hp, congrArg C2Evidence.reads hev⟩

/-- **The order in the wrapper's account** (accepted and rejected outcomes; the incomplete ones read nothing): every
guarded value event sits directly after its own positive domain decision. -/
theorem c2Compare_pi_adjacent (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) (n : Nat)
    (x : Cell) (v : Parity) (h : C2Read.pi n x v ∈ (c2Compare R obs F fuel).reads) :
    ∃ pre post : List C2Read,
      (c2Compare R obs F fuel).reads = pre ++ [C2Read.piDom n x true, C2Read.pi n x v] ++ post := by
  rcases c2Compare_reads_cases R obs F fuel with h0 | ⟨_, rotors, _, r₁, F₁, r₂, _, _, pi, _, _, hr⟩
  · rw [h0] at h
    exact absurd h List.not_mem_nil
  · rw [hr] at h ⊢
    exact c2Core_pi_adjacent (c2ReadsOf R) rotors F r₁ F₁ r₂ pi n x v h

/-- **π values only inside R's own domain, in the wrapper's account**, with the stored value. -/
theorem c2Compare_pi_in_dom (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) (n : Nat)
    (x : Cell) (v : Parity) (h : C2Read.pi n x v ∈ (c2Compare R obs F fuel).reads) :
    R.erase.PiDom x ∧ ∃ hx : R.erase.PiDom x, R.π ⟨x, hx⟩ = v := by
  rcases c2Compare_reads_cases R obs F fuel with h0 | ⟨_, rotors, _, r₁, F₁, r₂, _, _, pi, _, _, hr⟩
  · rw [h0] at h
    exact absurd h List.not_mem_nil
  · rw [hr] at h
    exact c2Core_pi_in_dom R rotors F r₁ F₁ r₂ pi n x v h

/-- **Generated-domain membership at the wrapper**: every read of the wrapper's account belongs to the generated
finite domain of the complete geometry it compared — F0 reads at cells of the first count-one list, F1 reads at
cells of the second, domain decisions and guarded value reads at cells of the generated Π list. -/
theorem c2Compare_reads_mem (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) (e : C2Read)
    (he : e ∈ (c2Compare R obs F fuel).reads) :
    ∃ (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side))
      (rs : List TableSiteReceipt) (pi : List Cell), tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi ∧
      ((∃ n x b, e = .f0 n x b ∧ x ∈ traceCountOne r₁) ∨ (∃ n x b, e = .f1 n x b ∧ x ∈ traceCountOne r₂) ∨
        (∃ n x b, e = .piDom n x b ∧ x ∈ pi) ∨ (∃ n x v, e = .pi n x v ∧ x ∈ pi)) := by
  rcases c2Compare_reads_cases R obs F fuel with h0 | ⟨_, rotors, _, r₁, F₁, r₂, sites, rs, pi, _, hp, hr⟩
  · rw [h0] at he
    exact absurd he List.not_mem_nil
  · rw [hr] at he
    exact ⟨r₁, F₁, r₂, sites, rs, pi, hp, c2Core_reads_mem (c2ReadsOf R) rotors F r₁ F₁ r₂ pi e he⟩

end TurmiteLean.Parity
