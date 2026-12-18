import TurmiteLean.Highways.LLRLL
import TurmiteLean.Highways.SquareCaptures.Necessary
import TurmiteLean.Highways.SquareAtlas.Census

/-! Necessary turns for a delayed capture of the LLRLL circuit, and the exact
short-word class that reproduces its complete path from the blank start. -/
namespace TurmiteLean.Highways.LLRLL.Captures
open SquareCircuit SquareAtlas SquareCaptures GrowingStrips PrefixCertificate

def seven : Word := ⟨[.left,.left,.right,.left,.left,.left,.left],by decide⟩

private theorem reference : Agrees circuit.opening rule := agrees_original rule 42
private theorem signature : TailCheck circuit 6=true := by decide +kernel

theorem recurrent_six :
    (∀ t≥2108, physicalDepartures rule t (orbit rule t).cell ≤ 6) ∧
    (∀ t₀, ∃ t≥t₀, physicalDepartures rule t (orbit rule t).cell = 6) := by
  have raw (t : Nat) : physicalDepartures rule t (orbit rule t).cell = (sample circuit.opening t).read := by
    rw [physical_count (global_bound certified) _ reference,(state_law certified reference t).1]; rfl
  simp only [raw]
  exact tail_reads certified signature

/-- Both blank orbits may have arbitrary and unequal transients. -/
theorem required_opening (w : Word) (target start : Nat)
    (same : ∀ k, (orbit w (target+k)).cell = (orbit rule (start+k)).cell) : Agrees seven w := by
  have model (k : Nat) := ((state_law certified reference (start+k)).1).trans
    (state_law certified (self_agrees _) (start+k)).1.symm
  have first : ∀ i : Fin 7, circuit.opening.turns[i.val]?.getD .left =
      seven.turns[i.val]?.getD .left := by decide +kernel
  intro j hj
  exact (required_turns_through certified signature w target start (fun k => (same k).trans (model k)) j hj).trans
    (first ⟨j,hj⟩)

private def tails : Nat → List (List Rotor)
  | 0 => [[]]
  | n+1 => (tails n).map (.left :: ·) ++ (tails n).map (.right :: ·)

private theorem tails_iff (n : Nat) (xs : List Rotor) : xs∈tails n ↔ xs.length=n := by
  induction n generalizing xs with
  | zero => simp [tails]
  | succ n ih =>
    cases xs with
    | nil => simp [tails]
    | cons a xs => cases a <;> simp [tails,ih]

private def shortWords : List (List Rotor) :=
  ((List.range 7).map seven.turns.take).filter (fun xs => !xs.isEmpty && turnsMatch seven xs)

def eligible := shortWords ++ (List.range 10).flatMap (fun n => (tails n).map (seven.turns ++ ·))

/-- The roster contains precisely the literal words of length at most sixteen
whose cyclic turn sequence has the necessary seven-letter opening. -/
theorem eligible_iff (w : Word) : w.turns∈eligible ↔ w.turns.length≤16 ∧ Agrees seven w := by
  have sevenLength : seven.turns.length=7 := rfl
  have agreeLong (h : 7≤w.turns.length) : Agrees seven w ↔ seven.turns=w.turns.take 7 := by
    constructor
    · intro ag
      apply List.ext_getElem
      · simp [sevenLength,Nat.min_eq_left h]
      · intro j hj _
        have j7 : j<7 := sevenLength ▸ hj
        have jw : j<w.turns.length := by omega
        have v := ag j hj
        simpa [Nat.mod_eq_of_lt jw,List.getElem?_eq_getElem jw,List.getElem?_eq_getElem hj] using v.symm
    · intro eqn j hj
      have j7 : j<7 := sevenLength ▸ hj
      have jw : j<w.turns.length := by omega
      rw [Nat.mod_eq_of_lt jw,eqn,List.getElem?_take]; simp [j7]
  have check : turnsMatch seven w.turns=true ↔ Agrees seven w := by
    simp [turnsMatch,Agrees,List.all_eq_true]
  simp only [eligible,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro (short|⟨n,hn,x,hx,eqn⟩)
    · obtain ⟨mem,good⟩ := List.mem_filter.mp short
      obtain ⟨i,hi,eqn⟩ := List.mem_map.mp mem
      have len := congrArg List.length eqn
      simp only [List.length_take,sevenLength] at len
      exact ⟨by omega,check.mp (by simpa [w.nonempty] using good)⟩
    · have len := congrArg List.length eqn
      simp only [List.length_append,sevenLength,(tails_iff _ _).mp hx] at len
      refine ⟨by omega,(agreeLong (by omega)).2 ?_⟩
      rw [←eqn,←sevenLength,List.take_left]
  · rintro ⟨lim,ag⟩
    by_cases h : 7≤w.turns.length
    · right
      let xs := w.turns.drop 7
      have split : seven.turns++xs = w.turns := by rw [(agreeLong h).1 ag,List.take_append_drop]
      exact ⟨w.turns.length-7,by omega,xs,(tails_iff _ _).2 (List.length_drop ..),split⟩
    · left
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨w.turns.length,List.mem_range.mpr (by omega),?_⟩,
        by simp [w.nonempty,check.mpr ag]⟩
      apply List.ext_getElem
      · simp [sevenLength,Nat.min_eq_left (Nat.le_of_lt (by omega : w.turns.length<7))]
      · intro j _ jw
        have hj : j<seven.turns.length := by omega
        have v := ag j hj
        simpa [Nat.mod_eq_of_lt jw,List.getElem?_eq_getElem jw,List.getElem?_eq_getElem hj] using v.symm

theorem eligible_count : eligible.length=1025 := by decide +kernel

private theorem tails_nodup (n : Nat) : (tails n).Nodup := by
  induction n with
  | zero => simp [tails]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (ih.imp ?_),List.pairwise_map.mpr (ih.imp ?_),?_⟩
    · intro a b ne eqn; exact ne (List.cons.inj eqn).2
    · intro a b ne eqn; exact ne (List.cons.inj eqn).2
    · intro a ha b hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      simp

theorem eligible_nodup : eligible.Nodup := by
  let block := fun n => (tails n).map (seven.turns ++ ·)
  have size {n l} (hl : l∈block n) : l.length=7+n := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    simp [seven,(tails_iff _ _).mp hx]; omega
  apply List.nodup_append.mpr
  refine ⟨by decide +kernel,List.pairwise_flatMap.mpr ⟨?_,?_⟩,?_⟩
  · intro n _
    exact List.pairwise_map.mpr ((tails_nodup n).imp (fun ne eqn => ne (List.append_cancel_left eqn)))
  · apply List.pairwise_lt_range.imp
    intro a b lt x hx y hy eqn
    have s := size hx
    have t := size hy
    rw [eqn] at s
    omega
  · intro x hx y hy eqn
    have h : shortWords.all (fun l => decide (l.length<7))=true := by decide +kernel
    obtain ⟨n,_,hn⟩ := List.mem_flatMap.mp hy
    have s := size hn
    have t := of_decide_eq_true (List.all_eq_true.mp h x hx)
    rw [eqn] at t
    omega

def spellings := [rule.turns,rule.turns++rule.turns,rule.turns++rule.turns++rule.turns]

private theorem complete_roster (w : Word) : w.turns∈spellings ↔ w.turns.length≤16 ∧ Agrees circuit.opening w := by
  have list : smallWords circuit.opening=spellings := by decide +kernel
  rw [←list]
  exact smallWords_exact (by decide +kernel)

theorem repetitions_follow_from_blank {w : Word} (hw : w.turns∈spellings) (t : Nat) :
    (orbit w t).cell = (orbit rule t).cell ∧ (orbit w t).heading = (orbit rule t).heading := by
  have a := state_law certified ((complete_roster w).mp hw).2 t
  have b := state_law certified reference t
  exact ⟨a.1.trans b.1.symm,a.2.1.trans b.2.1.symm⟩

private def probes : List Nat := [0,4,8,12,16,28,40,96,100,104,108,224,228,232,256,260,264,268,280,284,288,292,296,476,480,484,488,500,552,572,576,580,584,596,600,620,888,892,896,916,956,960,1168]

private def probe (i : Fin circuit.opening.turns.length) := probes[i.val]?.getD 0

private theorem all_probed : ∀ i : Fin circuit.opening.turns.length,
    probe i < 1169 ∧ (sample circuit.opening (probe i)).read=i.val := by
  have finite : ∀ i : Fin circuit.opening.turns.length, probe i < 1169 ∧
      (SquareCaptures.replay circuit.opening (probe i)).count (SquareCaptures.replay circuit.opening (probe i)).cell=i.val := by decide +kernel
  intro i
  obtain ⟨time,hit⟩ := finite i
  have s := replay_sound circuit.opening (probe i)
  exact ⟨time,by simpa only [s.1,s.2.2.2,Model.read] using hit⟩

theorem complete_blank_matches (w : Word) (len : w.turns.length≤16) :
    (∀ t, (orbit w t).cell=(orbit rule t).cell) ↔ w.turns∈spellings := by
  constructor
  · intro h
    apply (complete_roster w).2
    exact ⟨len,(agrees_iff_trace reference (global_bound certified) 1169 probe all_probed w).2 (fun t _ => h t)⟩
  · intro h t
    exact (repetitions_follow_from_blank h t).1

end TurmiteLean.Highways.LLRLL.Captures
