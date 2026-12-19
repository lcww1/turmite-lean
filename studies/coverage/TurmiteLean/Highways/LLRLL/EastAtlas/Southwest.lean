import TurmiteLean.Highways.LLRLL.EastAtlas.Separation

/-! The fourth geometric corner for LLRLLLLLLRL is reached on the south edge.
Its west frontier record occurs on the subsequent climb toward the north edge. -/
namespace TurmiteLean.Highways.LLRLL.EastAtlas
open SquareAtlas SquareCircuit GrowingStrips

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def southwestTime (odd : Bool) (n : Nat) :=
  LLRLLLLLLRL.circuit.northTime n + (if odd then 492 else 146) + (if odd then 168 else 72)*n

theorem southwest_before_west (odd : Bool) (n : Nat) :
    let w := Member.wLLRLLLLLLRL.word
    let h : Int := 5+odd.toNat+2*n
    let r := LLRLLLLLLRL.mark .west odd
    let t := r.time LLRLLLLLLRL.circuit n
    (⟨(orbit w (southwestTime odd n)).cell,(orbit w (southwestTime odd n)).heading⟩ : Pose) =
      ⟨(1-h,-1-h),.south⟩ ∧
    t=southwestTime odd n + (if odd then 143 else 147)+24*n ∧
    (orbit w t).cell=(-1-h,h) ∧ ∀ j<t, -1-h < (orbit w j).cell.1 := by
  let m := Member.wLLRLLLLLLRL
  let c := LLRLLLLLLRL.circuit
  let corner : Anchor := ⟨⟨(if odd then -5 else -4,if odd then -7 else -6),.south⟩,(-2,-2)⟩
  let idx := if odd then 20 else 8
  have atCorner := SideCuts.at_cut LLRLLLLLLRL.certified m.agreement (i:=idx) (corner:=corner)
    (by cases odd <;> decide +kernel) n
  have whenCorner : SideCuts.boundary c idx n=southwestTime odd n := by cases odd <;> rfl
  change (⟨(orbit m.word (SideCuts.boundary c idx n)).cell,_⟩ : Pose)=_ at atCorner
  rw [whenCorner] at atCorner
  have hits := first_records m .west odd n
  dsimp only
  constructor
  · refine atCorner.trans ?_
    cases odd <;> simp [corner,Anchor.atStage,moved] <;> omega
  constructor
  · cases odd <;> change _=_ <;>
      first
      | change c.northTime n+293+96*n=c.northTime n+146+72*n+147+24*n; omega
      | change c.northTime n+635+192*n=c.northTime n+492+168*n+143+24*n; omega
  · rcases hits with ⟨pos,earlier⟩
    constructor
    · refine pos.trans ?_
      cases odd <;> simp [m,Member.model,Model.mark,LLRLLLLLLRL.mark,FirstCut.level,
        RecordSide.cell,transverse] <;> omega
    · intro j hj
      have lt := earlier j hj
      cases odd <;> change -(orbit m.word j).cell.1 < _ at lt <;>
        simp [m,Member.model,Model.mark,LLRLLLLLLRL.mark,FirstCut.level] at lt ⊢ <;> omega

/-- Separation from each previously recognized literal, allowing arbitrary delays. -/
theorem excludes_prior_spellings (m : Member) (w : Word)
    (hw : w.turns∈Captures.spellings ∨ ∃ r : Variant.Member, w=r.word) (a b : Nat) :
    ¬∀ k, (orbit m.word (a+k)).cell=(orbit w (b+k)).cell := by
  intro same
  rcases hw with rep | ⟨r,rfl⟩
  · exact never_joins_previous m .reference a b (fun k =>
      (same k).trans (Captures.repetitions_follow_from_blank rep _).1)
  · let d := r.model.entry
    apply never_joins_previous m .variant (a+d) (888+b)
    intro k
    have aligned := Variant.shared_square r (b+k)
    have old := same (d+k)
    simpa [d,Previous.word,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      old.trans (by simpa [d,Previous.word,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using aligned.1)

end TurmiteLean.Highways.LLRLL.EastAtlas
