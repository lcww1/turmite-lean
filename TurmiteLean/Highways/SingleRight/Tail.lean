import TurmiteLean.Highways.SingleRight.Compression

/-!
# From one symbolic computation to infinitely many literal blank orbits

The guards in Compression.Reached are local, on natural coefficients only.
After replay, two entrance tests suffice to compare affine *distances*
everywhere in the protected strip. A linearity claim about the colours
themselves would not be enough across modular wrap.
-/

namespace TurmiteLean.Highways.SingleRight.Compression

def distance (m x : Nat) := if x = m+1 then m+1 else m-x

theorem invert {z m : Nat} (h : z ≤ m+1) : distance m (colour m z) = z := by
  unfold distance colour
  repeat' split <;> try omega

theorem invert' {x m : Nat} (h : x < m+2) : colour m (distance m x) = x := by
  unfold distance colour
  repeat' split <;> try omega

def lengthLine : Line := ⟨688,1⟩

def tailSplit (k : Nat) : Split (688+k) :=
  ⟨2,0,684+k,686+k,686+k,0,by omega,by omega,by omega⟩

def tailFrame : Frame := ⟨(-486,-9),.south⟩
def tailClock : Line := ⟨47448890655,68768320⟩

private def target (p : Cell) (k : Nat) : Nat :=
  distance (688+k) ((seed (tailSplit k)).symbols p)

set_option maxHeartbeats 1200000 in
private theorem target_affine (p : Cell) :
    ∃ v : Line, ∀ k, v.atK k = target p k := by
  have pred (k : Nat) : predColour (688+k) (686+k) = 685+k := by
    unfold predColour; split <;> omega
  have prev (k : Nat) : predColour (688+k) 0 = 688+k+1 := by rfl
  by_cases hp : p ∈ patch
  · simp only [target, seed, hp, ↓reduceIte]
    unfold paint
    split
    all_goals try simp only [tailSplit, pred, prev]
    all_goals first
      | refine ⟨⟨0,0⟩, ?_⟩; intro k; simp only [Line.atK]; unfold distance; split <;> omega
      | refine ⟨⟨1,0⟩, ?_⟩; intro k; simp only [Line.atK]; unfold distance; split <;> omega
      | refine ⟨⟨2,0⟩, ?_⟩; intro k; simp only [Line.atK]; unfold distance; split <;> omega
      | refine ⟨⟨3,0⟩, ?_⟩; intro k; simp only [Line.atK]; unfold distance; split <;> omega
      | refine ⟨⟨686,1⟩, ?_⟩; intro k; simp only [Line.atK]; unfold distance; split <;> omega
      | refine ⟨⟨687,1⟩, ?_⟩; intro k; simp only [Line.atK]; unfold distance; split <;> omega
      | refine ⟨⟨688,1⟩, ?_⟩; intro k; simp only [Line.atK]; unfold distance; split <;> omega
      | refine ⟨⟨689,1⟩, ?_⟩; intro k; simp only [Line.atK]; unfold distance; split <;> omega
  · exact ⟨lengthLine,fun k => by simp [lengthLine,target,distance,Line.atK,seed,hp]⟩

variable {s : Board}

def AtEnd (s : Board) (k : Nat) : Prop :=
  Entry (tailSplit k) tailFrame (s.state (688+k) k)

theorem all_entries (hs : Reached lengthLine s) (h₀ : AtEnd s 0) (h₁ : AtEnd s 1)
    (k : Nat) : AtEnd s k := by
  refine ⟨h₀.cell,h₀.heading,?_⟩
  intro p hp
  obtain ⟨v,hv⟩ := target_affine p
  have at_sample (j : Nat) (h : AtEnd s j) :
      (s.tape (tailFrame.place p)).atK j = v.atK j := by
    have hle := hs.bound j (tailFrame.place p)
    simp only [lengthLine, Line.atK, Nat.one_mul] at hle
    rw [hv,target,← h.tape _ hp]
    exact (invert hle).symm
  have ident := Line.ext01 (at_sample 0 h₀) (at_sample 1 h₁)
  have valid := (legal (tailSplit k)).1 p
  rw [word_length] at valid
  change colour (688+k) ((s.tape (tailFrame.place p)).atK k) = _
  rw [ident,hv,target,invert' valid]

/-- All obligations refer to a single finite run, two sample checks and its clock. -/
def TailCertificate : Prop :=
  ∃ s : Board, Reached lengthLine s ∧ s.clock = tailClock ∧ AtEnd s 0 ∧ AtEnd s 1

theorem tail (certificate : TailCertificate) (k : Nat) :
    Highway (fun i => orbit (word (688+k)) (47448890655 + 68768320*k + i))
      (56*(690+k)-52) (-2,-2) := by
  obtain ⟨s,hs,ht,h₀,h₁⟩ := certificate
  have orbitEq := hs.sound k
  rw [ht] at orbitEq
  simp only [lengthLine,tailClock,Line.atK,Nat.one_mul] at orbitEq
  rw [orbit_tail,orbitEq,show 690+k = 688+k+2 by omega]
  have ne : tailSplit k ≠ (tailSplit k).flip := by
    intro eq
    have : 2 = 686+k := congrArg Split.a eq
    omega
  exact least_period (all_entries hs h₀ h₁ k) ne

end TurmiteLean.Highways.SingleRight.Compression
