import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLLLRRLR
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLLLRL
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLRRLRL
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLLRRRLLLR
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLLLRLLRRLR
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLLRRRLLRL
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLRRRRRLLLR
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLLRRRLLLL
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLLLRRRLLLL
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLRLLLRRLRR
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLRRLLRRRLR
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLLLLRLLRRLL
import TurmiteLean.Highways.LLRLL.EastAtlas.Marks.LLRLLLL
import TurmiteLean.Highways.LLRLL.Geometry

/-! Sixteen literal blank orbits, thirteen expanding circuits and their signed absolute frontier records. -/
namespace TurmiteLean.Highways.LLRLL.EastAtlas
open SquareCircuit SquareAtlas GrowingStrips

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

inductive Model where
  | wLLRLLLLLLRRLR | wLLRLLLLLLRL | wLLRLLLLRRLRL | wLLRLLLLLRRRLLLR | wLLRLLLLLLRLLRRLR | wLLRLLLLLRRRLLRL | wLLRLLLLRRRRRLLLR | wLLRLLLLLRRRLLLL | wLLRLLLLLLRRRLLLL | wLLRLLLLRLLLRRLRR | wLLRLLLLRRLLRRRLR | wLLRLLLLLLRLLRRLL | wLLRLLLL
  deriving DecidableEq, Repr

inductive Member where
  | wLLRLLLLLLRRLR | wLLRLLLLLLRL | wLLRLLLLRRLRL | wLLRLLLLRRLRLLLR | wLLRLLLLRRLRLLLRL | wLLRLLLLLRRRLLLR | wLLRLLLLLLRLLRRLR | wLLRLLLLLRRRLLRL | wLLRLLLLRRRRRLLLR | wLLRLLLLLRRRLLLL | wLLRLLLLLLRRRLLLL | wLLRLLLLRLLLRRLRR | wLLRLLLLRRLLRRRLR | wLLRLLLLLLRLLRRLL | wLLRLLLL | wLLRLLLLLLRLLLL
  deriving DecidableEq, Repr

def Member.word : Member → Word
  | .wLLRLLLLLLRRLR => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right],by decide⟩
  | .wLLRLLLLLLRL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.left],by decide⟩
  | .wLLRLLLLRRLRL => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.left],by decide⟩
  | .wLLRLLLLRRLRLLLR => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right],by decide⟩
  | .wLLRLLLLRRLRLLLRL => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left],by decide⟩
  | .wLLRLLLLLRRRLLLR => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.right],by decide⟩
  | .wLLRLLLLLLRLLRRLR => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.right,.left,.right],by decide⟩
  | .wLLRLLLLLRRRLLRL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.right,.left],by decide⟩
  | .wLLRLLLLRRRRRLLLR => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.right,.right,.right,.right,.left,.left,.left,.right],by decide⟩
  | .wLLRLLLLLRRRLLLL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left],by decide⟩
  | .wLLRLLLLLLRRRLLLL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left],by decide⟩
  | .wLLRLLLLRLLLRRLRR => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.left,.left,.left,.right,.right,.left,.right,.right],by decide⟩
  | .wLLRLLLLRRLLRRRLR => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.left,.right],by decide⟩
  | .wLLRLLLLLLRLLRRLL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.right,.left,.left],by decide⟩
  | .wLLRLLLL => ⟨[.left,.left,.right,.left,.left,.left,.left],by decide⟩
  | .wLLRLLLLLLRLLLL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.left,.left,.left,.left],by decide⟩

def Member.model : Member → Model
  | .wLLRLLLLLLRRLR => .wLLRLLLLLLRRLR
  | .wLLRLLLLLLRL => .wLLRLLLLLLRL
  | .wLLRLLLLRRLRL => .wLLRLLLLRRLRL
  | .wLLRLLLLRRLRLLLR => .wLLRLLLLRRLRL
  | .wLLRLLLLRRLRLLLRL => .wLLRLLLLRRLRL
  | .wLLRLLLLLRRRLLLR => .wLLRLLLLLRRRLLLR
  | .wLLRLLLLLLRLLRRLR => .wLLRLLLLLLRLLRRLR
  | .wLLRLLLLLRRRLLRL => .wLLRLLLLLRRRLLRL
  | .wLLRLLLLRRRRRLLLR => .wLLRLLLLRRRRRLLLR
  | .wLLRLLLLLRRRLLLL => .wLLRLLLLLRRRLLLL
  | .wLLRLLLLLLRRRLLLL => .wLLRLLLLLLRRRLLLL
  | .wLLRLLLLRLLLRRLRR => .wLLRLLLLRLLLRRLRR
  | .wLLRLLLLRRLLRRRLR => .wLLRLLLLRRLLRRRLR
  | .wLLRLLLLLLRLLRRLL => .wLLRLLLLLLRLLRRLL
  | .wLLRLLLL => .wLLRLLLL
  | .wLLRLLLLLLRLLLL => .wLLRLLLL

def Model.circuit : Model → Circuit
  | .wLLRLLLLLLRRLR => LLRLLLLLLRRLR.circuit
  | .wLLRLLLLLLRL => LLRLLLLLLRL.circuit
  | .wLLRLLLLRRLRL => LLRLLLLRRLRL.circuit
  | .wLLRLLLLLRRRLLLR => LLRLLLLLRRRLLLR.circuit
  | .wLLRLLLLLLRLLRRLR => LLRLLLLLLRLLRRLR.circuit
  | .wLLRLLLLLRRRLLRL => LLRLLLLLRRRLLRL.circuit
  | .wLLRLLLLRRRRRLLLR => LLRLLLLRRRRRLLLR.circuit
  | .wLLRLLLLLRRRLLLL => LLRLLLLLRRRLLLL.circuit
  | .wLLRLLLLLLRRRLLLL => LLRLLLLLLRRRLLLL.circuit
  | .wLLRLLLLRLLLRRLRR => LLRLLLLRLLLRRLRR.circuit
  | .wLLRLLLLRRLLRRRLR => LLRLLLLRRLLRRRLR.circuit
  | .wLLRLLLLLLRLLRRLL => LLRLLLLLLRLLRRLL.circuit
  | .wLLRLLLL => LLRLLLL.circuit

def Model.mark : Model → RecordSide → Bool → FirstCut
  | .wLLRLLLLLLRRLR => LLRLLLLLLRRLR.mark
  | .wLLRLLLLLLRL => LLRLLLLLLRL.mark
  | .wLLRLLLLRRLRL => LLRLLLLRRLRL.mark
  | .wLLRLLLLLRRRLLLR => LLRLLLLLRRRLLLR.mark
  | .wLLRLLLLLLRLLRRLR => LLRLLLLLLRLLRRLR.mark
  | .wLLRLLLLLRRRLLRL => LLRLLLLLRRRLLRL.mark
  | .wLLRLLLLRRRRRLLLR => LLRLLLLRRRRRLLLR.mark
  | .wLLRLLLLLRRRLLLL => LLRLLLLLRRRLLLL.mark
  | .wLLRLLLLLLRRRLLLL => LLRLLLLLLRRRLLLL.mark
  | .wLLRLLLLRLLLRRLRR => LLRLLLLRLLLRRLRR.mark
  | .wLLRLLLLRRLLRRRLR => LLRLLLLRRLLRRRLR.mark
  | .wLLRLLLLLLRLLRRLL => LLRLLLLLLRLLRRLL.mark
  | .wLLRLLLL => LLRLLLL.mark

theorem Model.valid (m : Model) : Certified m.circuit := by
  cases m with
  | wLLRLLLLLLRRLR => exact LLRLLLLLLRRLR.certified
  | wLLRLLLLLLRL => exact LLRLLLLLLRL.certified
  | wLLRLLLLRRLRL => exact LLRLLLLRRLRL.certified
  | wLLRLLLLLRRRLLLR => exact LLRLLLLLRRRLLLR.certified
  | wLLRLLLLLLRLLRRLR => exact LLRLLLLLLRLLRRLR.certified
  | wLLRLLLLLRRRLLRL => exact LLRLLLLLRRRLLRL.certified
  | wLLRLLLLRRRRRLLLR => exact LLRLLLLRRRRRLLLR.certified
  | wLLRLLLLLRRRLLLL => exact LLRLLLLLRRRLLLL.certified
  | wLLRLLLLLLRRRLLLL => exact LLRLLLLLLRRRLLLL.certified
  | wLLRLLLLRLLLRRLRR => exact LLRLLLLRLLLRRLRR.certified
  | wLLRLLLLRRLLRRRLR => exact LLRLLLLRRLLRRRLR.certified
  | wLLRLLLLLLRLLRRLL => exact LLRLLLLLLRLLRRLL.certified
  | wLLRLLLL => exact LLRLLLL.certified

theorem Model.records (m : Model) (s : RecordSide) (odd : Bool) : (m.mark s odd).check m.circuit s odd=true := by
  cases m with
  | wLLRLLLLLLRRLR => exact LLRLLLLLLRRLR.records s odd
  | wLLRLLLLLLRL => exact LLRLLLLLLRL.records s odd
  | wLLRLLLLRRLRL => exact LLRLLLLRRLRL.records s odd
  | wLLRLLLLLRRRLLLR => exact LLRLLLLLRRRLLLR.records s odd
  | wLLRLLLLLLRLLRRLR => exact LLRLLLLLLRLLRRLR.records s odd
  | wLLRLLLLLRRRLLRL => exact LLRLLLLLRRRLLRL.records s odd
  | wLLRLLLLRRRRRLLLR => exact LLRLLLLRRRRRLLLR.records s odd
  | wLLRLLLLLRRRLLLL => exact LLRLLLLLRRRLLLL.records s odd
  | wLLRLLLLLLRRRLLLL => exact LLRLLLLLLRRRLLLL.records s odd
  | wLLRLLLLRLLLRRLRR => exact LLRLLLLRLLLRRLRR.records s odd
  | wLLRLLLLRRLLRRRLR => exact LLRLLLLRRLLRRRLR.records s odd
  | wLLRLLLLLLRLLRRLL => exact LLRLLLLLLRLLRRLL.records s odd
  | wLLRLLLL => exact LLRLLLL.records s odd

theorem Model.tiles (m : Model) : tilesOK m.circuit=true := by
  cases m with
  | wLLRLLLLLLRRLR => exact LLRLLLLLLRRLR.tiles
  | wLLRLLLLLLRL => exact LLRLLLLLLRL.tiles
  | wLLRLLLLRRLRL => exact LLRLLLLRRLRL.tiles
  | wLLRLLLLLRRRLLLR => exact LLRLLLLLRRRLLLR.tiles
  | wLLRLLLLLLRLLRRLR => exact LLRLLLLLLRLLRRLR.tiles
  | wLLRLLLLLRRRLLRL => exact LLRLLLLLRRRLLRL.tiles
  | wLLRLLLLRRRRRLLLR => exact LLRLLLLRRRRRLLLR.tiles
  | wLLRLLLLLRRRLLLL => exact LLRLLLLLRRRLLLL.tiles
  | wLLRLLLLLLRRRLLLL => exact LLRLLLLLLRRRLLLL.tiles
  | wLLRLLLLRLLLRRLRR => exact LLRLLLLRLLLRRLRR.tiles
  | wLLRLLLLRRLLRRRLR => exact LLRLLLLRRLLRRRLR.tiles
  | wLLRLLLLLLRLLRRLL => exact LLRLLLLLLRLLRRLL.tiles
  | wLLRLLLL => exact LLRLLLL.tiles

theorem Member.agreement (m : Member) : Agrees m.model.circuit.opening m.word := by
  cases m with
  | wLLRLLLLLLRRLR => exact agrees_original _ 18
  | wLLRLLLLLLRL => exact agrees_original _ 24
  | wLLRLLLLRRLRL => exact agrees_original _ 16
  | wLLRLLLLRRLRLLLR =>
    have ok : ∀ i : Fin 17, Member.wLLRLLLLRRLRLLLR.word.turns[i.val%Member.wLLRLLLLRRLRLLLR.word.turns.length]?.getD .left =
        LLRLLLLRRLRL.opening.turns[i.val]?.getD .left := by decide +kernel
    exact fun j hj => ok ⟨j,hj⟩
  | wLLRLLLLRRLRLLLRL =>
    have ok : ∀ i : Fin 17, Member.wLLRLLLLRRLRLLLRL.word.turns[i.val%Member.wLLRLLLLRRLRLLLRL.word.turns.length]?.getD .left =
        LLRLLLLRRLRL.opening.turns[i.val]?.getD .left := by decide +kernel
    exact fun j hj => ok ⟨j,hj⟩
  | wLLRLLLLLRRRLLLR => exact agrees_original _ 18
  | wLLRLLLLLLRLLRRLR => exact agrees_original _ 27
  | wLLRLLLLLRRRLLRL => exact agrees_original _ 22
  | wLLRLLLLRRRRRLLLR => exact agrees_original _ 26
  | wLLRLLLLLRRRLLLL => exact agrees_original _ 31
  | wLLRLLLLLLRRRLLLL => exact agrees_original _ 31
  | wLLRLLLLRLLLRRLRR => exact agrees_original _ 28
  | wLLRLLLLRRLLRRRLR => exact agrees_original _ 36
  | wLLRLLLLLLRLLRRLL => exact agrees_original _ 43
  | wLLRLLLL => exact agrees_original _ 43
  | wLLRLLLLLLRLLLL =>
    have ok : ∀ i : Fin 44, Member.wLLRLLLLLLRLLLL.word.turns[i.val%Member.wLLRLLLLLLRLLLL.word.turns.length]?.getD .left =
        LLRLLLL.opening.turns[i.val]?.getD .left := by decide +kernel
    exact fun j hj => ok ⟨j,hj⟩

def members : List Member := [.wLLRLLLLLLRRLR,.wLLRLLLLLLRL,.wLLRLLLLRRLRL,.wLLRLLLLRRLRLLLR,.wLLRLLLLRRLRLLLRL,.wLLRLLLLLRRRLLLR,.wLLRLLLLLLRLLRRLR,.wLLRLLLLLRRRLLRL,.wLLRLLLLRRRRRLLLR,.wLLRLLLLLRRRLLLL,.wLLRLLLLLLRRRLLLL,.wLLRLLLLRLLLRRLRR,.wLLRLLLLRRLLRRRLR,.wLLRLLLLLLRLLRRLL,.wLLRLLLL,.wLLRLLLLLLRLLLL]

theorem roster : (members.map Member.word).length=16 ∧ (members.map (fun m => m.word.turns)).Nodup ∧ ∀ m, m∈members := by
  refine ⟨by rfl,by decide +kernel,?_⟩
  intro m; cases m <;> decide +kernel

/-- Every move of every double lap after the model's explicit blank entry. -/
theorem follows_square (m : Member) :
    ClockSquares.Follows (ClockSquares.oldCourse m.model.circuit) m.word :=
  follows_of_agrees m.model.valid m.agreement

theorem expanding_no_highway (m : Member) :
    FourFrontiers (fun t => (orbit m.word t).cell) ∧ ¬TranslatedTail (fun t => (orbit m.word t).cell) :=
  ⟨SquareAtlas.four_frontiers m.model.valid m.agreement,SquareAtlas.no_highway m.model.valid m.agreement⟩

theorem first_records (m : Member) (s : RecordSide) (odd : Bool) (n : Nat) :
    let c := m.model.circuit
    let r := m.model.mark s odd
    (orbit m.word (r.time c n)).cell = s.cell (r.level odd+2*n) r.gap r.flip ∧
      ∀ t<r.time c n, DetourAtlas.extent s.side (orbit m.word t).cell < r.level odd+2*n :=
  first_hit m.model.valid m.agreement (m.model.records s odd) n

theorem side_tiles (m : Model) :
    (sheetWords m.circuit).length=8 ∧ (sheetWords LLRLL.circuit).length=8 ∧
      ∀ w∈sheetWords m.circuit++sheetWords LLRLL.circuit, w∈tileRotations := by
  have a := m.tiles
  have b : tilesOK LLRLL.circuit=true := by decide +kernel
  simp only [tilesOK,Bool.and_eq_true,decide_eq_true_eq] at a b
  refine ⟨a.1,b.1,?_⟩
  intro w hw
  rcases List.mem_append.mp hw with h|h
  · exact of_decide_eq_true (List.all_eq_true.mp a.2 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp b.2 w h)

theorem all_suffixes (m : Model) (suffix : List Rotor) :
    let w := extendWord m.circuit.opening suffix
    ClockSquares.Follows (ClockSquares.oldCourse m.circuit) w ∧
      ¬TranslatedTail (fun t => (orbit w t).cell) :=
  ⟨follows_of_agrees m.valid (agrees_suffix _ _),SquareAtlas.no_highway m.valid (agrees_suffix _ _)⟩

def Model.feature (m : Model) (s : RecordSide) (odd : Bool) :=
  ((m.mark s odd).flip,(m.mark s odd).gap)

def Model.gaps (m : Model) := (m.feature .east false,m.feature .east true,
  m.feature .south false,m.feature .south true,m.feature .west false)

private theorem unique_gaps (m r : Model) : m.gaps=r.gaps → m=r := by
  cases m <;> cases r <;> decide +kernel

/-- Distinct certified models have different absolute tails, even after
independently discarding an arbitrary finite transient from each orbit. -/
theorem different_circuits (m r : Member) (diff : m.model≠r.model) (a b : Nat) :
    ¬∀ k, (orbit m.word (a+k)).cell=(orbit r.word (b+k)).cell := by
  intro same
  have gaps (s : RecordSide) (odd : Bool) : m.model.feature s odd=r.model.feature s odd := by
    apply Classical.byContradiction
    intro ne
    exact distinct_gaps m.model.valid r.model.valid m.agreement r.agreement
      (m.model.records s odd) (r.model.records s odd) ne a b same
  exact diff (unique_gaps _ _ (by simp only [Model.gaps,gaps]))

end TurmiteLean.Highways.LLRLL.EastAtlas
