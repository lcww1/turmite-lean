import TurmiteLean.Highways.LLRLL.Captures
import TurmiteLean.Highways.LLRLL.Variant.LLRLLLLRRLLRL
import TurmiteLean.Highways.LLRLL.Variant.LLRLLLLRRLRRLLRR
import TurmiteLean.Highways.LLRLL.Variant.LLRLLLLRRLRRLRLR
import TurmiteLean.Highways.LLRLL.Variant.LLRLLLLRRRRLLRLR

/-! Five atlas words enter one common circuit with a different eastern corner. -/
namespace TurmiteLean.Highways.LLRLL.Variant
open SquareAtlas SquareCircuit GrowingStrips DetourAtlas

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

inductive Member where
  | base | alternate | plusEight | plusForty | plus148
  deriving DecidableEq, Repr

def Member.word : Member → Word
  | .base => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left],by decide⟩
  | .alternate => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.right],by decide⟩
  | .plusEight => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.right],by decide⟩
  | .plusForty => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right],by decide⟩
  | .plus148 => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.right,.left,.right],by decide⟩

def Member.model : Member → Circuit
  | .base => LLRLLLLRRLLRL.circuit
  | .alternate => LLRLLLLRRLLRL.circuit
  | .plusEight => LLRLLLLRRLRRLLRR.circuit
  | .plusForty => LLRLLLLRRLRRLRLR.circuit
  | .plus148 => LLRLLLLRRRRLLRLR.circuit

private theorem dynamics (m : Member) : Certified m.model := by
  cases m with
  | base => exact LLRLLLLRRLLRL.certified
  | alternate => exact LLRLLLLRRLLRL.certified
  | plusEight => exact LLRLLLLRRLRRLLRR.certified
  | plusForty => exact LLRLLLLRRLRRLRLR.certified
  | plus148 => exact LLRLLLLRRRRLLRLR.certified

private theorem agreement (m : Member) : Agrees m.model.opening m.word := by
  cases m with
  | base => exact agrees_original _ 17
  | alternate =>
    have test : ∀ i : Fin 18, Member.alternate.word.turns[i.val%Member.alternate.word.turns.length]?.getD .left =
        Member.alternate.model.opening.turns[i.val]?.getD .left := by decide +kernel
    exact fun j hj => test ⟨j,hj⟩
  | plusEight => exact agrees_original _ 20
  | plusForty => exact agrees_original _ 21
  | plus148 => exact agrees_original _ 29


/-- Equal absolute head positions and headings at every subsequent move. -/
theorem shared_square (m : Member) (k : Nat) :
    (orbit m.word (m.model.entry+k)).cell = (orbit Member.base.word (888+k)).cell ∧
    (orbit m.word (m.model.entry+k)).heading = (orbit Member.base.word (888+k)).heading :=
  shared_path (dynamics m) (dynamics .base) (by cases m <;> rfl) (by cases m <;> rfl)
    (agreement m) (agreement .base) k

theorem expanding_no_highway (m : Member) :
    FourFrontiers (fun t => (orbit m.word t).cell) ∧ ¬TranslatedTail (fun t => (orbit m.word t).cell) :=
  ⟨SquareAtlas.four_frontiers (dynamics m) (agreement m),SquareAtlas.no_highway (dynamics m) (agreement m)⟩

/-- The common entry is the first north record at height six on each blank orbit. -/
theorem first_entry (m : Member) :
    (⟨(orbit m.word m.model.entry).cell,(orbit m.word m.model.entry).heading⟩ : Pose) = ⟨(-2,6),.north⟩ ∧
    ∀ t<m.model.entry, (orbit m.word t).cell.2 < 6 := by
  have e : SideCuts.boundary m.model 0 0=m.model.entry := by cases m <;> rfl
  constructor
  · rw [←e]
    exact SideCuts.at_cut (dynamics m) (agreement m) (i:=0) (corner:=⟨⟨(-2,6),.north⟩,(-2,2)⟩)
      (by cases m <;> decide +kernel) 0
  · intro t lt
    rw [←e] at lt
    have cut := SideCuts.before_record (dynamics m) (agreement m) 0 0 (s:=.north) (h:=6)
      (by cases m <;> decide +kernel) (by cases m <;> decide +kernel) (by cases m <;> decide +kernel) lt
    exact cut

/-- Distinct entry times witness genuinely different histories from blank. -/
theorem unequal_transients (a b : Member) (ne : a.model.entry≠b.model.entry) :
    ¬∀ t, (orbit a.word t).cell=(orbit b.word t).cell := by
  intro same
  have atEntry (m : Member) : (orbit m.word m.model.entry).cell.2=6 :=
    congrArg (fun p : Pose => p.cell.2) (first_entry m).1
  rcases Nat.lt_or_gt_of_ne ne with ab|ba
  · have before := (first_entry b).2 _ ab
    rw [←same,atEntry] at before
    omega
  · have before := (first_entry a).2 _ ba
    rw [same,atEntry] at before
    omega

theorem first_two_same_from_blank (t : Nat) :
    (orbit Member.alternate.word t).cell = (orbit Member.base.word t).cell ∧
    (orbit Member.alternate.word t).heading = (orbit Member.base.word t).heading := by
  have a := state_law (dynamics .alternate) (agreement .alternate) t
  have b := state_law (dynamics .base) (agreement .base) t
  exact ⟨a.1.trans b.1.symm,a.2.1.trans b.2.1.symm⟩

def eastTime (m : Member) (n : Nat) := m.model.entry + 548*n + 96*n*n + 383 + 120*n

theorem odd_east_record (m : Member) (n : Nat) :
    (orbit m.word (eastTime m n)).cell = (10+2*(n:Int),3+2*(n:Int)) ∧
    ∀ t<eastTime m n, (orbit m.word t).cell.1 < 10+2*(n:Int) := by
  have clock : SideCuts.boundary m.model 14 n=eastTime m n := by cases m <;> rfl
  rw [←clock]
  constructor
  · have pos := SideCuts.at_cut (dynamics m) (agreement m) (i:=14) (corner:=⟨⟨(10,3),.east⟩,(2,2)⟩)
      (by cases m <;> decide +kernel) n
    exact congrArg Pose.cell pos
  · intro t lt
    exact SideCuts.before_record (dynamics m) (agreement m) 14 n (s:=.east) (h:=10)
      (by cases m <;> decide +kernel) (by cases m <;> decide +kernel) (by cases m <;> decide +kernel) lt

private theorem same_first_cell {p q : Nat → Cell} {a b t u : Nat} {h : Int}
    (same : ∀ k, p (a+k)=q (b+k)) (lo : a≤t) (lo' : b≤u)
    (hit : (p t).1=h) (hit' : (q u).1=h)
    (early : ∀ j<t, (p j).1<h) (early' : ∀ j<u, (q j).1<h) : p t=q u := by
  have left := same (t-a)
  have right := same (u-b)
  rw [show a+(t-a)=t by omega] at left
  rw [show b+(u-b)=u by omega] at right
  rcases Nat.lt_trichotomy (t-a) (u-b) with lt|eqn|gt
  · have bad := early' (b+(t-a)) (by omega)
    rw [←left,hit] at bad; omega
  · rwa [show b+(t-a)=u by omega] at left
  · have bad := early (a+(u-b)) (by omega)
    rw [right,hit'] at bad; omega

/-- The first east hits at arbitrarily large even levels differ by two in y.
No choice of two finite transients can align the complete absolute head paths. -/
theorem never_joins_reference (m : Member) (a b : Nat) :
    ¬∀ k, (orbit m.word (a+k)).cell=(orbit LLRLL.rule (b+k)).cell := by
  intro same
  let n := a+b
  let u := (LLRLL.mark true .east).time n
  have alt := odd_east_record m (n+1)
  have refPose : (orbit LLRLL.rule u).cell=(12+2*(n:Int),7+2*(n:Int)) :=
    congrArg Pose.cell (LLRLL.landmarks true .east n)
  have refEarly : ∀ t<u, (orbit LLRLL.rule t).cell.1<12+2*(n:Int) :=
    (LLRLL.first_records true .east n).2
  have lt : a≤eastTime m (n+1) := by simp only [eastTime,Nat.mul_succ,Nat.add_mul]; dsimp [n]; omega
  have lt' : b≤u := by change b≤2108+740*n+96*n*n+499+120*n; dsimp [n]; omega
  have coord : 10+2*((n+1:Nat):Int)=12+2*(n:Int) := by omega
  have altHit := congrArg Prod.fst alt.1
  have refHit := congrArg Prod.fst refPose
  have eqn := same_first_cell (p:=fun t => (orbit m.word t).cell) (q:=fun t => (orbit LLRLL.rule t).cell)
    same lt lt' (altHit.trans coord) refHit (fun t ht => coord ▸ alt.2 t ht) refEarly
  rw [alt.1,refPose] at eqn
  have bad := congrArg Prod.snd eqn
  simp only at bad
  omega

private def sheetWords (c : Circuit) := ((c.early++c.late).filter (fun s =>
  match s.group.mode with | .sheet .. => true | _ => false)).map (fun s =>
    s.group.atoms.map (fun a => c.opening.turns[a.old]?.getD .left))

def tile : List Rotor := [.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left,.left,.left,.left,.left,.right]

private def rotations := (List.range tile.length).map (fun j => tile.drop j++tile.take j)

theorem common_side_tiles (m : Member) :
    (sheetWords m.model).length=8 ∧ (sheetWords LLRLL.circuit).length=8 ∧
    ∀ w∈sheetWords m.model++sheetWords LLRLL.circuit, w∈rotations := by
  have check : (sheetWords m.model++sheetWords LLRLL.circuit).all (fun w => decide (w∈rotations))=true := by
    cases m <;> decide +kernel
  exact ⟨by cases m <;> rfl,by rfl,fun w hw => of_decide_eq_true (List.all_eq_true.mp check w hw)⟩

end TurmiteLean.Highways.LLRLL.Variant
