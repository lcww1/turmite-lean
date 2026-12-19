import TurmiteLean.Highways.LLRLL.EastAtlas.Southwest
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLLLRRLLLL
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLLLRRRRL
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLLRRLLLL
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLLRRLLLLL
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLLRRLLRR
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLLRRLLRRL
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLRRLLRRL
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLRRLRLLRR
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLRRRR
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLRRRRL
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLRRRRLL
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLRRRRLLL
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLRRRRLLLL
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLLRRRRRRLR
import TurmiteLean.Highways.LLRLL.EastAtlas.Cluster.LLRLLLLRRLLLLLRR

/-! Fifteen distinct first north entry times into a single absolute circuit. -/
namespace TurmiteLean.Highways.LLRLL.EastAtlas.Cluster
open SquareAtlas SquareCircuit GrowingStrips

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

inductive Literal where
  | wLLRLLLLLLLRRLLLL | wLLRLLLLLLLRRRRL | wLLRLLLLLLRRLLLL | wLLRLLLLLLRRLLLLL | wLLRLLLLLLRRLLRR | wLLRLLLLLLRRLLRRL | wLLRLLLLLRRLLRRL | wLLRLLLLLRRLRLLRR | wLLRLLLLLRRRR | wLLRLLLLLRRRRL | wLLRLLLLLRRRRLL | wLLRLLLLLRRRRLLL | wLLRLLLLLRRRRLLLL | wLLRLLLLLRRRRRRLR | wLLRLLLLRRLLLLLRR
  deriving DecidableEq, Repr

def Literal.word : Literal → Word
  | .wLLRLLLLLLLRRLLLL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left],by decide⟩
  | .wLLRLLLLLLLRRRRL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left],by decide⟩
  | .wLLRLLLLLLRRLLLL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left],by decide⟩
  | .wLLRLLLLLLRRLLLLL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left],by decide⟩
  | .wLLRLLLLLLRRLLRR => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right],by decide⟩
  | .wLLRLLLLLLRRLLRRL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left],by decide⟩
  | .wLLRLLLLLRRLLRRL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left],by decide⟩
  | .wLLRLLLLLRRLRLLRR => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right],by decide⟩
  | .wLLRLLLLLRRRR => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.right],by decide⟩
  | .wLLRLLLLLRRRRL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left],by decide⟩
  | .wLLRLLLLLRRRRLL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left],by decide⟩
  | .wLLRLLLLLRRRRLLL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left],by decide⟩
  | .wLLRLLLLLRRRRLLLL => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.left],by decide⟩
  | .wLLRLLLLLRRRRRRLR => ⟨[.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right,.right,.left,.right],by decide⟩
  | .wLLRLLLLRRLLLLLRR => ⟨[.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right],by decide⟩

def Literal.model : Literal → Circuit
  | .wLLRLLLLLLLRRLLLL => LLRLLLLLLLRRLLLL.circuit
  | .wLLRLLLLLLLRRRRL => LLRLLLLLLLRRRRL.circuit
  | .wLLRLLLLLLRRLLLL => LLRLLLLLLRRLLLL.circuit
  | .wLLRLLLLLLRRLLLLL => LLRLLLLLLRRLLLLL.circuit
  | .wLLRLLLLLLRRLLRR => LLRLLLLLLRRLLRR.circuit
  | .wLLRLLLLLLRRLLRRL => LLRLLLLLLRRLLRRL.circuit
  | .wLLRLLLLLRRLLRRL => LLRLLLLLRRLLRRL.circuit
  | .wLLRLLLLLRRLRLLRR => LLRLLLLLRRLRLLRR.circuit
  | .wLLRLLLLLRRRR => LLRLLLLLRRRR.circuit
  | .wLLRLLLLLRRRRL => LLRLLLLLRRRRL.circuit
  | .wLLRLLLLLRRRRLL => LLRLLLLLRRRRLL.circuit
  | .wLLRLLLLLRRRRLLL => LLRLLLLLRRRRLLL.circuit
  | .wLLRLLLLLRRRRLLLL => LLRLLLLLRRRRLLLL.circuit
  | .wLLRLLLLLRRRRRRLR => LLRLLLLLRRRRRRLR.circuit
  | .wLLRLLLLRRLLLLLRR => LLRLLLLRRLLLLLRR.circuit

def Literal.entry : Literal → Nat
  | .wLLRLLLLLLLRRLLLL => 1148
  | .wLLRLLLLLLLRRRRL => 1280
  | .wLLRLLLLLLRRLLLL => 1068
  | .wLLRLLLLLLRRLLLLL => 1108
  | .wLLRLLLLLLRRLLRR => 1092
  | .wLLRLLLLLLRRLLRRL => 1144
  | .wLLRLLLLLRRLLRRL => 1052
  | .wLLRLLLLLRRLRLLRR => 888
  | .wLLRLLLLLRRRR => 972
  | .wLLRLLLLLRRRRL => 964
  | .wLLRLLLLLRRRRLL => 1008
  | .wLLRLLLLLRRRRLLL => 980
  | .wLLRLLLLLRRRRLLLL => 984
  | .wLLRLLLLLRRRRRRLR => 1056
  | .wLLRLLLLRRLLLLLRR => 1228

theorem Literal.valid (q : Literal) : Certified q.model := by
  cases q with
  | wLLRLLLLLLLRRLLLL => exact LLRLLLLLLLRRLLLL.certified
  | wLLRLLLLLLLRRRRL => exact LLRLLLLLLLRRRRL.certified
  | wLLRLLLLLLRRLLLL => exact LLRLLLLLLRRLLLL.certified
  | wLLRLLLLLLRRLLLLL => exact LLRLLLLLLRRLLLLL.certified
  | wLLRLLLLLLRRLLRR => exact LLRLLLLLLRRLLRR.certified
  | wLLRLLLLLLRRLLRRL => exact LLRLLLLLLRRLLRRL.certified
  | wLLRLLLLLRRLLRRL => exact LLRLLLLLRRLLRRL.certified
  | wLLRLLLLLRRLRLLRR => exact LLRLLLLLRRLRLLRR.certified
  | wLLRLLLLLRRRR => exact LLRLLLLLRRRR.certified
  | wLLRLLLLLRRRRL => exact LLRLLLLLRRRRL.certified
  | wLLRLLLLLRRRRLL => exact LLRLLLLLRRRRLL.certified
  | wLLRLLLLLRRRRLLL => exact LLRLLLLLRRRRLLL.certified
  | wLLRLLLLLRRRRLLLL => exact LLRLLLLLRRRRLLLL.certified
  | wLLRLLLLLRRRRRRLR => exact LLRLLLLLRRRRRRLR.certified
  | wLLRLLLLRRLLLLLRR => exact LLRLLLLRRLLLLLRR.certified

theorem Literal.agreement (q : Literal) : Agrees q.model.opening q.word := by
  cases q with
  | wLLRLLLLLLLRRLLLL => exact agrees_original _ 34
  | wLLRLLLLLLLRRRRL => exact agrees_original _ 35
  | wLLRLLLLLLRRLLLL => exact agrees_original _ 32
  | wLLRLLLLLLRRLLLLL => exact agrees_original _ 34
  | wLLRLLLLLLRRLLRR => exact agrees_original _ 32
  | wLLRLLLLLLRRLLRRL => exact agrees_original _ 34
  | wLLRLLLLLRRLLRRL => exact agrees_original _ 31
  | wLLRLLLLLRRLRLLRR => exact agrees_original _ 19
  | wLLRLLLLLRRRR => exact agrees_original _ 23
  | wLLRLLLLLRRRRL => exact agrees_original _ 23
  | wLLRLLLLLRRRRLL => exact agrees_original _ 29
  | wLLRLLLLLRRRRLLL => exact agrees_original _ 26
  | wLLRLLLLLRRRRLLLL => exact agrees_original _ 27
  | wLLRLLLLLRRRRRRLR => exact agrees_original _ 30
  | wLLRLLLLRRLLLLLRR => exact agrees_original _ 46

def roster : List Literal := [.wLLRLLLLLLLRRLLLL,.wLLRLLLLLLLRRRRL,.wLLRLLLLLLRRLLLL,.wLLRLLLLLLRRLLLLL,.wLLRLLLLLLRRLLRR,.wLLRLLLLLLRRLLRRL,.wLLRLLLLLRRLLRRL,.wLLRLLLLLRRLRLLRR,.wLLRLLLLLRRRR,.wLLRLLLLLRRRRL,.wLLRLLLLLRRRRLL,.wLLRLLLLLRRRRLLL,.wLLRLLLLLRRRRLLLL,.wLLRLLLLLRRRRRRLR,.wLLRLLLLRRLLLLLRR]

theorem roster_checked : roster.length=15 ∧ (roster.map (fun m => m.word.turns)).Nodup ∧
    ∀ q, q∈roster := by
  refine ⟨by rfl,by decide +kernel,?_⟩
  intro q; cases q <;> decide +kernel

private theorem entry_eq (q : Literal) : q.model.entry=q.entry := by cases q <;> rfl

theorem first_entry (q : Literal) :
    (⟨(orbit q.word q.entry).cell,(orbit q.word q.entry).heading⟩ : Pose)=⟨(-2,6),.north⟩ ∧
    ∀ t<q.entry, (orbit q.word t).cell.2<6 := by
  have tick : SideCuts.boundary q.model 0 0=q.entry := by cases q <;> rfl
  rw [←tick]
  constructor
  · have hit := SideCuts.at_cut q.valid q.agreement (i:=0) (corner:=⟨⟨(-2,6),.north⟩,(-2,2)⟩)
      (by cases q <;> decide +kernel) 0
    exact hit.trans (by decide +kernel)
  · intro t ht
    exact SideCuts.before_record q.valid q.agreement 0 0 (s:=.north) (h:=6)
      (by cases q <;> decide +kernel) (by cases q <;> decide +kernel) (by cases q <;> decide +kernel) ht

/-- The original coordinates and incoming heading match at every subsequent move. -/
theorem common_square (q r : Literal) (k : Nat) :
    (orbit q.word (q.entry+k)).cell=(orbit r.word (r.entry+k)).cell ∧
    (orbit q.word (q.entry+k)).heading=(orbit r.word (r.entry+k)).heading := by
  have e (m : Literal) : m.model.early=early := by cases m <;> rfl
  have l (m : Literal) : m.model.late=late := by cases m <;> rfl
  simpa only [entry_eq] using shared_path q.valid r.valid ((e q).trans (e r).symm) ((l q).trans (l r).symm) q.agreement r.agreement k

private theorem distinct_entries {p z : Nat → Cell} {u v : Nat}
    (ne : u≠v) (hp : (p u).2=6) (hz : (z v).2=6)
    (earlier : ∀ j<u, (p j).2<6) (earlier' : ∀ j<v, (z j).2<6) : ¬∀ j, p j=z j := by
  intro same
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · have bad := earlier' _ lt
    rw [←same,hp] at bad; omega
  · have bad := earlier _ gt
    rw [same,hz] at bad; omega

theorem different_from_blank {q r : Literal} (diff : q≠r) :
    ¬∀ t, (orbit q.word t).cell=(orbit r.word t).cell := by
  have inj (m n : Literal) : m.entry=n.entry → m=n := by cases m <;> cases n <;> decide +kernel
  have loc (m : Literal) : (orbit m.word m.entry).cell.2=6 :=
    congrArg (fun p : Pose => p.cell.2) (first_entry m).1
  exact distinct_entries (p:=fun t => (orbit q.word t).cell) (z:=fun t => (orbit r.word t).cell)
    (fun e => diff (inj _ _ e)) (loc q) (loc r) (first_entry q).2 (first_entry r).2

theorem expanding (q : Literal) : ClockSquares.Follows (ClockSquares.oldCourse q.model) q.word ∧
    FourFrontiers (fun t => (orbit q.word t).cell) ∧ ¬TranslatedTail (fun t => (orbit q.word t).cell) :=
  ⟨follows_of_agrees q.valid q.agreement,SquareAtlas.four_frontiers q.valid q.agreement,
    SquareAtlas.no_highway q.valid q.agreement⟩

private def eastEven : FirstCut := ⟨4,3,14,371,120,false⟩
private def eastOdd : FirstCut := ⟨3,5,2,61,24,false⟩

theorem first_east (q : Literal) (odd : Bool) (n : Nat) :
    let m := if odd then eastOdd else eastEven
    (orbit q.word (m.time q.model n)).cell = RecordSide.east.cell (m.level odd+2*n) m.gap false ∧
    ∀ t<m.time q.model n, (orbit q.word t).cell.1<m.level odd+2*n := by
  cases odd
  · exact first_hit q.valid q.agreement (m:=eastEven) (s:=.east) (odd:=false)
      (by cases q <;> decide +kernel) n
  · exact first_hit q.valid q.agreement (m:=eastOdd) (s:=.east) (odd:=true)
      (by cases q <;> decide +kernel) n

def signature : EastSignature := ⟨3,5,1486⟩

theorem east_signature (q : Literal) : HasEastSignature (fun t => (orbit q.word t).cell) signature := by
  intro n
  have e := first_east q false (12+n)
  have o := first_east q true (13+n)
  have eLevel : eastEven.level false+2*((12+n:Nat):Int)=32+2*(n:Int) := by change 8+_= _; omega
  have oLevel : eastOdd.level true+2*((13+n:Nat):Int)=33+2*(n:Int) := by change 7+_= _; omega
  change EastFirst (fun t => (orbit q.word t).cell) (eastEven.level false+2*((12+n:Nat):Int)) 3
      (eastEven.time q.model (12+n)) at e
  change EastFirst (fun t => (orbit q.word t).cell) (eastOdd.level true+2*((13+n:Nat):Int)) 5
      (eastOdd.time q.model (13+n)) at o
  rw [eLevel] at e
  rw [oLevel] at o
  have lo (m : FirstCut) (k : Nat) : n≤m.time q.model (k+n) := by
    have := north_ge q.valid.toValid (k+n); unfold FirstCut.time; omega
  have lin : q.model.linear=524 := by cases q <;> rfl
  have quad : q.model.quadratic=96 := by cases q <;> rfl
  refine ⟨_,_,lo eastEven 12,lo eastOdd 13,?_,e,o⟩
  simp only [FirstCut.time,Circuit.northTime,lin,quad,eastEven,eastOdd,signature,Nat.mul_add,Nat.add_mul]
  omega

theorem distinct_from_other_circuits (q : Literal) (m : Member) (a b : Nat) :
    ¬∀ k, (orbit q.word (a+k)).cell=(orbit m.word (b+k)).cell := by
  intro same
  have ne (s : Model) : signature≠s.signature := by cases s <;> decide +kernel
  exact ne _ (signature_of_equal_tails (east_signature q) (EastAtlas.east_signature m) same)

theorem distinct_from_previous (q : Literal) (r : Previous) (a b : Nat) :
    ¬∀ k, (orbit q.word (a+k)).cell=(orbit r.word (b+k)).cell := by
  intro same
  have ne : signature≠r.signature := by cases r <;> decide +kernel
  exact ne (signature_of_equal_tails (east_signature q) (previous_signature r) same)

theorem shared_tiles (q : Literal) :
    (sheetWords q.model).length=8 ∧ ∀ w∈sheetWords q.model, w∈tileRotations := by
  have h : tilesOK q.model=true := by cases q <;> decide +kernel
  simp only [tilesOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,fun _ hw => of_decide_eq_true (List.all_eq_true.mp h.2 _ hw)⟩

theorem suffixes (q : Literal) (extra : List Rotor) :
    let w := extendWord q.model.opening extra
    ClockSquares.Follows (ClockSquares.oldCourse q.model) w ∧ ¬TranslatedTail (fun t => (orbit w t).cell) :=
  ⟨follows_of_agrees q.valid (agrees_suffix _ _),SquareAtlas.no_highway q.valid (agrees_suffix _ _)⟩

end TurmiteLean.Highways.LLRLL.EastAtlas.Cluster
