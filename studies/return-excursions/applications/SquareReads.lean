import A
import B
import C
import Results

namespace TurmiteLean.Highways.Excursions
open Memory

private def vec : Side → Cell
  | .north => (0,1)
  | .east => (1,0)
  | .south => (0,-1)
  | .west => (-1,0)

private def encode (s : State) : StripMotion.State Nat :=
  ⟨⟨s.cell,vec s.heading⟩,s.symbols⟩

private def agrees (w : Word) (u : StripMotion.Word) : Prop :=
  w.turns.length=u.length ∧ ∀ i : Fin w.turns.length,
    letter w i.val = if u.bit i.val then Rotor.right else Rotor.left

private theorem tick {w : Word} {u : StripMotion.Word} (eq : agrees w u)
    (s : State) (hv : Valid w s) :
    StripMotion.step u.physical (encode s)=encode (step w s) := by
  obtain ⟨z,h,f⟩ := s
  have rule := eq.2 ⟨f z,hv z⟩
  change letter w (f z) = if u.bit (f z) then Rotor.right else Rotor.left at rule
  unfold letter at rule
  have size := eq.1
  cases h <;> cases e : u.bit (f z) <;>
    simp [encode,step,State.read,StripMotion.step,StripMotion.Word.physical,rule,e,size,
      StripMotion.turn,StripMotion.add,vec,Parity.turn,
      Parity.turnLeft,Parity.turnRight,neighbour,Int.sub_eq_add_neg] <;> rfl

private theorem same_run {w : Word} {u : StripMotion.Word} (eq : agrees w u) (t : Nat) :
    StripMotion.run u.physical StripMotion.blank t=encode (walk w blank t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [StripMotion.run_add,ih]
    exact tick eq _ (valid_walk (valid_blank w) t)

private theorem application {w : Word} {u : StripMotion.Word} (eq : agrees w u)
    (mh : Mixed w) (bad : ¬StripMotion.Highway u) :
    DeepRead w blank ∧ ¬BoundedMemory w blank ∧ Branches w blank := by
  have nh : ¬Highway w blank := by
    rintro ⟨a,p,v,hp,hv,tr⟩
    apply bad
    refine ⟨a,p,hp,v,hv,fun t ht => ?_⟩
    unfold StripMotion.location
    rw [same_run eq,same_run eq]
    exact tr t ht
  exact ⟨deep_read mh (valid_blank w) paint_blank nh,
    fun h => nh (Highway.of_memory mh (valid_blank w) h),
    branches mh (valid_blank w) nh⟩

def rule_LLLLLRLL : Word := ⟨[.left,.left,.left,.left,.left,.right,.left,.left],by decide⟩
theorem LLLLLRLL_reads :
    DeepRead rule_LLLLLRLL blank ∧ ¬BoundedMemory rule_LLLLLRLL blank ∧
    Branches rule_LLLLLRLL blank :=
  application (u:=StripMotion.LLLLLRLL.word) (by unfold agrees; decide +kernel)
    (by unfold Mixed; decide) StripMotion.LLLLLRLL.no_highway
#print axioms LLLLLRLL_reads

def rule_LLLLRLLL : Word := ⟨[.left,.left,.left,.left,.right,.left,.left,.left],by decide⟩
theorem LLLLRLLL_reads :
    DeepRead rule_LLLLRLLL blank ∧ ¬BoundedMemory rule_LLLLRLLL blank ∧
    Branches rule_LLLLRLLL blank :=
  application (u:=StripMotion.LLLLRLLL.word) (by unfold agrees; decide +kernel)
    (by unfold Mixed; decide) StripMotion.LLLLRLLL.no_highway
#print axioms LLLLRLLL_reads

def rule_LRRRLLLR : Word := ⟨[.left,.right,.right,.right,.left,.left,.left,.right],by decide⟩
theorem LRRRLLLR_reads :
    DeepRead rule_LRRRLLLR blank ∧ ¬BoundedMemory rule_LRRRLLLR blank ∧
    Branches rule_LRRRLLLR blank :=
  application (u:=StripMotion.LRRRLLLR.word) (by unfold agrees; decide +kernel)
    (by unfold Mixed; decide) StripMotion.LRRRLLLR.no_highway
#print axioms LRRRLLLR_reads
end TurmiteLean.Highways.Excursions
