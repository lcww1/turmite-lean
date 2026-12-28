import Reader
import Laws

namespace TurmiteLean.Highways.Islands.Edge
open Memory

/- A closed finite test on the actual blank orbit. This specification is
extensional. The external replays use a mutable board for efficiency. -/
def reference (f : Lap) : Trace := ⟨head,tape f.start,tape f.stop⟩

def prefixCheck (f : Lap) : Bool :=
  Lap.every (fun i => !decide (f.p.Exterior f.m (Z i))) f.start &&
  f.check (reference f)

theorem toEvidence {f : Lap} (pass : prefixCheck f = true) : f.Evidence := by
  have h := (Bool.and_eq_true _ _).mp pass
  apply Lap.accepted _ h.2
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  intro i hi
  have ok := Lap.every_ok h.1 i hi
  simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using ok

def plan : StripGeometry.Plan where
  step := 1
  pos := by decide
  left := -49388
  right := 49375
  low := -49362
  high := 49364
  across := fun _ => 0
  along := fun _ => 4096
  across_inner := fun _ => by decide
  along_inner := fun _ => by decide
  north := by intros; rfl
  south := by intros; rfl
  east := by intros; rfl
  west := by intros; rfl

def proposal : Lap := ⟨plan,rfl,56,99998249179,205877,189497,189629,205909⟩
def ring : Ring := ⟨-49444,49431,-49418,49420,128⟩
def firstPose : StripMotion.Pose := ⟨(2,-49415),(1,0)⟩

/-- All observations in this premise concern steps through 99999040109, inclusive. -/
def finiteTest : Prop := prefixCheck proposal = true

theorem endpoints : proposal.start = 99998249179 ∧ proposal.half = 99998644561 ∧ proposal.stop = 99999040109 ∧
    (∀ n, proposal.clock n = 99998249179+n*(790922+8*n)) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro n
  rfl

theorem coordinates (hit : finiteTest) (n : Nat) :
    Z (99998249179+n*(790922+8*n)) =
      ((Z 99998249179).1+n,(Z 99998249179).2-n) ∧
    Z (99998249179+n*(790922+8*n)+(395382+8*n)) =
      ((Z 99998644561).1-n,(Z 99998644561).2+n) :=
  Lap.samples (toEvidence (f:=proposal) hit) n

theorem opposite_edges (hit : finiteTest) : BothSides .east ∧ BothSides .north :=
  Lap.four_edges (toEvidence (f:=proposal) hit)

theorem excluded (hit : finiteTest) : ¬Highway rule blank ∧ Excursions.DeepRead rule blank :=
  Lap.no_highway (toEvidence (f:=proposal) hit)

theorem off_islands (hit : finiteTest) (xs : List Cell) :
    ∃ N, ∀ t, N≤t → Z t ∉ xs := Lap.finite_abandoned (toEvidence (f:=proposal) hit) xs

theorem outside_saved (hit : finiteTest) (t : Nat) (late : 99998249179 ≤ t) :
    (Z t).1 < -10226 ∨ 10209 < (Z t).1 ∨ (Z t).2 < -10208 ∨ 10217 < (Z t).2 := by
  have out := Lap.retired (toEvidence (f:=proposal) hit) 0 (t:=t) late
  change (Z t).1 < -49388 - 0 ∨ 49375 + 0 < (Z t).1 ∨
    (Z t).2 < -49362 - 0 ∨ 49364 + 0 < (Z t).2 at out
  omega

end TurmiteLean.Highways.Islands.Edge
