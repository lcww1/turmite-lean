import TurmiteLean.Highways.SweepTape
import TurmiteLean.Highways.Recurrence

/-! Blank-start rules with a variable left run followed by RRLRLL.
A finite strip certificate describes a tip, a westbound and eastbound pass,
and the two-column rewrite between them. Only the inserted width grows. -/
namespace TurmiteLean.Highways.WideningFamily
open SweepTape

def rule (a : Nat) : Word :=
  ⟨List.replicate a .left ++ [.right,.right,.left,.right,.left,.left], by simp⟩

private def pairs (v : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => v :: v :: pairs v n

private theorem pair_length (v n : Nat) : (pairs v n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs, ih, Nat.mul_succ] <;> omega

structure Times where
  entry : Nat
  outward : Nat
  turn : Nat
  inward : Nat
  height : Nat

def westCost (a : Nat) := 8*a+12
def increment (a : Nat) := 8*a+16
def Times.duration (t : Times) := t.outward+t.turn+t.inward

def tipTime (a : Nat) (t : Times) : Nat → Nat
  | 0 => t.entry
  | n+1 => tipTime a t n + (t.duration + increment a*n)

/-- The increase in the duration of successive sweeps. Physical tip positions
at these times are supplied by the blank-start theorem below. -/
theorem timing (a : Nat) (t : Times) (n : Nat) :
    tipTime a t (n+2) - tipTime a t (n+1) =
      (tipTime a t (n+1) - tipTime a t n) + (8*a+16) := by
  simp only [tipTime,Nat.mul_succ,increment]
  omega

private structure Strip where
  tip : Tape
  finish : Tape
  west : Tape
  east : Tape
  leftBefore : List Nat
  leftAfter : List Nat
  far : List Nat
  fresh : Nat
  middle : Nat
  painted : Nat

private def Strip.start (s : Strip) (n : Nat) :=
  s.tip.extend (pairs s.fresh n ++ s.leftBefore) []
private def Strip.stop (s : Strip) (n : Nat) :=
  s.finish.extend (pairs s.painted n ++ s.leftAfter) []
private def Strip.westPass (s : Strip) (i j : Nat) :=
  s.west.extend (pairs s.fresh i ++ s.leftBefore) (pairs s.middle j ++ s.far)
private def Strip.eastPass (s : Strip) (i j : Nat) :=
  s.east.extend (pairs s.painted i ++ s.leftAfter) (pairs s.middle j ++ s.far)

private def empty : Tape := emptyTape 0 0 0

/-- Recover finite templates from a short discovery replay. All of their uses
are checked below, including their correspondence with the physical seed. -/
private def seedTape (a : Nat) (t : Times) :=
  run (rule a) t.entry (emptyTape 5 (t.height+4) 6)
private def infer (a : Nat) (t : Times) : Strip :=
  let tip := ((seedTape a t).getD empty).trim t.height
  let west := (run (rule a) t.outward tip).getD empty
  let east := (run (rule a) t.turn west).getD empty
  let stop := (run (rule a) t.inward east).getD empty
  { tip := {tip with west := tip.west.take (tip.west.length - 9)}
    finish := {stop with west := stop.west.take (stop.west.length - 9)}
    west := {west with west := [], east := west.east.take 3}
    east := {east with west := [], east := east.east.take 3}
    leftBefore := west.west, leftAfter := east.west, far := west.east.drop 3
    fresh := west.here, middle := east.here, painted := east.west.headD 0 }

private def localChecks (a : Nat) (t : Times) (s : Strip) : Bool :=
  let w := rule a
  decide (
    run w t.outward s.tip = some (s.west.extend [] s.far) ∧
    run w (westCost a) (s.west.extend [s.fresh,s.fresh] []) =
      some (s.west.extend [] [s.middle,s.middle]) ∧
    run w t.turn (s.west.extend s.leftBefore []) = some (s.east.extend s.leftAfter []) ∧
    run w 4 (s.east.extend [] [s.middle,s.middle]) = some (s.east.extend [s.painted,s.painted] []) ∧
    run w t.inward (s.east.extend [] s.far) = some s.finish ∧
    s.finish.raiseTwo.west = s.tip.west ++ [s.fresh,s.fresh] ∧
    s.finish.raiseTwo.here = s.tip.here ∧ s.finish.raiseTwo.east = s.tip.east ∧
    s.finish.raiseTwo.row = s.tip.row ∧ s.finish.raiseTwo.dir = s.tip.dir ∧
    2 ≤ s.finish.row ∧ s.painted/256 = s.fresh ∧ s.leftAfter.map (·/256) = s.leftBefore ∧
    s.tip.west.length + s.leftBefore.length = t.height+5 ∧ s.tip.row = 6 ∧
    s.west.west.length + s.leftBefore.length = 9 ∧ s.west.row = 3 ∧ 0 < t.duration)

private def accepts (a : Nat) (t : Times) : Bool :=
  let s := infer a t
  match seedTape a t with
  | none => false
  | some v => decide (t.height ≤ v.row ∧ v.trim t.height = s.start 0) && localChecks a t s

private theorem extend_twice (q : Tape) (l r u v : List Nat) :
    (q.extend l r).extend u v = q.extend (l++u) (r++v) := by
  simp [Tape.extend,List.append_assoc]

/-- The infinite statement certified by the five finite transitions. -/
structure Sweeps (a : Nat) (t : Times) : Prop where
  positions : ∀ n, (orbit (rule a) (tipTime a t n)).cell =
      ((t.height:Int)+2*n,(t.height:Int)+2*n) ∧
    (orbit (rule a) (tipTime a t n+(t.outward+westCost a*n))).cell =
      (4,(t.height:Int)-3+2*n)
  noHighway : ¬ TranslatedTail (fun k => (orbit (rule a) k).cell)

private theorem sound (a : Nat) (t : Times) (ok : accepts a t = true) : Sweeps a t := by
  let s := infer a t
  unfold accepts at ok
  cases eq : seedTape a t with
  | none => simp [eq] at ok
  | some v =>
    rw [eq] at ok
    obtain ⟨seedOK, loc⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨height,entry⟩ := of_decide_eq_true seedOK
    obtain ⟨outward,west,turn,east,inward,rwst,rhere,reast,rrow,rdir,
      rowBound,painted,left,tipX,tipRow,crossX,crossRow,positive⟩ :=
      of_decide_eq_true (show localChecks a t s = true from loc)
    have seedRep := run_matches (w := rule a) (t := 0) (empty_matches 5 (t.height+4) 6) eq
    have seed : Matches (-5) (-6+(t.height:Int)) (s.start 0) (orbit (rule a) t.entry) := by
      rw [← entry]; simpa using trim_matches seedRep _ height
    have out (n : Nat) : run (rule a) t.outward (s.start n) = some (s.westPass n 0) := by
      simpa [Strip.start,Strip.westPass,pairs,extend_twice] using
        run_extend outward (pairs s.fresh n ++ s.leftBefore) []
    have wpair (i j : Nat) : run (rule a) (westCost a) (s.westPass (i+1) j) =
        some (s.westPass i (j+1)) := by
      simpa [Strip.westPass,pairs,extend_twice] using
        run_extend west (pairs s.fresh i ++ s.leftBefore) (pairs s.middle j ++ s.far)
    have wpass (i j : Nat) : run (rule a) (westCost a*i) (s.westPass i j) =
        some (s.westPass 0 (i+j)) := by
      induction i generalizing j with
      | zero => simp [run]
      | succ i ih =>
        have h := run_add (wpair i j) (ih (j+1))
        simpa only [Nat.mul_succ, show westCost a + westCost a*i = westCost a*i + westCost a by omega,
          show i+1+j=i+(j+1) by omega] using h
    have flip (n : Nat) : run (rule a) t.turn (s.westPass 0 n) = some (s.eastPass 0 n) := by
      simpa [Strip.westPass,Strip.eastPass,pairs,extend_twice] using
        run_extend turn [] (pairs s.middle n ++ s.far)
    have epair (i j : Nat) : run (rule a) 4 (s.eastPass i (j+1)) =
        some (s.eastPass (i+1) j) := by
      simpa [Strip.eastPass,pairs,extend_twice] using
        run_extend east (pairs s.painted i ++ s.leftAfter) (pairs s.middle j ++ s.far)
    have epass (i j : Nat) : run (rule a) (4*j) (s.eastPass i j) =
        some (s.eastPass (i+j) 0) := by
      induction j generalizing i with
      | zero => simp [run]
      | succ j ih =>
        have h := run_add (epair i j) (ih (i+1))
        simpa only [Nat.mul_succ, show 4+4*j = 4*j+4 by omega, show i+1+j=i+(j+1) by omega] using h
    have back (n : Nat) : run (rule a) t.inward (s.eastPass n 0) = some (s.stop n) := by
      simpa [Strip.eastPass,Strip.stop,pairs,extend_twice] using
        run_extend inward (pairs s.painted n ++ s.leftAfter) []
    have half (n : Nat) : run (rule a) (t.outward+westCost a*n) (s.start n) =
        some (s.westPass 0 n) := by simpa using run_add (out n) (wpass n 0)
    have cycle (n : Nat) : run (rule a) (t.duration+increment a*n) (s.start n) = some (s.stop n) := by
      have walk := epass 0 n
      rw [Nat.zero_add] at walk
      have h := run_add (half n) (run_add (flip n) (run_add walk (back n)))
      have coeff : increment a = westCost a + 4 := rfl
      rw [show t.duration+increment a*n = (t.outward+westCost a*n)+(t.turn+(4*n+t.inward)) by
        rw [coeff,Nat.add_mul]; unfold Times.duration; omega]
      exact h
    have reset (n : Nat) : (s.stop n).raiseTwo = s.start (n+1) := by
      have cut : (pairs s.painted n).map (·/256) = pairs s.fresh n := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [pairs,List.map_cons,ih,painted]
      change s.finish.west.map (·/256) = _ at rwst
      change s.finish.here/256 = _ at rhere
      change s.finish.east.map (·/256) ++ [0,0] = _ at reast
      change s.finish.row-2 = s.tip.row at rrow
      change s.finish.dir = s.tip.dir at rdir
      simp [Strip.stop,Strip.start,Tape.extend,Tape.raiseTwo,List.map_append,
        rwst,rhere,reast,cut,left,pairs,rrow,rdir,List.append_assoc]
    have stage (n : Nat) : Matches (-5) (-6+(t.height:Int)+2*n) (s.start n)
        (orbit (rule a) (tipTime a t n)) := by
      induction n with
      | zero => simpa [tipTime] using seed
      | succ n ih =>
        have h := raise_matches (run_matches ih (cycle n)) rowBound
        rw [reset] at h
        simpa only [tipTime,Int.natCast_succ,Int.mul_add,Int.mul_one,← Int.add_assoc] using h
    have coords (n : Nat) : _ := (stage n).pos
    have positions (n : Nat) : (orbit (rule a) (tipTime a t n)).cell =
          ((t.height:Int)+2*n,(t.height:Int)+2*n) ∧
        (orbit (rule a) (tipTime a t n+(t.outward+westCost a*n))).cell =
          (4,(t.height:Int)-3+2*n) := by
      constructor
      · rw [coords]; simp [Strip.start,Tape.extend,pair_length,tipRow,Prod.mk.injEq]; omega
      · rw [(run_matches (stage n) (half n)).pos]
        simp [Strip.westPass,Tape.extend,pairs,crossRow,Prod.mk.injEq]; omega
    refine ⟨positions,?_⟩
    have bound (n : Nat) : n ≤ tipTime a t n := by
      induction n with
      | zero => omega
      | succ n ih => rw [tipTime]; omega
    apply widening_excludes_translated_tail _ 4
    · intro b
      exact ⟨_, Nat.le_trans (bound b) (Nat.le_add_right _ _), congrArg Prod.fst (positions b).2⟩
    · intro b x
      let n := max b (x.toNat+1)
      refine ⟨_, Nat.le_trans (Nat.le_max_left ..) (bound n), ?_⟩
      rw [(positions n).1]; dsimp [n]; omega

/-- A common choice of starting height, eight rows above twice the left-run length. -/
def atlasTimes : Nat → Times
  | 6 => ⟨4704,355,208,233,20⟩
  | 7 => ⟨6176,463,232,265,22⟩
  | 8 => ⟨7928,571,256,313,24⟩
  | 9 => ⟨9984,687,280,369,26⟩
  | 10 => ⟨12368,811,304,433,28⟩
  | _ => ⟨0,0,0,0,0⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem check6 : accepts 6 (atlasTimes 6) = true := by decide +kernel
private theorem check7 : accepts 7 (atlasTimes 7) = true := by decide +kernel
private theorem check8 : accepts 8 (atlasTimes 8) = true := by decide +kernel
private theorem check9 : accepts 9 (atlasTimes 9) = true := by decide +kernel
private theorem check10 : accepts 10 (atlasTimes 10) = true := by decide +kernel

theorem atlas_sweeps (a : Nat) (lo : 6 ≤ a) (hi : a ≤ 10) : Sweeps a (atlasTimes a) := by
  apply sound
  have cases : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10

end TurmiteLean.Highways.WideningFamily
