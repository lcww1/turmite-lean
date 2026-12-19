import TurmiteLean.Highways.GrowingStrips.Pattern

namespace TurmiteLean.Highways.GrowingStrips
open SweepTape

inductive Cmd where
  | walk (steps : Nat)
  | pass (east : Bool) (keep steps : Nat) (output : List Nat)
  deriving Repr, DecidableEq

def fixed (k : Nat) (n : Nat) : Cmd → Nat
  | .walk t => k*t
  | .pass _ _ t _ => n*t

def cost (k n : Nat) (cs : List Cmd) := (cs.map (fixed k n)).sum

theorem cost_eval (n : Nat) (cs : List Cmd) : cost 1 n cs = cost 1 0 cs + n*cost 0 1 cs := by
  induction cs with
  | nil => simp [cost]
  | cons c cs ih =>
    change fixed 1 n c + cost 1 n cs = fixed 1 0 c + cost 1 0 cs + n*(fixed 0 1 c + cost 0 1 cs)
    cases c <;> simp [fixed,ih,Nat.mul_add] <;> omega

def makeTape (east : Bool) (s : Strip) (source target : List Nat) : Tape :=
  if east then ⟨target,s.here,source,s.row,s.dir⟩ else ⟨source,s.here,target,s.row,s.dir⟩

def buildStrip (east : Bool) (s : Strip) (source target : Pattern) : Strip :=
  if east then {s with west:=target,east:=source} else {s with west:=source,east:=target}

def inputs (east : Bool) (s : Strip) : Pattern × Pattern :=
  if east then (s.east,s.west) else (s.west,s.east)

def command (w : Word) (roof : Nat) (s : Strip) : Cmd → Option Strip
  | .walk k => do
      let (l,ltail) := peel s.west
      let (r,rtail) := peel s.east
      let out ← replay w roof k ⟨l,s.here,r,s.row,s.dir⟩
      return Strip.pack out ltail rtail
  | .pass east keep k dst => do
      let (sp,tp) := inputs east s
      let (src,rest) := peel sp
      let (target,ttail) := peel tp
      let .many block :: tail := rest | none
      let t := makeTape east s src (target.take keep)
      if replay w roof k (attach east t block []) = some (attach east t [] dst) then
        return buildStrip east s (src.map .col ++ tail)
          ((target.take keep).map .col ++ .many dst :: ((target.drop keep).map .col ++ ttail))
      else none

theorem command_sound {w roof s v c} (ok : command w roof s c=some v) (n : Nat) :
    replay w roof (fixed 1 n c) (s.atN n)=some (v.atN n) := by
  cases c with
  | walk k =>
    cases e : replay w roof k ⟨(peel s.west).1,s.here,(peel s.east).1,s.row,s.dir⟩ with
    | none => simp [command,e] at ok
    | some q =>
      simp [command,e] at ok; subst v
      have h := replay_extend e (eval n (peel s.west).2) (eval n (peel s.east).2)
      simpa only [fixed,Nat.one_mul,Strip.pack,eval_app,eval_cols,Strip.atN,peel_sound n s.west,peel_sound n s.east,
        Tape.extend] using h
  | pass east keep k dst =>
    let sp := (inputs east s).1
    let tp := (inputs east s).2
    cases srcEq : (peel sp).2 with
    | nil => simp [sp] at srcEq; simp [command,srcEq] at ok
    | cons first tail =>
      cases first with
      | col => simp [sp] at srcEq; simp [command,srcEq] at ok
      | many block =>
        let src := (peel sp).1
        let target := (peel tp).1
        let rest := (peel tp).2
        let t := makeTape east s src (target.take keep)
        change (match (peel sp).2 with
          | .many block::tail =>
            if replay w roof k (attach east t block [])=some (attach east t [] dst) then
              some (buildStrip east s (src.map .col ++ tail)
                ((target.take keep).map .col ++ .many dst :: ((target.drop keep).map .col ++ rest)))
            else none
          | _ => none) = some v at ok
        have unit : replay w roof k (attach east t block [])=some (attach east t [] dst) := by
          apply Classical.byContradiction
          intro no
          simp [srcEq,no] at ok
        simp only [srcEq,unit,ite_true,Option.some.injEq] at ok
        subst v
        have tr := transfer unit n (eval n tail) (target.drop keep ++ eval n rest)
        have eqS : eval n sp = src ++ (reps block n ++ eval n tail) := by
          rw [peel_sound n sp,srcEq]; rfl
        have eqT : eval n tp = target.take keep ++ (target.drop keep ++ eval n rest) := by
          rw [← List.append_assoc,List.take_append_drop]; exact peel_sound n tp
        cases east <;>
          simp only [sp,tp,inputs,Bool.false_eq_true,ite_false,ite_true] at eqS eqT <;>
          simpa only [fixed,Strip.atN,buildStrip,makeTape,attach,Bool.false_eq_true,ite_false,ite_true,
            t,Tape.extend,eval_app,eval_cols,eval,eqS,eqT,List.append_assoc] using tr

def program (w : Word) (roof : Nat) : List Cmd → Strip → Option Strip
  | [],s => some s
  | c::cs,s => (command w roof s c).bind (program w roof cs)

theorem program_sound {w h cs s v} (ok : program w h cs s=some v) (n : Nat) :
    replay w h (cost 1 n cs) (s.atN n)=some (v.atN n) := by
  induction cs generalizing s with
  | nil => simp_all [program,cost,replay]
  | cons c cs ih =>
    cases e : command w h s c with
    | none => simp [program,e] at ok
    | some mid => exact replay_add (command_sound e n) (ih (by simpa [program,e] using ok))

end TurmiteLean.Highways.GrowingStrips
